# What a script checks, before deciding how to compute it.
#
# An `Expr` is a value read or derived from the transaction. A `Formula` says which transactions
# are accepted. Neither has an evaluation order: reading something absent simply rejects the
# transaction, whenever it happens.

import Cek
import Const
import Data
import Int
import Prim

Expr := [
    # The script's only argument, the script context.
    Context,
    # A value that a later stage fills in, such as `hint:n` or `pool.value`.
    Free(Str),
    Lit(Const),
    Call(U64, List(Expr)),
    # Element `k` of a list, and what follows its first `k` elements, if anything does.
    Item(Expr, U64),
    Rest(Expr, U64),
    Fst(Expr),
    Snd(Expr),
].{
    Formula := [
        Check(Expr),
        All(List(Expr.Formula)),
        # One branch per value of an integer, counting from zero. Other values are rejected.
        Switch(Expr, List(Expr.Formula)),
        # The formula holds for every pair of elements at the same position of two lists. It calls
        # them `Free("item")` and `Free("plan")`. The second list may be longer.
        Each(Expr, Expr, Expr.Formula),
        Reject,
    ]

    is_eq : Expr, Expr -> Bool
    is_eq = |a, b| match (a, b) {
        (Context, Context) => Bool.True
        (Free(x), Free(y)) => x == y
        (Lit(x), Lit(y)) => x == y
        (Call(f, xs), Call(g, ys)) => f == g and xs.len() == ys.len() and List.map2(xs, ys, Expr.is_eq).all(|same| same)
        (Item(x, i), Item(y, j)) => i == j and Expr.is_eq(x, y)
        (Rest(x, i), Rest(y, j)) => i == j and Expr.is_eq(x, y)
        (Fst(x), Fst(y)) => Expr.is_eq(x, y)
        (Snd(x), Snd(y)) => Expr.is_eq(x, y)
        _ => Bool.False
    }

    children : Expr -> List(Expr)
    children = |e| match e {
        Context | Free(_) | Lit(_) => []
        Call(_, args) => args
        Item(x, _) | Rest(x, _) | Fst(x) | Snd(x) => [x]
    }

    ## Adds an expression and its parts to those found, each once.
    below : List(Expr), Expr -> List(Expr)
    below = |found, e| if found.contains(e) { found } else { Expr.children(e).fold(found, Expr.below).append(e) }

    ## Applies a function to every expression of a formula.
    map : Expr.Formula, (Expr -> Expr) -> Expr.Formula
    map = |formula, f| match formula {
        Check(e) => Expr.Formula.Check(f(e))
        All(parts) => Expr.Formula.All(parts.map(|p| Expr.map(p, f)))
        Switch(e, branches) => Expr.Formula.Switch(f(e), branches.map(|b| Expr.map(b, f)))
        Each(xs, ys, body) => Expr.Formula.Each(f(xs), f(ys), Expr.map(body, f))
        Reject => formula
    }

    ## Decides what doesn't depend on the transaction, and what an earlier switch has decided. A
    ## formula that always fails becomes `Reject`.
    settled : Expr.Formula -> Expr.Formula
    settled = |formula| settle(formula, [])

    ## The expressions a formula mentions directly.
    exprs : Expr.Formula -> List(Expr)
    exprs = |formula| match formula {
        Check(e) => [e]
        All(parts) => parts.join_map(Expr.exprs)
        Switch(e, branches) => [e].concat(branches.join_map(Expr.exprs))
        Each(xs, ys, body) => [xs, ys].concat(Expr.exprs(body))
        Reject => []
    }

    ## The expressions that every accepted transaction makes it read.
    always : Expr.Formula -> List(Expr)
    always = |formula| match formula {
        Check(e) | Switch(e, _) => [e]
        All(parts) => parts.join_map(Expr.always)
        Each(xs, ys, _) => [xs, ys]
        Reject => []
    }

    ## Names of the free values, in order of appearance.
    free : Expr -> List(Str)
    free = |e| match e {
        Free(name) => [name]
        _ => Expr.children(e).join_map(Expr.free)
    }

    ## Replaces free values and computes what no longer depends on the transaction.
    fill : Expr, (Str -> Expr) -> Expr
    fill = |e, value| match e {
        Free(name) => value(name)
        _ => Expr.within(e, |x| Expr.fill(x, value))
    }

    ## Replaces every expression that has another name.
    renamed : Expr, List({ old : Expr, new : Expr }) -> Expr
    renamed = |e, names| match names.find_first(|n| n.old == e) {
        Ok(n) => n.new
        Err(_) => Expr.within(e, |x| Expr.renamed(x, names))
    }

    ## Applies a function to the parts of an expression.
    within : Expr, (Expr -> Expr) -> Expr
    within = |e, f| match e {
        Context | Free(_) | Lit(_) => e
        Call(g, args) => Expr.call(g, args.map(f))
        Item(x, k) => reduced(Expr.Item(f(x), k))
        Rest(x, k) => reduced(Expr.Rest(f(x), k))
        Fst(x) => reduced(Expr.Fst(f(x)))
        Snd(x) => reduced(Expr.Snd(f(x)))
    }

    ## The value of an expression, given the free values and the script context.
    compute : Expr, (Str -> Try(Const, [Absent])) -> Try(Const, [Absent])
    compute = |e, value| match e {
        Context => value("context")
        Free(name) => value(name)
        Lit(c) => Ok(c)
        Call(f, args) => {
            values = args.map_try(|x| Expr.compute(x, value))?
            Cek.fold_builtin(f, values).map_err(|_| Absent)
        }
        Item(x, k) => match Expr.compute(x, value)? {
            CList(_, items) => items.get(k).map_err(|_| Absent)
            _ => Err(Absent)
        }
        Rest(x, k) => match Expr.compute(x, value)? {
            CList(kind, items) => Ok(Const.CList(kind, items.drop_first(k)))
            _ => Err(Absent)
        }
        Fst(x) => match Expr.compute(x, value)? {
            CPair(a, _) => Ok(a)
            _ => Err(Absent)
        }
        Snd(x) => match Expr.compute(x, value)? {
            CPair(_, b) => Ok(b)
            _ => Err(Absent)
        }
    }

    ## Whether a formula accepts, by its meaning rather than by running a script.
    holds : Expr.Formula, (Str -> Try(Const, [Absent])) -> Bool
    holds = |formula, value| match formula {
        Check(e) => Expr.compute(e, value) == Ok(Const.CBool(Bool.True))
        All(parts) => parts.all(|p| Expr.holds(p, value))
        Switch(e, branches) => {
            branch = match Expr.compute(e, value) {
                Ok(CInt(n)) if !n.is_negative() => n.to_u64() ?? branches.len()
                Ok(CBool(b)) => if b { 1 } else { 0 }
                _ => branches.len()
            }
            match branches.get(branch) {
                Ok(b) => Expr.holds(b, value)
                Err(_) => Bool.False
            }
        }
        Each(xs, ys, body) => match (Expr.compute(xs, value), Expr.compute(ys, value)) {
            (Ok(CList(_, items)), Ok(CList(_, plans))) => {
                pairs = List.map2(items, plans, |x, y| (x, y))
                items.len() <= plans.len() and pairs.all(|(x, y)| Expr.holds(body, |name| match name {
                    "item" => Ok(x)
                    "plan" => Ok(y)
                    _ => value(name)
                }))
            }
            _ => Bool.False
        }
        Reject => Bool.False
    }

    # ---- building ----

    int : I128 -> Expr
    int = |n| Expr.Lit(Const.CInt(Int.of(n)))

    bytes : List(U8) -> Expr
    bytes = |b| Expr.Lit(Const.CBytes(b))

    data : Data -> Expr
    data = |d| Expr.Lit(Const.CData(d))

    ## A call, or what it gives when that is known already.
    call : U64, List(Expr) -> Expr
    call = |f, args| {
        constants = args.join_map(|x| match x {
            Lit(c) => [c]
            _ => []
        })
        match (Cek.fold_builtin(f, constants), args) {
            (Ok(c), _) if constants.len() == args.len() => Expr.Lit(c)
            (_, [Call(g, [x])]) if undoes.contains((f, g)) => x
            _ => Expr.Call(f, args)
        }
    }

    ## Field `k` of a constructor.
    field : Expr, U64 -> Expr
    field = |d, k| Expr.Item(Expr.fields(d), k)

    fields : Expr -> Expr
    fields = |d| Expr.Snd(Expr.Call(Prim.un_constr, [d]))

    tag : Expr -> Expr
    tag = |d| Expr.Fst(Expr.Call(Prim.un_constr, [d]))

    as_int : Expr -> Expr
    as_int = |d| Expr.call(Prim.un_i, [d])

    as_bytes : Expr -> Expr
    as_bytes = |d| Expr.call(Prim.un_b, [d])

    from_int : Expr -> Expr
    from_int = |n| Expr.call(Prim.i_data, [n])

    from_bytes : Expr -> Expr
    from_bytes = |b| Expr.call(Prim.b_data, [b])

    as_list : Expr -> Expr
    as_list = |d| Expr.call(Prim.un_list, [d])

    as_map : Expr -> Expr
    as_map = |d| Expr.Call(Prim.un_map, [d])

    as_value : Expr -> Expr
    as_value = |d| Expr.Call(Prim.un_value, [d])

    add : Expr, Expr -> Expr
    add = |a, b| Expr.Call(Prim.add, [a, b])

    subtract : Expr, Expr -> Expr
    subtract = |a, b| Expr.Call(Prim.subtract, [a, b])

    ## Element at a position that is only known when the script runs.
    at : Expr, Expr -> Expr
    at = |list, index| match index {
        Lit(CInt(n)) => Expr.Item(list, n.to_u64() ?? 0)
        _ => Expr.Item(Expr.Call(Prim.drop_list, [index, list]), 0)
    }

    ## A constructor with the given fields.
    constr : I128, List(Expr) -> Expr
    constr = |i, args| Expr.Call(Prim.constr_data, [Expr.int(i), Expr.list_of(args)])

    list_of : List(Expr) -> Expr
    list_of = |args| Expr.starting(args, Expr.Call(Prim.mk_nil, [Expr.Lit(Const.CUnit)]))

    ## A list that starts with some elements and goes on with another list.
    starting : List(Expr), Expr -> Expr
    starting = |args, rest| {
        var $list = rest
        for arg in args.iter_rev() {
            $list = Expr.Call(Prim.mk_cons, [arg, $list])
        }
        $list
    }

    # ---- checks ----

    same_data : Expr, Expr -> Expr.Formula
    same_data = |a, b| Expr.Formula.Check(Expr.call(Prim.eq_data, [a, b]))

    same_bytes : Expr, Expr -> Expr.Formula
    same_bytes = |a, b| Expr.Formula.Check(Expr.call(Prim.eq_bytes, [a, b]))

    same_int : Expr, Expr -> Expr.Formula
    same_int = |a, b| Expr.Formula.Check(Expr.call(Prim.eq_int, [a, b]))

    at_most : Expr, Expr -> Expr.Formula
    at_most = |a, b| Expr.Formula.Check(Expr.call(Prim.lte_int, [a, b]))

    less : Expr, Expr -> Expr.Formula
    less = |a, b| Expr.Formula.Check(Expr.call(Prim.lt_int, [a, b]))

    ## A constructor carries the expected tag.
    has_tag : Expr, I128 -> Expr.Formula
    has_tag = |d, i| Expr.same_int(Expr.tag(d), Expr.int(i))

    empty_list : Expr -> Expr.Formula
    empty_list = |list| Expr.Formula.Check(Expr.Call(Prim.null_list, [list]))
}

# A part of something, or what it is when the whole is known already.
reduced : Expr -> Expr
reduced = |part| match Expr.children(part) {
    [Lit(_)] => Expr.compute(part, |_| Err(Absent)).map_ok(|c| Expr.Lit(c)) ?? part
    _ => part
}

# Conversions that cancel each other.
undoes : List((U64, U64))
undoes = [(Prim.un_i, Prim.i_data), (Prim.i_data, Prim.un_i), (Prim.un_b, Prim.b_data), (Prim.b_data, Prim.un_b), (Prim.un_list, Prim.list_data)]

# `known` has the branch that each switch around the formula takes.
settle : Expr.Formula, List((Expr, U64)) -> Expr.Formula
settle = |formula, known| match formula {
    Check(Lit(CBool(b))) => if b { Expr.Formula.All([]) } else { Expr.Formula.Reject }
    All(parts) => {
        rest = parts.map(|p| settle(p, known))
        if rest.any(fails) { Expr.Formula.Reject } else { Expr.Formula.All(rest) }
    }
    Switch(e, branches) => match taken(e, known) {
        Ok(i) => settle(branches.get(i) ?? Expr.Formula.Reject, known)
        Err(_) => {
            rest = branches.map_with_index(|b, i| settle(b, known.append((e, i))))
            if rest.all(fails) { Expr.Formula.Reject } else { Expr.Formula.Switch(e, rest) }
        }
    }
    Each(xs, ys, body) => Expr.Formula.Each(xs, ys, settle(body, known))
    Check(_) | Reject => formula
}

taken : Expr, List((Expr, U64)) -> Try(U64, [Unknown])
taken = |e, known| match e {
    Lit(CInt(n)) => Ok(n.to_u64() ?? 18446744073709551615)
    Lit(CBool(b)) => Ok(if b { 1 } else { 0 })
    _ => known.find_first(|(x, _)| x == e).map_ok(|(_, i)| i).map_err(|_| Unknown)
}

fails : Expr.Formula -> Bool
fails = |formula| match formula {
    Reject => Bool.True
    _ => Bool.False
}

expect match Expr.settled(Switch(Lit(CBool(Bool.True)), [Reject, All([])])) {
    All([]) => Bool.True
    _ => Bool.False
}
