# Checks that a compiled script accepts exactly the transactions its formula describes.
#
# Running the script's bytes on an unknown context gives a finite tree, since scripts only loop
# over pairs of lists. Each way through it that accepts must rest on the same conditions as one way
# to satisfy the formula, and may only read what these conditions read.

import Cek
import Const
import Data
import Expr
import Gen
import Int
import Prim
import Uplc

Validate :: [].{
    ## `arguments` has what the script takes: free values of the formula, and the context.
    same : List(Expr), Expr.Formula, List(U8) -> Bool
    same = |arguments, formula, script| match Uplc.from_script(script) {
        Err(_) => Bool.False
        Ok(term) => {
            tree = eval(term, [], |f| apply_all(f, arguments.map(|e| Known(e)), |_| Accept))
            agree(paths(tree), wanted(formula))
        }
    }
}

Value := [
    Known(Expr),
    Function(U64, Uplc, List((U64, Value))),
    Delayed(Uplc, List((U64, Value))),
    # A builtin with the arguments it has so far.
    Primitive(U64, List(Expr)),
    # A function that receives itself is a loop. It takes a list to go through and one to follow.
    Loop(Value, List(Expr)),
    Again,
]

Tree := [
    Accept,
    Reject,
    # The body of a loop went well for one pair of elements.
    Next,
    Read(Expr, Tree),
    Branch(Expr, List(Tree)),
    Repeat(Expr, Expr, Tree, Tree),
]

Condition := [Is(Expr, U64), Every(Expr, Expr, List(Path))]

Path := { conditions : List(Condition), reads : List(Expr) }

# ---- running a script ----

eval : Uplc, List((U64, Value)), (Value -> Tree) -> Tree
eval = |term, env, then| match term {
    Var(x) => match env.find_last(|(y, _)| x == y) {
        Ok((_, v)) => then(v)
        Err(_) => Reject
    }
    Lam(x, body) => then(Function(x, body, env))
    App(f, a) => eval(f, env, |g| eval(a, env, |v| apply(g, v, then)))
    Delay(t) => then(Delayed(t, env))
    Force(t) => eval(t, env, |v| match v {
        Delayed(body, inner) => eval(body, inner, then)
        _ => then(v)
    })
    Const(c) => then(Known(Expr.Lit(c)))
    Builtin(f) => then(Primitive(f, []))
    Case(on, branches) => eval(on, env, |v| match v {
        # The checks that gave this unit went well.
        Known(Lit(CUnit)) => eval(branches.first() ?? Uplc.Error, env, then)
        Known(e) => choose(e, branches, env, then)
        _ => Reject
    })
    Constr(_, _) | Error => Reject
}

apply : Value, Value, (Value -> Tree) -> Tree
apply = |f, a, then| match (f, a) {
    (Function(_, body, _), Function(_, other, _)) if Uplc.is_eq(body, other) => then(Loop(f, []))
    (Function(x, body, env), _) => eval(body, env.append((x, a)), then)
    (Primitive(p, args), Known(e)) => {
        all = args.append(e)
        if all.len() == Prim.arity(p) {
            result = simple(Expr.Call(p, all))
            Read(result, then(Known(result)))
        } else {
            then(Primitive(p, all))
        }
    }
    (Loop(body, []), Known(items)) => then(Loop(body, [items]))
    (Loop(body, [items]), Known(plans)) => {
        step = apply_all(body, [Again, Known(Expr.Free("items")), Known(Expr.Free("plans"))], then)
        match step {
            Repeat(_, _, each, after) => Repeat(items, plans, each, after)
            _ => Reject
        }
    }
    (Again, Again) => then(Again)
    (Again, Known(e)) if e == Expr.Rest(Expr.Free("items"), 1) => then(Again)
    (Again, Known(e)) if e == Expr.Rest(Expr.Free("plans"), 1) => Next
    _ => Reject
}

apply_all : Value, List(Value), (Value -> Tree) -> Tree
apply_all = |f, args, then| match args {
    [] => then(f)
    [a, .. as rest] => apply(f, a, |g| apply_all(g, rest, then))
}

choose : Expr, List(Uplc), List((U64, Value)), (Value -> Tree) -> Tree
choose = |e, branches, env, then| {
    parts = |branch, values| eval(branch, env, |f| apply_all(f, values.map(|x| Known(x)), then))
    cons = |branch| {
        head = simple(Expr.Item(e, 0))
        after = parts(branch, [head, simple(Expr.Rest(e, 1))])
        # A loop has an element of both lists at every turn.
        if e == Expr.Free("items") or e == Expr.Free("plans") { after } else { Read(head, after) }
    }
    match (shape(e), branches) {
        (Pair, [branch]) => parts(branch, [Expr.Fst(e), Expr.Snd(e)])
        (Listed, [full]) => cons(full)
        (Listed, [full, empty]) if e == Expr.Free("items") => Repeat(e, e, cons(full), eval(empty, env, then))
        (Listed, [Error, empty]) => Branch(e, [eval(empty, env, then)])
        (Number, _) => Branch(e, branches.map(|b| eval(b, env, then)))
        _ => Reject
    }
}

# How `case` takes a value apart. Constants are never taken apart.
shape : Expr -> [Pair, Listed, Number, Whole]
shape = |e| match e {
    Free("items") | Free("plans") | Rest(_, _) => Listed
    Free("item") => Pair
    Item(list, _) => match list {
        Call(f, _) if f == Prim.un_map => Pair
        Call(f, [_, Call(g, _)]) if f == Prim.drop_list and g == Prim.un_map => Pair
        _ => Whole
    }
    Snd(Call(f, _)) if f == Prim.un_constr => Listed
    Fst(Call(f, _)) if f == Prim.un_constr => Number
    Call(f, _) => if f == Prim.un_constr {
        Pair
    } else if [Prim.un_list, Prim.un_map, Prim.drop_list, Prim.mk_cons].contains(f) {
        Listed
    } else if [Prim.un_i, Prim.add, Prim.subtract, Prim.multiply, Prim.lookup_coin, Prim.index_bytes, Prim.len_bytes, Prim.eq_int, Prim.lt_int, Prim.lte_int, Prim.eq_bytes, Prim.lt_bytes, Prim.eq_data, Prim.null_list, Prim.value_contains].contains(f) {
        Number
    } else {
        Whole
    }
    _ => Whole
}

# One way to write each path into a list.
simple : Expr -> Expr
simple = |e| match e {
    Call(f, args) => match args.map(simple) {
        [Lit(CInt(n)), list] if f == Prim.drop_list => simple(Expr.Rest(list, n.to_u64() ?? 0))
        others => Expr.Call(f, others)
    }
    Rest(x, 0) => simple(x)
    Rest(x, k) => match simple(x) {
        Rest(y, j) => Expr.Rest(y, j + k)
        y => Expr.Rest(y, k)
    }
    Item(x, k) => match simple(x) {
        Rest(y, j) => Expr.Item(y, j + k)
        Free("items") if k == 0 => Expr.Free("item")
        Free("plans") if k == 0 => Expr.Free("plan")
        y => Expr.Item(y, k)
    }
    Fst(x) => Expr.Fst(simple(x))
    Snd(x) => Expr.Snd(simple(x))
    Context | Free(_) | Lit(_) => e
}

# ---- comparing ----

nothing : Path
nothing = { conditions: [], reads: [] }

# The ways through a tree that accept.
paths : Tree -> List(Path)
paths = |tree| match tree {
    Accept | Next => [nothing]
    Reject => []
    Read(e, after) => paths(after).map(|p| { ..p, reads: p.reads.append(e) })
    Branch(e, branches) => branches.map_with_index(|b, i| paths(b).map(|p| { ..p, conditions: p.conditions.append(Is(e, i)) })).join()
    Repeat(items, plans, each, after) => paths(after).map(|p| { ..p, conditions: p.conditions.append(Every(items, plans, paths(each))) })
}

# The ways to satisfy a formula, with everything their conditions read.
wanted : Expr.Formula -> List(Path)
wanted = |formula| {
    under = |c, list| list.map(|p| { conditions: p.conditions.append(c), reads: [] })
    match formula {
        Reject => []
        Check(e) => under(condition(simple(e)), [nothing])
        Switch(e, branches) => branches.map_with_index(|b, i| under(Is(simple(e), i), wanted(b))).join()
        Each(xs, ys, body) => under(Every(simple(xs), simple(ys), wanted(body)), [nothing])
        All(parts) => parts.fold([nothing], |found, part| {
            more = wanted(part)
            found.join_map(|p| more.map(|q| { conditions: p.conditions.concat(q.conditions), reads: [] }))
        })
    }
}

# Comparing with a small number and choosing a branch by it are the same condition.
condition : Expr -> Condition
condition = |e| match e {
    Call(f, [x, Lit(CInt(n))]) if f == Prim.eq_int and Int.is_gte(n, Int.zero) and Int.is_lt(n, Int.of(4)) => Is(x, n.to_u64() ?? 0)
    Call(f, [x]) if f == Prim.null_list => Is(x, 0)
    _ => Is(e, 1)
}

agree : List(Path), List(Path) -> Bool
agree = |found, expected| {
    (ours, theirs) = (found.keep_if(possible), expected.keep_if(possible))
    ours.all(|p| theirs.any(|q| same_path(p, q))) and theirs.all(|q| ours.any(|p| same_path(p, q)))
}

# Choosing twice by the same value gives the same branch both times.
possible : Path -> Bool
possible = |p| p.conditions.all(|c| match c {
    Is(x, i) => p.conditions.all(|d| match d {
        Is(y, j) => i == j or x != y
        Every(_, _, _) => Bool.True
    })
    Every(_, _, _) => Bool.True
})

same_path : Path, Path -> Bool
same_path = |found, expected| {
    within = |some, all| some.all(|c| all.any(|d| same_condition(c, d)))
    needed = expected.conditions.fold([], |all, c| match c {
        Is(e, _) => Expr.below(all, e)
        Every(xs, ys, _) => Expr.below(Expr.below(all, xs), ys)
    })
    within(found.conditions, expected.conditions)
        and within(expected.conditions, found.conditions)
        and found.reads.all(|e| needed.any(|n| implies(n, e)))
}

same_condition : Condition, Condition -> Bool
same_condition = |a, b| match (a, b) {
    (Is(x, i), Is(y, j)) => i == j and x == y
    (Every(xs, ys, p), Every(zs, ws, q)) => xs == zs and ys == ws and agree(p, q)
    _ => Bool.False
}

# Reading one element of a list means that those before it can be read.
implies : Expr, Expr -> Bool
implies = |needed, read| needed == read or match (needed, read) {
    (Item(x, i), Item(y, j)) => i >= j and x == y
    (Rest(x, i), Item(y, j)) => i > j and x == y
    (Item(x, i), Rest(y, j)) => i >= j and x == y
    (Rest(x, i), Rest(y, j)) => i >= j and x == y
    _ => Bool.False
}

# ---- tests ----

sample : I128, List(Expr.Formula) -> Expr.Formula
sample = |least, more| {
    slots = Expr.as_list(Expr.field(Expr.Context, 0))
    number = |k| Expr.as_int(Expr.Item(slots, k))
    entries = Expr.as_map(Expr.field(Expr.Context, 1))
    Expr.Formula.All([
        Expr.at_most(Expr.int(least), number(4)),
        Expr.Formula.Switch(number(0), [Expr.less(number(1), number(4)), Expr.Formula.Reject, Expr.empty_list(Expr.Rest(slots, 5))]),
        Expr.Formula.Each(entries, slots, Expr.same_data(Expr.Fst(Expr.Free("item")), Expr.Free("plan"))),
    ].concat(more))
}

compiled : Expr.Formula -> List(U8)
compiled = |f| Uplc.to_script(Gen.script([Expr.Context], f))

expect Validate.same([Expr.Context], sample(1, []), compiled(sample(1, [])))
# The branch that a second choice by the same value can't take doesn't matter.
expect {
    tag = Expr.as_int(Expr.field(Expr.Context, 0))
    twice = |other| Expr.Formula.Switch(tag, [Expr.Formula.Switch(tag, [sample(1, []), other]), sample(2, [])])
    Validate.same([Expr.Context], twice(sample(3, [])), compiled(twice(Expr.Formula.Reject)))
}
# Bytes with one of two lengths.
expect {
    length = Expr.call(Prim.len_bytes, [Expr.call(Prim.un_b, [Expr.Context])])
    f = Expr.Formula.Switch(Expr.call(Prim.eq_int, [length, Expr.int(28)]), [Expr.same_int(length, Expr.int(0)), Expr.Formula.All([])])
    Validate.same([Expr.Context], f, compiled(f))
}
# A loop in the only branch that can accept.
expect {
    loop = Expr.Formula.Each(Expr.as_map(Expr.field(Expr.Context, 1)), Expr.as_list(Expr.field(Expr.Context, 0)), Expr.Formula.All([]))
    f = Expr.Formula.Switch(Expr.tag(Expr.Context), [Expr.Formula.Reject, loop])
    Validate.same([Expr.Context], f, compiled(f))
}
# Nothing follows the end of a list, for a formula as for a script.
expect {
    ends = Expr.empty_list(Expr.Rest(Expr.as_list(Expr.Context), 5))
    short = Data.Array([Data.I(Int.one)])
    accepts = Cek.run_script(Uplc.from_script(compiled(ends)) ?? Uplc.Error, short).result.is_ok()
    accepts and Expr.holds(ends, |_| Ok(Const.CData(short)))
}
# Arguments keep their order, and a loop can use them.
expect {
    slots = Expr.as_list(Expr.field(Expr.Context, 0))
    f = Expr.Formula.All([
        Expr.less(Expr.as_int(Expr.Free("low")), Expr.as_int(Expr.Free("high"))),
        Expr.Formula.Each(slots, slots, Expr.less(Expr.as_int(Expr.Free("low")), Expr.as_int(Expr.Free("item")))),
    ])
    script = Uplc.to_script(Gen.script([Expr.Free("low"), Expr.Free("high"), Expr.Context], f))
    Validate.same([Expr.Free("low"), Expr.Free("high"), Expr.Context], f, script) and !Validate.same([Expr.Free("high"), Expr.Free("low"), Expr.Context], f, script)
}
# A different number, a missing check, an extra one, and a check that reads too much.
expect !Validate.same([Expr.Context], sample(1, []), compiled(sample(0, [])))
expect !Validate.same([Expr.Context], sample(1, [Expr.has_tag(Expr.Context, 2)]), compiled(sample(1, [])))
expect !Validate.same([Expr.Context], sample(1, []), compiled(sample(1, [Expr.has_tag(Expr.Context, 2)])))
expect {
    wide = Uplc.App(Uplc.Lam(77, Gen.script([Expr.Context], sample(1, []))), Gen.script([Expr.Context], sample(1, [])))
    Validate.same([Expr.Context], sample(1, []), Uplc.to_script(wide))
}
expect {
    reads_more = Uplc.Lam(77, Uplc.App(Uplc.Lam(78, Uplc.App(Gen.script([Expr.Context], sample(1, [])), Uplc.Var(77))), Uplc.App(Uplc.Builtin(Prim.un_b), Uplc.Var(77))))
    !Validate.same([Expr.Context], sample(1, []), Uplc.to_script(reads_more))
}
