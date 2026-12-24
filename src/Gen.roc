# Turns a formula into a script.
#
# Every value is computed at most once on each path, at the point where it is first needed.
# Lists and pairs are taken apart with `case`, which yields all parts for the price of one step.

import Const
import Expr
import Int
import Prim
import Uplc

Gen :: [].{
    script : Expr.Formula -> Uplc
    script = |formula| {
        start = { known: [{ expr: Expr.Context, name: 0 }], binds: [], next: 1, finish: unit }
        Uplc.Lam(0, hoist(tidy(emit(start, [formula]))))
    }
}

Bind : [
    Let(U64, Uplc),
    Pair(U64, U64, Uplc),
    Cons(U64, U64, Uplc),
]

# `finish` is what a path does once all its checks have passed.
State : { known : List({ expr : Expr, name : U64 }), binds : List(Bind), next : U64, finish : Uplc }

unit : Uplc
unit = Uplc.Const(Const.CUnit)

emit : State, List(Expr.Formula) -> Uplc
emit = |state, todo| match todo {
    [] => state.finish
    [All(parts), .. as rest] => emit(state, order(parts.concat(rest)))
    [Reject, ..] => Uplc.Error
    [Switch(on, branches), .. as rest] => {
        futures = branches.map(|b| order([b].concat(rest)))
        prepared = share(state, futures)
        (after, scrutinee) = need(prepared, on, futures.join())
        inner = { ..after, binds: [] }
        wrap(after.binds, Uplc.Case(scrutinee, futures.map(|f| emit(inner, f))))
    }
    [Each(xs, ys, body), .. as rest] => {
        prepared = share({ ..state, binds: [] }, [[Expr.Formula.Check(xs), Expr.Formula.Check(ys)]])
        (one, items) = need(prepared, xs, [Expr.Formula.Check(ys)].concat(rest))
        (after, plans) = need(one, ys, rest)
        name = |k| Uplc.Var(after.next + k)
        again = apply(name(0), [name(0), name(4), name(6)])
        inner = {
            known: after.known
                .append({ expr: Expr.Free("item"), name: after.next + 3 })
                .append({ expr: Expr.Free("plan"), name: after.next + 5 }),
            binds: [],
            next: after.next + 7,
            finish: again,
        }
        step = Uplc.Case(name(2), [lambda([after.next + 5, after.next + 6], emit(inner, [body]))])
        done = emit({ ..after, binds: [] }, rest)
        loop = lambda([after.next, after.next + 1, after.next + 2], Uplc.Case(name(1), [lambda([after.next + 3, after.next + 4], step), done]))
        wrap(after.binds, Uplc.App(Uplc.Lam(after.next, apply(name(0), [name(0), items, plans])), loop))
    }
    [Check(e), .. as rest] => {
        fresh = { ..state, binds: [] }
        (after, test) = check(fresh, e, rest)
        inner = { ..after, binds: [] }
        wrap(after.binds, Uplc.Case(test.on, test.failing.append(emit(inner, rest))))
    }
}

apply : Uplc, List(Uplc) -> Uplc
apply = |f, args| args.fold(f, |t, arg| Uplc.App(t, arg))

lambda : List(U64), Uplc -> Uplc
lambda = |names, body| names.fold_rev(body, |x, t| Uplc.Lam(x, t))

# Unconditional checks come first, so that what they compute is available to every branch.
order : List(Expr.Formula) -> List(Expr.Formula)
order = |todo| {
    flat = todo.join_map(flatten)
    of_rank = |k| flat.keep_if(|f| k == match f {
        Switch(_, _) => 1
        Each(_, _, _) => 2
        _ => 0
    })
    of_rank(0.U64).concat(of_rank(1)).concat(of_rank(2))
}

flatten : Expr.Formula -> List(Expr.Formula)
flatten = |f| match f {
    All(parts) => parts.join_map(flatten)
    _ => [f]
}

# A test as a `case` whose last branch means success.
check : State, Expr, List(Expr.Formula) -> (State, { on : Uplc, failing : List(Uplc) })
check = |state, e, rest| match e {
    Call(f, [x, Lit(CInt(n))]) if f == Prim.eq_int and Int.is_gte(n, Int.zero) and Int.is_lt(n, Int.of(4)) => {
        (after, on) = need(state, x, rest)
        (after, { on, failing: List.repeat(Uplc.Error, n.to_u64() ?? 0) })
    }
    Call(f, [x]) if f == Prim.null_list => {
        (after, on) = need(state, x, rest)
        (after, { on, failing: [Uplc.Error] })
    }
    _ => {
        (after, on) = need(state, e, rest)
        (after, { on, failing: [Uplc.Error] })
    }
}

# Computes once, before a switch, what every branch would compute anyway.
share : State, List(List(Expr.Formula)) -> State
share = |state, futures| {
    start = { ..state, binds: [] }
    certain = futures.map(|f| f.keep_if(|x| match x {
        Check(_) => Bool.True
        _ => Bool.False
    }).join_map(formula_exprs))
    match certain {
        [first, .. as others] => {
            all = futures.join()
            var $state = start
            for e in first {
                if others.all(|other| other.any(|x| contains(x, e))) and worth_naming(e) {
                    (after, _) = need($state, e, all.append(Expr.Formula.Check(e)))
                    $state = after
                }
            }
            $state
        }
        [] => start
    }
}

# Every distinct expression inside a formula, inner ones first.
formula_exprs : Expr.Formula -> List(Expr)
formula_exprs = |f| {
    collect = |found, e| {
        if found.contains(e) { found } else { Expr.children(e).fold(found, |acc, x| gather(acc, x)).append(e) }
    }
    match f {
        Check(e) => collect([], e)
        Switch(e, branches) => branches.fold(collect([], e), |acc, b| formula_exprs(b).fold(acc, gather))
        All(parts) => parts.fold([], |acc, p| formula_exprs(p).fold(acc, gather))
        Each(xs, ys, body) => formula_exprs(body).fold(gather(collect([], xs), ys), gather)
        Reject => []
    }
}

gather : List(Expr), Expr -> List(Expr)
gather = |found, e| if found.contains(e) { found } else { Expr.children(e).fold(found, gather).append(e) }

contains : Expr, Expr -> Bool
contains = |e, wanted| e == wanted or Expr.children(e).any(|x| contains(x, wanted))

# How many distinct places in the remaining work use an expression.
uses : List(Expr.Formula), Expr -> U64
uses = |todo, wanted| {
    all = todo.fold([], |acc, f| formula_exprs(f).fold(acc, gather))
    direct = todo.fold(0, |n, f| n + root_uses(f, wanted))
    all.fold(direct, |n, e| n + Expr.children(e).count_if(|x| x == wanted))
}

root_uses : Expr.Formula, Expr -> U64
root_uses = |f, wanted| match f {
    Check(e) => if e == wanted { 1 } else { 0 }
    Switch(e, branches) => branches.fold(if e == wanted { 1 } else { 0 }, |n, b| n + root_uses(b, wanted))
    All(parts) => parts.fold(0, |n, p| n + root_uses(p, wanted))
    Each(xs, ys, body) => [xs, ys].count_if(|e| e == wanted) + root_uses(body, wanted)
    Reject => 0
}

worth_naming : Expr -> Bool
worth_naming = |e| match e {
    Context => Bool.False
    Lit(CBytes(b)) => b.len() > 3
    Lit(CData(_)) => Bool.True
    Lit(_) => Bool.False
    _ => Bool.True
}

find : State, Expr -> Try(Uplc, [Unknown])
find = |state, e| match state.known.find_last(|k| k.expr == e) {
    Ok(k) => Ok(Uplc.Var(k.name))
    Err(_) => Err(Unknown)
}

# The term for an expression, binding whatever later work can reuse.
need : State, Expr, List(Expr.Formula) -> (State, Uplc)
need = |state, e, rest| {
    match find(state, e) {
        Ok(v) => return (state, v)
        Err(_) => {}
    }
    match e {
        Context => (state, Uplc.Var(0))
        Free(name) => {
            crash "nothing provides `${name}`"
        }
        Item(list, k) => walk(state, list, k, rest)
        Rest(list, k) => {
            if k == 0 {
                need(state, list, rest)
            } else {
                (from, start) = nearest(state, list, k)
                (after, base) = need(state, start, rest)
                name_if_reused(after, e, drop(k - from, base), rest)
            }
        }
        Fst(p) | Snd(p) => {
            (after, pair) = need(state, p, rest)
            bound = {
                ..after,
                known: after.known
                    .append({ expr: Expr.Fst(p), name: after.next })
                    .append({ expr: Expr.Snd(p), name: after.next + 1 }),
                binds: after.binds.append(Pair(after.next, after.next + 1, pair)),
                next: after.next + 2,
            }
            (bound, Uplc.Var(if e == Expr.Fst(p) { after.next } else { after.next + 1 }))
        }
        Lit(c) => name_if_reused(state, e, Uplc.Const(c), rest)
        Call(f, args) => {
            var $state = state
            var $term = forced(f)
            var $i = 0
            for arg in args {
                # Later arguments of the same call are work still to be done.
                siblings = args.drop_first($i + 1).map(|x| Expr.Formula.Check(x))
                (after, t) = need($state, arg, siblings.concat(rest))
                $state = after
                $term = Uplc.App($term, t)
                $i = $i + 1
            }
            name_if_reused($state, e, $term, rest)
        }
    }
}

name_if_reused : State, Expr, Uplc, List(Expr.Formula) -> (State, Uplc)
name_if_reused = |state, e, term, rest| {
    if worth_naming(e) and uses(rest, e) > 0 {
        bound = {
            ..state,
            known: state.known.append({ expr: e, name: state.next }),
            binds: state.binds.append(Let(state.next, term)),
            next: state.next + 1,
        }
        (bound, Uplc.Var(state.next))
    } else {
        (state, term)
    }
}

forced : U64 -> Uplc
forced = |f| {
    var $t = Uplc.Builtin(f)
    var $n = Prim.forces(f)
    while $n > 0 {
        $t = Uplc.Force($t)
        $n = $n - 1
    }
    $t
}

drop : U64, Uplc -> Uplc
drop = |k, list| {
    if k == 0 {
        list
    } else {
        Uplc.App(Uplc.App(forced(Prim.drop_list), Uplc.Const(Const.CInt(Int.of_u64(k)))), list)
    }
}

# The longest prefix of `list` already dropped, at most `k` elements.
nearest : State, Expr, U64 -> (U64, Expr)
nearest = |state, list, k| {
    var $j = k
    while $j > 0 {
        tail = Expr.Rest(list, $j)
        if state.known.any(|x| x.expr == tail) {
            return ($j, tail)
        }
        $j = $j - 1
    }
    (0, list)
}

# Walks down a list to element `k`, stopping at every element that later work needs.
walk : State, Expr, U64, List(Expr.Formula) -> (State, Uplc)
walk = |state, list, k, rest| {
    (from, start) = nearest(state, list, k)
    (after, base) = need(state, start, rest)
    wanted = rest.fold([], |acc, f| formula_exprs(f).fold(acc, |found, x| match x {
        Item(l, i) if l == list and i >= from and i < k => found.append(i)
        _ => found
    }))
    stops = |i| i == k or wanted.contains(i)
    var $state = after
    var $list = base
    var $at = from
    while Bool.True {
        var $next = $at
        while !stops($next) {
            $next = $next + 1
        }
        # Skipping three or more elements is cheaper with one call than with one `case` each.
        if $next - $at < 3 {
            $next = $at
        }
        head = $state.next
        tail = head + 1
        $state = {
            ..$state,
            known: $state.known
                .append({ expr: Expr.Item(list, $next), name: head })
                .append({ expr: Expr.Rest(list, $next + 1), name: tail }),
            binds: $state.binds.append(Cons(head, tail, drop($next - $at, $list))),
            next: tail + 1,
        }
        if $next == k {
            return ($state, Uplc.Var(head))
        }
        $list = Uplc.Var(tail)
        $at = $next + 1
    }
}

wrap : List(Bind), Uplc -> Uplc
wrap = |binds, body| {
    var $t = body
    for bind in binds.iter_rev() {
        $t = match bind {
            Let(x, value) => Uplc.App(Uplc.Lam(x, $t), value)
            Pair(x, y, value) => Uplc.Case(value, [Uplc.Lam(x, Uplc.Lam(y, $t))])
            Cons(x, y, value) => Uplc.Case(value, [Uplc.Lam(x, Uplc.Lam(y, $t))])
        }
    }
    $t
}

# Undoes names that turned out to be used at most once.
tidy : Uplc -> Uplc
tidy = |term| match term {
    App(Lam(x, body), value) => {
        inner = tidy(body)
        match occurrences(inner, x) {
            0 => inner
            1 => replace(inner, x, tidy(value))
            _ => Uplc.App(Uplc.Lam(x, inner), tidy(value))
        }
    }
    App(f, a) => Uplc.App(tidy(f), tidy(a))
    Lam(x, body) => Uplc.Lam(x, tidy(body))
    Case(on, branches) => Uplc.Case(tidy(on), branches.map(tidy))
    _ => term
}

# Binds once each long constant that the script repeats. A name costs three steps, and a byte costs
# as much as two.
hoist : Uplc -> Uplc
hoist = |term| {
    var $term = term
    var $name = 1000000.U64
    for (c, n) in constants(term, []) {
        bytes = match c {
            CBytes(b) => b.len()
            CData(d) => d.to_cbor().len()
            _ => 0
        }
        if n > 1 and (n - 1) * bytes > 4 {
            $term = Uplc.App(Uplc.Lam($name, name_constant($term, c, $name)), Uplc.Const(c))
            $name = $name + 1
        }
    }
    $term
}

constants : Uplc, List((Const, U64)) -> List((Const, U64))
constants = |term, found| match term {
    Const(c) => match found.find_first_index(|(d, _)| c == d) {
        Ok(i) => found.update(i, |(d, n)| (d, n + 1)) ?? found
        Err(_) => found.append((c, 1))
    }
    Lam(_, body) | Delay(body) | Force(body) => constants(body, found)
    App(f, a) => constants(a, constants(f, found))
    Case(on, branches) => branches.fold(constants(on, found), |acc, b| constants(b, acc))
    Constr(_, args) => args.fold(found, |acc, a| constants(a, acc))
    Var(_) | Builtin(_) | Error => found
}

name_constant : Uplc, Const, U64 -> Uplc
name_constant = |term, c, name| match term {
    Const(d) => if c == d { Uplc.Var(name) } else { term }
    Lam(y, body) => Uplc.Lam(y, name_constant(body, c, name))
    Delay(body) => Uplc.Delay(name_constant(body, c, name))
    Force(body) => Uplc.Force(name_constant(body, c, name))
    App(f, a) => Uplc.App(name_constant(f, c, name), name_constant(a, c, name))
    Case(on, branches) => Uplc.Case(name_constant(on, c, name), branches.map(|b| name_constant(b, c, name)))
    Constr(tag, args) => Uplc.Constr(tag, args.map(|a| name_constant(a, c, name)))
    Var(_) | Builtin(_) | Error => term
}

occurrences : Uplc, U64 -> U64
occurrences = |term, x| match term {
    Var(y) => if x == y { 1 } else { 0 }
    Lam(_, body) | Delay(body) | Force(body) => occurrences(body, x)
    App(f, a) => occurrences(f, x) + occurrences(a, x)
    Case(on, branches) => branches.fold(occurrences(on, x), |n, b| n + occurrences(b, x))
    Constr(_, args) => args.fold(0, |n, a| n + occurrences(a, x))
    Const(_) | Builtin(_) | Error => 0
}

replace : Uplc, U64, Uplc -> Uplc
replace = |term, x, value| match term {
    Var(y) => if x == y { value } else { term }
    Lam(y, body) => Uplc.Lam(y, replace(body, x, value))
    Delay(body) => Uplc.Delay(replace(body, x, value))
    Force(body) => Uplc.Force(replace(body, x, value))
    App(f, a) => Uplc.App(replace(f, x, value), replace(a, x, value))
    Case(on, branches) => Uplc.Case(replace(on, x, value), branches.map(|b| replace(b, x, value)))
    Constr(tag, args) => Uplc.Constr(tag, args.map(|a| replace(a, x, value)))
    Const(_) | Builtin(_) | Error => term
}
