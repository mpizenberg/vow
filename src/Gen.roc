# Turns a formula into a script.
#
# Every value is computed at the point where it is first needed, and has a name if more work needs it,
# unless computing it again costs less.
# Lists and pairs are taken apart with `case`, which yields all parts for the price of one step.
# What several branches compute, or one path computes with different parts, becomes a function when
# this lowers the fees.

import Const
import Estimate
import Expr
import Graph
import Group
import Int
import Prim
import Share
import Unique
import Uplc

Gen :: [].{
    ## A script made without looking for a cheaper one, which takes no time. Its arguments are the free values of the
    ## formula, and the context if it reads one.
    draft : List(Expr), Expr.Formula -> Uplc
    draft = |arguments, formula| {
        (graph, goals) = Graph.goals(Graph.empty, formula)
        taking(plain(graph, arguments, goals))
    }

    ## The cheapest script found.
    script : List(Expr), Expr.Formula -> Uplc
    script = |arguments, formula| {
        (bare, goals) = Graph.goals(Graph.empty, formula)
        (graph, templates) = Share.templates(bare, goals)
        first = with_functions(graph, templates, plain(graph, arguments, goals))
        # Few templates ever help, and those that don't help first rarely do before the end.
        again = |plan| with_functions(graph, first.templates, plan)
        # Functions and groups compete for the same savings, so either can come first.
        joined = Group.candidates(goals).keep_if(|c| c.members.len() > 2).fold(goals, Group.join)
        one = again(with_groups(graph, first))
        two = again(with_groups(graph, again(plain(graph, arguments, joined))))
        best = if one.best.fee < two.best.fee { one } else { two }
        taking(without_names(graph, with_functions(graph, templates, with_groups(graph, best))))
    }
}

Written : { term : Uplc, fee : U64 }

# `unnamed` has the values that are computed at each use.
Plan : { arguments : List(Expr), goals : List(Graph.Goal), templates : List(Share.Template), unnamed : List(U64), best : Written }

# Nothing shared but the values that a path uses again.
plain : Graph, List(Expr), List(Graph.Goal) -> Plan
plain = |graph, arguments, goals| {
    blank = { arguments, goals, templates: [], unnamed: [], best: { term: Uplc.Error, fee: 18446744073709551615 } }
    cheaper(graph, blank, blank)
}

# The script of a plan.
taking : Plan -> Uplc
taking = |{ arguments, best, .. }| lambda(arguments.map_with_index(|_, k| argument(k)), best.term)

cheaper : Graph, Plan, Plan -> Plan
cheaper = |graph, plan, changed| {
    best = written(graph, changed)
    if best.fee < plan.best.fee { { ..changed, best } } else { plan }
}

# Adds or removes each function if this lowers the fee.
with_functions : Graph, List(Share.Template), Plan -> Plan
with_functions = |graph, templates, plan| templates.fold(plan, |p, t| {
    others = p.templates.drop_if(|u| u.id == t.id)
    cheaper(graph, p, { ..p, templates: if others.len() < p.templates.len() { others } else { others.append(t) } })
})

with_groups : Graph, Plan -> Plan
with_groups = |graph, plan| Group.candidates(plan.goals).fold(plan, |p, some| {
    joined = Group.join(p.goals, some)
    if joined == p.goals { p } else { cheaper(graph, p, { ..p, goals: joined }) }
})

# Computes a value again at each use if this lowers the fee.
without_names : Graph, Plan -> Plan
without_names = |graph, plan| {
    uses = Graph.want_goals(graph, [], Graph.nothing(graph), plan.goals)
    reused = uses.map_with_index(|n, i| (n, i)).keep_if(|(n, i)| n > 1 and worth_naming(graph, i))
    reused.fold(plan, |p, (_, i)| cheaper(graph, p, { ..p, unnamed: p.unnamed.append(i) }))
}

written : Graph, Plan -> Written
written = |graph, { arguments, goals, templates, unnamed, .. }| {
    names = arguments.map_with_index(|e, k| (e, k)).fold(Graph.nothing(graph), |known, (e, k)| {
        # One that no formula mentions has no place among the names.
        (_, i) = Graph.insert(graph, e)
        known.set(i, argument(k)) ?? known
    })
    start = { graph, names, unnamed, functions: [], templates, blocks: [], binds: [], next: argument(arguments.len()), finish: unit }
    (term, next) = emit(start, goals)
    hoist(tidy(term, next))
}

# The variables that hold what the script takes.
argument : U64 -> U64
argument = |k| k + 1

Bind : [
    Let(U64, Uplc),
    # Both parts of a pair, or the first element and the rest of a list.
    Parts(U64, U64, Uplc),
]

State : {
    graph : Graph,
    # The variable that holds each expression, or 0.
    names : List(U64),
    unnamed : List(U64),
    # Templates that are functions already, and those that become one where they first save something.
    functions : List({ template : Share.Template, name : U64 }),
    templates : List(Share.Template),
    binds : List(Bind),
    # Goals that several branches share, as functions that fail or give a unit.
    blocks : List({ goal : Graph.Goal, name : U64 }),
    next : U64,
    # What a path does once all its checks have passed.
    finish : Uplc,
}

unit : Uplc
unit = Uplc.Const(Const.CUnit)

learn : Graph, List(U64), Graph.Node, U64 -> List(U64)
learn = |graph, names, node, name| match Graph.find(graph, node) {
    Ok(i) => names.set(i, name) ?? names
    Err(_) => names
}

demand_of : State, List(Graph.Goal) -> Graph.Demand
demand_of = |state, goals| Graph.want_goals(state.graph, state.names, Graph.nothing(state.graph), goals)

is_wanted : Graph.Demand, U64 -> Bool
is_wanted = |demand, i| (demand.get(i) ?? 0) > 0

# Checks everything that is left to do. Also gives the first variable that is still free.
emit : State, List(Graph.Goal) -> (Uplc, U64)
emit = |state, todo| match todo {
    [] => (state.finish, state.next)
    [Reject, ..] => (Uplc.Error, state.next)
    [goal, .. as rest] if state.blocks.any(|b| b.goal == goal) => {
        name = state.blocks.find_first(|b| b.goal == goal).map_ok(|b| b.name) ?? 0
        (then, next) = emit(state, rest)
        (Uplc.Case(Uplc.Force(Uplc.Var(name)), [then]), next)
    }
    [Switch(on, which, ways), .. as rest] => {
        always = shared_checks(ways)
        if !always.is_empty() {
            others = ways.map(|b| b.drop_if(|goal| is_among(goal, always)))
            return emit(state, always.append(Switch(on, which, others)).concat(rest))
        }
        futures = ways.map(|b| Graph.ordered(b.concat(rest)))
        prepared = define_blocks(define_shared(share({ ..state, binds: [] }, futures), futures), which.map(|w| futures.get(w) ?? []))
        (after, scrutinee) = need(prepared, on, demand_of(prepared, futures.join()))
        (terms, next) = futures.fold(([], after.next), |(done, free), f| {
            (one, following) = emit({ ..after, binds: [], next: free }, f)
            (done.append(one), following)
        })
        (wrap(after.binds, Uplc.Case(scrutinee, which.map(|w| terms.get(w) ?? Uplc.Error))), next)
    }
    [Each(xs, ys, body), .. as rest] => {
        later = demand_of(state, rest)
        (one, items) = need({ ..state, binds: [] }, xs, Graph.want(state.graph, state.names, later, ys))
        (after, plans) = need(one, ys, later)
        name = |k| Uplc.Var(after.next + k)
        again = apply(name(0), [name(0), name(4), name(6)])
        known = learn(after.graph, learn(after.graph, after.names, Free("item"), after.next + 3), Free("plan"), after.next + 5)
        inner = { ..after, names: known, binds: [], next: after.next + 7, finish: again }
        (turn, free) = emit(inner, body)
        step = Uplc.Case(name(2), [lambda([after.next + 5, after.next + 6], turn)])
        (done, next) = emit({ ..after, binds: [], next: free }, rest)
        loop = lambda([after.next, after.next + 1, after.next + 2], Uplc.Case(name(1), [lambda([after.next + 3, after.next + 4], step), done]))
        (wrap(after.binds, Uplc.App(Uplc.Lam(after.next, apply(name(0), [name(0), items, plans])), loop)), next)
    }
    [Check(e), .. as rest] => {
        (after, on, failing) = check({ ..state, binds: [] }, e, demand_of(state, rest))
        (then, next) = emit({ ..after, binds: [] }, rest)
        (wrap(after.binds, Uplc.Case(on, List.repeat(Uplc.Error, failing).append(then))), next)
    }
}

apply : Uplc, List(Uplc) -> Uplc
apply = |f, args| args.fold(f, |t, arg| Uplc.App(t, arg))

lambda : List(U64), Uplc -> Uplc
lambda = |names, body| names.fold_rev(body, |x, t| Uplc.Lam(x, t))

# The checks that every branch makes, unless it rejects anyway.
shared_checks : List(List(Graph.Goal)) -> List(Graph.Goal)
shared_checks = |branches| {
    live = branches.drop_if(|b| b == [Reject])
    (live.first() ?? []).keep_if(|goal| live.all(|b| is_among(goal, b)))
}

is_among : Graph.Goal, List(Graph.Goal) -> Bool
is_among = |goal, list| match goal {
    Check(e) => list.any(|g| match g {
        Check(x) => x == e
        _ => Bool.False
    })
    _ => Bool.False
}

# A test as a `case`, and how many failing branches come before the one that means success.
check : State, U64, Graph.Demand -> (State, Uplc, U64)
check = |state, e, later| {
    (tested, failing) = match Graph.node(state.graph, e) {
        Call(f, [x, n]) if f == Prim.eq_int => match Graph.constant(state.graph, n) {
            Ok(CInt(k)) if Int.is_gte(k, Int.zero) and Int.is_lt(k, Int.of(4)) => (x, k.to_u64() ?? 0)
            _ => (e, 1)
        }
        Call(f, [x]) if f == Prim.null_list => (x, 1)
        _ => (e, 1)
    }
    (after, on) = need(state, tested, later)
    (after, on, failing)
}

# Computes once, before a switch, what every branch would compute anyway.
share : State, List(List(Graph.Goal)) -> State
share = |state, futures| {
    certain = certainly(state, futures)
    later = demand_of(state, futures.join())
    # Parts have smaller numbers, so they come first.
    state.names.map_with_index(|_, i| i).keep_if(|i| is_wanted(certain, i) and gets_name(state, i)).fold(state, |s, i| {
        (after, _) = need(s, i, later)
        after
    })
}

# What every one of these branches uses, whatever way it takes.
certainly : State, List(List(Graph.Goal)) -> Graph.Demand
certainly = |state, branches| {
    none = Graph.nothing(state.graph)
    want = |d, i| Graph.want(state.graph, state.names, d, i)
    each = branches.drop_if(|b| b == [Reject]).map(|goals| goals.fold(none, |d, goal| match goal {
        Check(i) => want(d, i)
        Each(xs, ys, _) => want(want(d, xs), ys)
        Switch(on, _, inner) => List.map2(want(d, on), certainly(state, inner), |a, b| a + b)
        Reject => d
    }))
    none.map_with_index(|_, i| if !each.is_empty() and each.all(|d| is_wanted(d, i)) { 1 } else { 0 })
}

gets_name : State, U64 -> Bool
gets_name = |state, i| worth_naming(state.graph, i) and !state.unnamed.contains(i)

worth_naming : Graph, U64 -> Bool
worth_naming = |graph, i| match Graph.node(graph, i) {
    Context => Bool.False
    Lit(_) => match Graph.constant(graph, i) {
        Ok(CBytes(b)) => b.len() > 3
        Ok(CData(_)) => Bool.True
        _ => Bool.False
    }
    _ => Bool.True
}

find : State, U64 -> Try(Uplc, [Unknown])
find = |state, i| match state.names.get(i) {
    Ok(name) if name > 0 => Ok(Uplc.Var(name))
    _ => Err(Unknown)
}

filling : Share.Template, U64 -> Try(List(U64), [Different])
filling = |template, i| template.matches.find_first(|m| m.id == i).map_ok(|m| m.args).map_err(|_| Different)

# The term for an expression, binding whatever later work can reuse.
need : State, U64, Graph.Demand -> (State, Uplc)
need = |state, i, later| {
    match find(state, i) {
        Ok(v) => return (state, v)
        Err(_) => {}
    }
    if at_hand(state, i) {
        return need_inline(state, i, later)
    }
    match state.functions.find_last(|f| filling(f.template, i).is_ok()) {
        Ok(f) => {
            args = filling(f.template, i) ?? []
            (after, term) = need_all(state, Uplc.Var(f.name), args, later)
            return name_if_reused(after, i, if args.is_empty() { Uplc.Force(term) } else { term }, later)
        }
        Err(_) => {}
    }
    match state.templates.find_first(|t| filling(t, i).is_ok() and t.matches.any(|m| m.id != i and is_wanted(later, m.id))) {
        Ok(t) => need(define(state, t), i, later)
        Err(_) => need_inline(state, i, later)
    }
}

# Whether one `case` on something already named gives this.
at_hand : State, U64 -> Bool
at_hand = |state, i| match Graph.node(state.graph, i) {
    Fst(x) | Snd(x) => find(state, x).is_ok()
    Item(list, k) => {
        (from, start) = nearest(state, list, k)
        from == k and find(state, start).is_ok()
    }
    _ => Bool.False
}

need_inline : State, U64, Graph.Demand -> (State, Uplc)
need_inline = |state, i, later| match Graph.node(state.graph, i) {
    Context => {
        crash "nothing provides the context"
    }
    Free(name) => {
        crash "nothing provides `${name}`"
    }
    Lit(_) => name_if_reused(state, i, Uplc.Const(Graph.constant(state.graph, i) ?? Const.CUnit), later)
    Item(list, k) => walk(state, list, k, later)
    Rest(list, k) => {
        (from, start) = nearest(state, list, k)
        (after, base) = need(state, start, later)
        name_if_reused(after, i, drop(k - from, base), later)
    }
    Fst(p) => take_apart(state, p, Bool.True, later)
    Snd(p) => take_apart(state, p, Bool.False, later)
    Call(f, args) => {
        (after, term) = need_all(state, forced(f), args, later)
        name_if_reused(after, i, term, later)
    }
}

take_apart : State, U64, Bool, Graph.Demand -> (State, Uplc)
take_apart = |state, pair, first, later| {
    (after, term) = need(state, pair, later)
    names = learn(after.graph, learn(after.graph, after.names, Fst(pair), after.next), Snd(pair), after.next + 1)
    bound = { ..after, names, binds: after.binds.append(Parts(after.next, after.next + 1, term)), next: after.next + 2 }
    (bound, Uplc.Var(if first { after.next } else { after.next + 1 }))
}

# A function applied to arguments.
need_all : State, Uplc, List(U64), Graph.Demand -> (State, Uplc)
need_all = |state, function, args, later| {
    var $state = state
    var $term = function
    var $i = 0
    for arg in args {
        # Later arguments of the same call are work still to be done.
        demand = args.drop_first($i + 1).fold(later, |d, x| Graph.want($state.graph, $state.names, d, x))
        (after, t) = need($state, arg, demand)
        $state = after
        $term = Uplc.App($term, t)
        $i = $i + 1
    }
    ($state, $term)
}

# Defines before a switch the functions that several of its branches use.
define_shared : State, List(List(Graph.Goal)) -> State
define_shared = |state, futures| {
    demands = futures.map(|f| demand_of(state, f))
    state.templates.fold(state, |s, t| {
        wanted = |d| t.matches.any(|m| is_wanted(d, m.id) and find(s, m.id).is_err())
        exists = t.elements.all(|e| find(s, e).is_ok())
        if exists and demands.count_if(wanted) > 1 { define(s, t) } else { s }
    })
}

# The same for goals that need branches of their own, given what is left to do in each case.
define_blocks : State, List(List(Graph.Goal)) -> State
define_blocks = |state, futures| Unique.of(futures.join()).fold(state, |s, goal| match goal {
    Switch(_, _, _) if s.blocks.all(|b| b.goal != goal) and futures.count_if(|f| f.contains(goal)) > 1 => {
        (body, next) = emit({ ..s, binds: [], next: s.next + 1, finish: unit }, [goal])
        { ..s, blocks: s.blocks.append({ goal, name: s.next }), binds: s.binds.append(Let(s.next, Uplc.Delay(body))), next }
    }
    _ => s
})

define : State, Share.Template -> State
define = |state, template| {
    n = template.holes.len()
    params = template.holes.map_with_index(|_, k| state.next + 1 + k)
    outside = { ..state, templates: state.templates.drop_if(|t| t.id == template.id) }
    known = List.map2(template.holes, params, |h, name| (h, name)).fold(state.names, |names, (h, name)| names.set(h, name) ?? names)
    (after, term) = need_inline({ ..outside, names: known, binds: [], next: state.next + 1 + n }, template.id, Graph.nothing(state.graph))
    body = wrap(after.binds, term)
    {
        ..outside,
        functions: outside.functions.append({ template, name: state.next }),
        binds: outside.binds.append(Let(state.next, if n == 0 { Uplc.Delay(body) } else { lambda(params, body) })),
        next: after.next,
    }
}

name_if_reused : State, U64, Uplc, Graph.Demand -> (State, Uplc)
name_if_reused = |state, i, term, later| {
    if gets_name(state, i) and is_wanted(later, i) {
        bound = {
            ..state,
            names: state.names.set(i, state.next) ?? state.names,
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
nearest : State, U64, U64 -> (U64, U64)
nearest = |state, list, k| {
    var $j = k
    while $j > 0 {
        match Graph.find(state.graph, Rest(list, $j)) {
            Ok(i) if find(state, i).is_ok() => return ($j, i)
            _ => {}
        }
        $j = $j - 1
    }
    (0, list)
}

# Walks down a list to element `k`, stopping at every element that later work needs.
walk : State, U64, U64, Graph.Demand -> (State, Uplc)
walk = |state, list, k, later| {
    (from, start) = nearest(state, list, k)
    (after, base) = need(state, start, later)
    stops = |j| j == k or match Graph.find(state.graph, Item(list, j)) {
        Ok(i) => is_wanted(later, i)
        Err(_) => Bool.False
    }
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
            names: learn($state.graph, learn($state.graph, $state.names, Item(list, $next), head), Rest(list, $next + 1), tail),
            binds: $state.binds.append(Parts(head, tail, drop($next - $at, $list))),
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
            Parts(x, y, value) => Uplc.Case(value, [Uplc.Lam(x, Uplc.Lam(y, $t))])
        }
    }
    $t
}

# Undoes names that turned out to be used at most once. The variables are all smaller than `next`.
tidy : Uplc, U64 -> Uplc
tidy = |term, next| {
    unused = { uses: List.repeat(0, next), depths: List.repeat(0, next), values: List.repeat(Err(Kept), next) }
    (kept, usage) = count(unused, 0, term)
    inline(kept, usage.values)
}

# For each variable: how often it is used, inside how many functions it is bound, and its value if
# that should take its place.
Usage : { uses : List(U64), depths : List(U64), values : List(Try(Uplc, [Kept])) }

# Drops what is never used, and finds what is used once.
count : Usage, U64, Uplc -> (Uplc, Usage)
count = |usage, depth, term| match term {
    Var(x) => {
        # A function may run several times, so what it uses from outside counts twice.
        more = if depth > (usage.depths.get(x) ?? 0) { 2 } else { 1 }
        (term, { ..usage, uses: usage.uses.update(x, |n| n + more) ?? usage.uses })
    }
    App(Lam(x, body), value) => {
        (rest, after) = count({ ..usage, depths: usage.depths.set(x, depth) ?? usage.depths }, depth, body)
        uses = after.uses.get(x) ?? 0
        if uses == 0 {
            return (rest, after)
        }
        (kept, last) = count(after, depth + depth_of(value), value)
        if uses == 1 and parameters(value) < 2 {
            (rest, { ..last, values: last.values.set(x, Ok(kept)) ?? last.values })
        } else {
            (Uplc.App(Uplc.Lam(x, rest), kept), last)
        }
    }
    App(f, a) => {
        (function, after) = count(usage, depth, f)
        (arg, last) = count(after, depth, a)
        (Uplc.App(function, arg), last)
    }
    Lam(x, body) => {
        (rest, after) = count({ ..usage, depths: usage.depths.set(x, depth) ?? usage.depths }, depth, body)
        (Uplc.Lam(x, rest), after)
    }
    Delay(body) => {
        (rest, after) = count(usage, depth, body)
        (Uplc.Delay(rest), after)
    }
    Force(body) => {
        (rest, after) = count(usage, depth, body)
        (Uplc.Force(rest), after)
    }
    Case(on, branches) => {
        (scrutinee, after) = count(usage, depth, on)
        (terms, last) = branches.fold(([], after), |(done, acc), b| {
            (one, following) = count(acc, depth, b)
            (done.append(one), following)
        })
        (Uplc.Case(scrutinee, terms), last)
    }
    Const(_) | Builtin(_) | Error | Constr(_, _) => (term, usage)
}

depth_of : Uplc -> U64
depth_of = |value| match value {
    Lam(_, _) | Delay(_) => 1
    _ => 0
}

parameters : Uplc -> U64
parameters = |term| match term {
    Lam(_, body) => 1 + parameters(body)
    _ => 0
}

inline : Uplc, List(Try(Uplc, [Kept])) -> Uplc
inline = |term, values| match term {
    Var(x) => match values.get(x) {
        Ok(Ok(value)) => inline(value, values)
        _ => term
    }
    Lam(x, body) => Uplc.Lam(x, inline(body, values))
    Delay(body) => Uplc.Delay(inline(body, values))
    Force(body) => match inline(body, values) {
        Delay(now) => now
        other => Uplc.Force(other)
    }
    App(f, a) => Uplc.App(inline(f, values), inline(a, values))
    Case(on, branches) => Uplc.Case(inline(on, values), branches.map(|b| inline(b, values)))
    Const(_) | Builtin(_) | Error | Constr(_, _) => term
}

# Binds once each constant that the script repeats, if this lowers the fees.
hoist : Uplc -> Written
hoist = |term| {
    named = constants(term, []).keep_if(|(c, n)| Estimate.gains_name(c, n)).map_with_index(|(c, _), i| (c, 1000000 + i))
    hoisted = named.fold(name_constants(term, named), |t, (c, name)| Uplc.App(Uplc.Lam(name, t), Uplc.Const(c)))
    { term: hoisted, fee: Estimate.fee(hoisted) }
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

name_constants : Uplc, List((Const, U64)) -> Uplc
name_constants = |term, named| match term {
    Const(c) => named.find_first(|(d, _)| c == d).map_ok(|(_, name)| Uplc.Var(name)) ?? term
    Lam(y, body) => Uplc.Lam(y, name_constants(body, named))
    Delay(body) => Uplc.Delay(name_constants(body, named))
    Force(body) => Uplc.Force(name_constants(body, named))
    App(f, a) => Uplc.App(name_constants(f, named), name_constants(a, named))
    Case(on, branches) => Uplc.Case(name_constants(on, named), branches.map(|b| name_constants(b, named)))
    Constr(tag, args) => Uplc.Constr(tag, args.map(|a| name_constants(a, named)))
    Var(_) | Builtin(_) | Error => term
}

# Cases that can go together in one switch may all be refused by another on the same value.
expect {
    slot = |k| Expr.as_int(Expr.Item(Expr.as_list(Expr.field(Expr.Context, 0)), k))
    is = |k, n| Expr.same_int(slot(k), Expr.int(n))
    # Something that needs a template.
    long = |k| Expr.same_int(Expr.call(Prim.multiply, [slot(k), Expr.call(Prim.add, [slot(k), slot(5)])]), Expr.int(7))
    on = Expr.tag(Expr.Context)
    formula = Expr.Formula.All([
        Switch(on, [All([long(0), long(1)]), All([long(1), long(2)]), is(3, 3)]),
        Switch(on, [Reject, Reject, is(4, 4)]),
    ])
    Uplc.to_script(Gen.script([Expr.Context], formula)).len() > 0
}
