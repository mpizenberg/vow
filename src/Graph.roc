# The expressions of a formula, each stored once and known by its number. Parts come before what is
# made of them.

import Const
import Expr

Graph := { nodes : List(Node), index : Dict(Node, U64), constants : List(Const) }.{
    Node : [
        Context,
        Free(Str),
        # An index into `constants`.
        Lit(U64),
        Call(U64, List(U64)),
        Item(U64, U64),
        Rest(U64, U64),
        Fst(U64),
        Snd(U64),
    ]

    ## What is left to check. All goals of a list must hold.
    Goal := [
        Check(U64),
        # The way that each case takes, and the ways, so that what cases share is there once.
        Switch(U64, List(U64), List(List(Graph.Goal))),
        Each(U64, U64, List(Graph.Goal)),
        Reject,
    ].{
        is_eq : Graph.Goal, Graph.Goal -> Bool
        is_eq = |a, b| match (a, b) {
            (Check(x), Check(y)) => x == y
            (Switch(x, xs, ps), Switch(y, ys, qs)) => x == y and xs == ys and ps == qs
            (Each(x, xs, p), Each(y, ys, q)) => x == y and xs == ys and p == q
            (Reject, Reject) => Bool.True
            _ => Bool.False
        }
    }

    ## How many places use each expression.
    Demand : List(U64)

    empty : Graph
    empty = { nodes: [], index: Dict.empty(), constants: [] }

    node : Graph, U64 -> Node
    node = |g, i| g.nodes.get(i) ?? Context

    add : Graph, Node -> (Graph, U64)
    add = |g, n| match g.index.get(n) {
        Ok(i) => (g, i)
        Err(_) => {
            i = g.nodes.len()
            ({ ..g, nodes: g.nodes.append(n), index: g.index.insert(n, i) }, i)
        }
    }

    ## The number of an expression that the graph has.
    find : Graph, Node -> Try(U64, [Absent])
    find = |g, n| g.index.get(n).map_err(|_| Absent)

    constant : Graph, U64 -> Try(Const, [NotConstant])
    constant = |g, i| match Graph.node(g, i) {
        Lit(c) => g.constants.get(c).map_err(|_| NotConstant)
        _ => Err(NotConstant)
    }

    parts : Node -> List(U64)
    parts = |n| match n {
        Context | Free(_) | Lit(_) => []
        Call(_, args) => args
        Item(x, _) | Rest(x, _) | Fst(x) | Snd(x) => [x]
    }

    ## The same operation on other parts.
    of_parts : Node, List(U64) -> Node
    of_parts = |n, ids| match (n, ids) {
        (Call(f, _), _) => Call(f, ids)
        (Item(_, k), [x]) => Item(x, k)
        (Rest(_, k), [x]) => Rest(x, k)
        (Fst(_), [x]) => Fst(x)
        (Snd(_), [x]) => Snd(x)
        _ => n
    }

    insert : Graph, Expr -> (Graph, U64)
    insert = |g, e| match e {
        Context => Graph.add(g, Context)
        Free(name) => Graph.add(g, Free(name))
        Lit(c) => match g.constants.find_first_index(|d| c == d) {
            Ok(i) => Graph.add(g, Lit(i))
            Err(_) => Graph.add({ ..g, constants: g.constants.append(c) }, Lit(g.constants.len()))
        }
        Call(f, args) => {
            (after, ids) = insert_all(g, args)
            Graph.add(after, Call(f, ids))
        }
        Rest(x, 0) => Graph.insert(g, x)
        Rest(x, k) => {
            (after, list) = Graph.insert(g, x)
            with_rests(after, list, k)
        }
        Item(x, k) => {
            (one, list) = Graph.insert(g, x)
            (after, _) = with_rests(one, list, k + 1)
            Graph.add(after, Item(list, k))
        }
        Fst(x) | Snd(x) => {
            (one, pair) = Graph.insert(g, x)
            (two, first) = Graph.add(one, Fst(pair))
            (after, second) = Graph.add(two, Snd(pair))
            (after, if e == Expr.Fst(x) { first } else { second })
        }
    }

    ## A formula as goals, with unconditional checks first, so that what they compute is available to
    ## every branch.
    goals : Graph, Expr.Formula -> (Graph, List(Graph.Goal))
    goals = |g, formula| match formula {
        Check(e) => {
            (after, i) = Graph.insert(g, e)
            (after, [Check(i)])
        }
        All(list) => {
            (after, all) = goals_of(g, list)
            (after, Graph.ordered(all.join()))
        }
        Switch(e, branches) => {
            (one, on) = Graph.insert(g, e)
            (after, all) = goals_of(one, branches)
            (after, [Switch(on, all.map_with_index(|_, i| i), all)])
        }
        Each(xs, ys, body) => {
            (one, items) = Graph.insert(g, xs)
            (two, plans) = Graph.insert(one, ys)
            (after, inner) = Graph.goals(two, body)
            (after, [Each(items, plans, inner)])
        }
        Reject => (g, [Reject])
    }

    ordered : List(Graph.Goal) -> List(Graph.Goal)
    ordered = |all| {
        of_rank = |k| all.keep_if(|goal| k == match goal {
            Switch(_, _, _) => 1
            Each(_, _, _) => 2
            _ => 0
        })
        of_rank(0.U64).concat(of_rank(1)).concat(of_rank(2))
    }

    nothing : Graph -> Graph.Demand
    nothing = |g| List.repeat(0, g.nodes.len())

    ## One more use of an expression. What is already known has no parts to compute.
    want : Graph, List(U64), Graph.Demand, U64 -> Graph.Demand
    want = |g, names, demand, i| {
        before = demand.get(i) ?? 0
        now = demand.set(i, before + 1) ?? []
        if before > 0 or (names.get(i) ?? 0) > 0 {
            return now
        }
        match Graph.node(g, i) {
            Context | Free(_) | Lit(_) => now
            Call(_, args) => args.fold(now, |d, p| Graph.want(g, names, d, p))
            Item(x, _) | Rest(x, _) | Fst(x) | Snd(x) => Graph.want(g, names, now, x)
        }
    }

    want_goals : Graph, List(U64), Graph.Demand, List(Graph.Goal) -> Graph.Demand
    want_goals = |g, names, demand, list| list.fold(demand, |d, goal| match goal {
        Check(i) => Graph.want(g, names, d, i)
        Switch(on, _, ways) => ways.fold(Graph.want(g, names, d, on), |acc, b| Graph.want_goals(g, names, acc, b))
        Each(xs, ys, body) => Graph.want_goals(g, names, Graph.want(g, names, Graph.want(g, names, d, xs), ys), body)
        Reject => d
    })
}

insert_all : Graph, List(Expr) -> (Graph, List(U64))
insert_all = |g, es| es.fold((g, []), |(acc, ids), e| {
    (after, i) = Graph.insert(acc, e)
    (after, ids.append(i))
})

goals_of : Graph, List(Expr.Formula) -> (Graph, List(List(Graph.Goal)))
goals_of = |g, list| list.fold((g, []), |(acc, all), f| {
    (after, one) = Graph.goals(acc, f)
    (after, all.append(one))
})

# Every tail of a list up to `k`, because taking the list apart gives them all.
with_rests : Graph, U64, U64 -> (Graph, U64)
with_rests = |g, list, k| {
    var $g = g
    var $last = list
    var $i = 1
    while $i <= k {
        (after, i) = Graph.add($g, Rest(list, $i))
        $g = after
        $last = i
        $i = $i + 1
    }
    ($g, $last)
}

slot : U64 -> Expr
slot = |k| Expr.as_int(Expr.field(Expr.Context, k))

expect {
    (g, all) = Graph.goals(Graph.empty, Expr.Formula.All([Expr.less(slot(0), slot(1)), Expr.at_most(slot(1), Expr.int(2))]))
    demand = Graph.want_goals(g, Graph.nothing(g), Graph.nothing(g), all)
    (_, shared) = Graph.insert(g, slot(1))
    all.len() == 2 and g.constants.len() == 1 and demand.get(shared) == Ok(2)
}
