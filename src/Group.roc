# Branches of a switch that have much in common can go through one more switch on the same value.
# What they share is then written and computed once, before it.

import Graph

Group :: [].{
    ## Two branches of the switch on `on`.
    Pair : { on : U64, i : U64, j : U64 }

    ## Every pair of branches that could go together.
    pairs : List(Graph.Goal) -> List(Group.Pair)
    pairs = |goals| goals.join_map(|goal| match goal {
        Check(_) | Reject => []
        Each(_, _, body) => Group.pairs(body)
        Switch(on, branches) => {
            live = branches.map_with_index(|b, i| (b, i)).drop_if(|(b, _)| b == [Reject]).map(|(_, i)| i)
            here = if live.len() < 3 { [] } else { live.join_map(|i| live.keep_if(|j| i < j).map(|j| { on, i, j })) }
            here.concat(branches.join_map(Group.pairs))
        }
    })

    ## The same goals, with two branches and those already with them in one group.
    join : List(Graph.Goal), Group.Pair -> List(Graph.Goal)
    join = |goals, pair| goals.map(|goal| match goal {
        Check(_) | Reject => goal
        Each(xs, ys, body) => Each(xs, ys, Group.join(body, pair))
        Switch(on, branches) => if on == pair.on {
            members = List.map2(group(on, branches, pair.i), group(on, branches, pair.j), |a, b| if a == [Reject] { b } else { a })
            Switch(on, List.map2(branches, members, |b, m| if m == [Reject] { b } else { [Switch(on, members)] }))
        } else {
            Switch(on, branches.map(|b| Group.join(b, pair)))
        }
    })
}

# All branches of the group that a branch is in, and `Reject` for the others.
group : U64, List(List(Graph.Goal)), U64 -> List(List(Graph.Goal))
group = |on, branches, i| match branches.get(i) {
    Ok([Switch(x, members)]) if x == on => members
    _ => branches.map_with_index(|b, k| if k == i { b } else { [Reject] })
}

expect {
    goals = [Switch(1, [[Check(2)], [Check(3)], [Check(4)], [Reject]])]
    once = Group.join(goals, { on: 1, i: 0, j: 2 })
    inner = [Switch(1, [[Check(2)], [Reject], [Check(4)], [Reject]])]
    all = [Switch(1, [[Check(2)], [Check(3)], [Check(4)], [Reject]])]
    Group.pairs(goals).len() == 3
        and once == [Switch(1, [inner, [Check(3)], inner, [Reject]])]
            and Group.join(once, { on: 1, i: 1, j: 2 }) == [Switch(1, [all, all, all, [Reject]])]
}
