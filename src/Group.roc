# Branches of a switch that have much in common can go through one more switch on the same value.
# What they share is then written and computed once, before it.

import Graph
import Unique

Group :: [].{
    ## Some branches of the switch on `on`.
    Some : { on : U64, members : List(U64) }

    ## Branches that could go together: any two, and all that make the same check.
    candidates : List(Graph.Goal) -> List(Group.Some)
    candidates = |goals| Unique.of(goals.join_map(|goal| match goal {
        Check(_) | Reject => []
        Each(_, _, body) => Group.candidates(body)
        Switch(on, branches) => {
            live = branches.map_with_index(|b, i| (b, i)).drop_if(|(b, _)| b == [Reject])
            pairs = live.join_map(|(_, i)| live.keep_if(|(_, j)| i < j).map(|(_, j)| [i, j]))
            checks = Unique.of(live.join_map(|(b, _)| b.join_map(|g| match g {
                Check(e) => [e]
                _ => []
            })))
            alike = checks.map(|e| live.keep_if(|(b, _)| b.contains(Check(e))).map(|(_, i)| i)).keep_if(|m| m.len() > 2)
            here = Unique.of(pairs.concat(alike)).keep_if(|m| m.len() < live.len())
            here.map(|members| { on, members }).concat(Unique.of(branches).join_map(Group.candidates))
        }
    }))

    ## The same goals, with these branches and those already with them in one group.
    join : List(Graph.Goal), Group.Some -> List(Graph.Goal)
    join = |goals, { on, members }| match members {
        [first, .. as others] => others.fold(goals, |done, other| join_two(done, on, first, other))
        [] => goals
    }
}

join_two : List(Graph.Goal), U64, U64, U64 -> List(Graph.Goal)
join_two = |goals, on, i, j| goals.map(|goal| match goal {
    Check(_) | Reject => goal
    Each(xs, ys, body) => Each(xs, ys, join_two(body, on, i, j))
    Switch(x, branches) => if x == on and is_group(on, branches, i) and branches.get(i) == branches.get(j) {
        # They are in one group already, and can form a smaller one inside.
        inner = branches.get(i) ?? []
        Switch(on, branches.map(|b| if b == inner { join_two(b, on, i, j) } else { b }))
    } else if x == on {
        members = List.map2(group(on, branches, i), group(on, branches, j), |a, b| if a == [Reject] { b } else { a })
        Switch(on, List.map2(branches, members, |b, m| if m == [Reject] { b } else { [Switch(on, members)] }))
    } else {
        Switch(x, branches.map(|b| join_two(b, on, i, j)))
    }
})

is_group : U64, List(List(Graph.Goal)), U64 -> Bool
is_group = |on, branches, i| match branches.get(i) {
    Ok([Switch(x, _)]) => x == on
    _ => Bool.False
}

# All branches of the group that a branch is in, and `Reject` for the others.
group : U64, List(List(Graph.Goal)), U64 -> List(List(Graph.Goal))
group = |on, branches, i| match branches.get(i) {
    Ok([Switch(x, members)]) if x == on => members
    _ => branches.map_with_index(|b, k| if k == i { b } else { [Reject] })
}

expect {
    goals = [Switch(1, [[Check(2)], [Check(3)], [Check(4)], [Reject]])]
    once = Group.join(goals, { on: 1, members: [0, 2] })
    inner = [Switch(1, [[Check(2)], [Reject], [Check(4)], [Reject]])]
    all = [Switch(1, [[Check(2)], [Check(3)], [Check(4)], [Reject]])]
    Group.candidates(goals).len() == 3
        and once == [Switch(1, [inner, [Check(3)], inner, [Reject]])]
            and Group.join(once, { on: 1, members: [1, 2] }) == [Switch(1, [all, all, all, [Reject]])]
}
