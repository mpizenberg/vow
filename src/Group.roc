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
        Switch(on, which, ways) => {
            live = which.map_with_index(|w, i| (ways.get(w) ?? [], i)).drop_if(|(b, _)| b == [Reject])
            pairs = live.join_map(|(_, i)| live.keep_if(|(_, j)| i < j).map(|(_, j)| [i, j]))
            checks = Unique.of(live.join_map(|(b, _)| b.join_map(|g| match g {
                Check(e) => [e]
                _ => []
            })))
            alike = checks.map(|e| live.keep_if(|(b, _)| b.contains(Check(e))).map(|(_, i)| i)).keep_if(|m| m.len() > 2)
            here = Unique.of(pairs.concat(alike)).keep_if(|m| m.len() < live.len())
            here.map(|members| { on, members }).concat(ways.join_map(Group.candidates))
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
    Switch(x, which, ways) if x == on => {
        (a, b) = (which.get(i) ?? 0, which.get(j) ?? 0)
        if a == b {
            # They are in one group already, and can form a smaller one inside.
            Switch(on, which, ways.update(a, |w| join_two(w, on, i, j)) ?? ways)
        } else {
            (which_a, ways_a) = group(on, which, ways, a)
            (which_b, ways_b) = group(on, which, ways, b)
            inner = which.map_with_index(|w, k| if w == b { ways_a.len() + (which_b.get(k) ?? 0) } else { which_a.get(k) ?? 0 })
            both = [Switch(on, inner, ways_a.concat(ways_b))]
            Switch(on, which.map(|w| if w == b { a } else { w }), ways.map_with_index(|w, k| if k == a { both } else if k == b { [Reject] } else { w }))
        }
    }
    Switch(x, which, ways) => Switch(x, which, ways.map(|w| join_two(w, on, i, j)))
})

# A way as a group: which of its own ways each case takes. Other cases never get there.
group : U64, List(U64), List(List(Graph.Goal)), U64 -> (List(U64), List(List(Graph.Goal)))
group = |on, which, ways, a| match ways.get(a) {
    Ok([Switch(x, inner, own)]) if x == on => (inner, own)
    Ok(way) => (which.map(|w| if w == a { 0 } else { 1 }), [way, [Reject]])
    Err(_) => (which.map(|_| 0), [[Reject]])
}

expect {
    (one, two, three, none) = ([Check(2)], [Check(3)], [Check(4)], [Reject])
    once = Group.join([Switch(1, [0, 1, 2, 3], [one, two, three, none])], { on: 1, members: [0, 2] })
    # The cases of a group can form a smaller one inside.
    all = Group.join(once, { on: 1, members: [1, 2] })
    both = [Switch(1, [0, 1, 2, 1], [one, none, three, none])]
    Group.candidates([Switch(1, [0, 1, 2, 3], [one, two, three, none])]).len() == 3
        and once == [Switch(1, [0, 1, 0, 3], [both, two, none, none])]
            and all.len() == 1 and Group.join(all, { on: 1, members: [0, 2] }) != all
}
