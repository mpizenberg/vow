Cycle :: [].{
    ## The names that need each other in a circle, or are between two circles.
    of : List({ name : Str, needs : List(Str) }) -> List(Str)
    of = |all| {
        left = all.keep_if(|x| all.any(|y| x.needs.contains(y.name)) and all.any(|y| y.needs.contains(x.name)))
        if left.len() == all.len() { left.map(|x| x.name) } else { Cycle.of(left) }
    }
}

expect {
    needs = |name, others| { name, needs: others }
    Cycle.of([needs("a", ["b"]), needs("b", ["c", "d"]), needs("c", ["b"]), needs("d", ["elsewhere"])]) == ["b", "c"]
        and Cycle.of([needs("a", ["a"])]) == ["a"]
        and Cycle.of([needs("a", ["b", "c"]), needs("b", ["c"]), needs("c", [])]) == []
}
