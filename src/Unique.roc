Unique :: [].{
    ## The items of a list without repetitions, in the order they first appear.
    of : List(a) -> List(a) where [a.is_eq : a, a -> Bool]
    of = |items| items.fold([], |all, x| if all.contains(x) { all } else { all.append(x) })
}

expect Unique.of([2.U64, 1, 2, 3, 1]) == [2, 1, 3]
