# Finds numbers that satisfy every hypothesis and break a goal.
#
# Numbers are picked one quantity at a time. What is already picked bounds the next one, and the
# extremes of what remains are tried most often, since that is where contracts break.

import Int
import Poly
import Unique

Example :: [].{
    ## Numbers that break one of the goals, as simple as `simplest` makes them, or none.
    find : List(Poly), List(Poly), U64 -> List((Str, Int))
    find = |hypotheses, goals, tries| goals.fold([], |found, goal| if found.is_empty() {
        facts = against(hypotheses, goal)
        search(facts, goal, tries).map_ok(|picks| simplest(facts, picks).map(|x| (x.name, x.value))) ?? []
    } else { found })

    exists : List(Poly), Poly, U64 -> Bool
    exists = |hypotheses, goal, tries| search(against(hypotheses, goal), goal, tries).is_ok()
}

# Each number is a distance above the least that the numbers before it allow.
Pick : { name : Str, above : Int, value : Int }

# What numbers that break the goal satisfy.
against : List(Poly), Poly -> List(Poly)
against = |hypotheses, goal| hypotheses.append(Poly.minus(Poly.negate(goal), Poly.of(1)))

search : List(Poly), Poly, U64 -> Try(List(Pick), [NoNumbers])
search = |facts, goal, tries| {
    names = Unique.of(facts.join_map(Poly.vars))
    # What the goal is about comes last, so that everything else bounds it.
    order = names.drop_if(|n| Poly.mentions(goal, n)).concat(names.keep_if(|n| Poly.mentions(goal, n)))
    var $seed = 7.U64
    var $tries = 0.U64
    while $tries < tries {
        $seed = next($seed)
        # Rotating the order gives each quantity a turn at being free.
        first = if $tries % 2 == 0 { 0 } else { $seed % order.len().max(1) }
        match pick(facts, random(order.drop_first(first).concat(order.take_first(first)), $seed)) {
            Ok(picks) => return Ok(picks)
            Err(_) => {}
        }
        $tries = $tries + 1
    }
    Err(NoNumbers)
}

# Shortens one distance at a time. What depends on a number follows it, so most results are still
# examples. Every step shortens a distance, and `$budget` limits how many are tried.
simplest : List(Poly), List(Pick) -> List(Pick)
simplest = |facts, picks| {
    var $best = picks
    var $budget = 1000.U64
    var $shorter = Bool.True
    while $shorter {
        $shorter = Bool.False
        for i in $best.map_with_index(|_, i| i) {
            # Zero is tried first, then halves of what is left above the distances that failed.
            var $failed = Int.zero
            var $next = Int.zero
            var $above = $best.get(i).map_ok(|x| x.above) ?? Int.zero
            while Int.is_lt($failed, $above) and $budget > 0 {
                $budget = $budget - 1
                match pick(facts, $best.map_with_index(|x, k| {
                    above = if k == i { $next } else { x.above }
                    { name: x.name, above: |gap| at_most(above, gap) }
                })) {
                    Ok(simpler) => {
                        $best = simpler
                        $above = $next
                        $shorter = Bool.True
                    }
                    Err(_) => {
                        $failed = Int.plus($next, Int.one)
                    }
                }
                $next = Int.plus($failed, share(Int.minus($above, $failed), 2))
            }
        }
    }
    $best
}

# A linear congruential generator is random enough to vary the numbers.
next : U64 -> U64
next = |seed| (seed * 1103515245 + 12345) % 2147483648

# How far each number is above its least, given the room that there is.
Step : { name : Str, above : Try(Int, [Unlimited]) -> Int }

random : List(Str), U64 -> List(Step)
random = |order, seed| order.fold({ seed, steps: [] }, |acc, name| {
    after = next(acc.seed)
    roll = after // 65536
    above = |gap| {
        room = gap ?? Int.of([1, 3, 10, 100, 100000].get(roll % 5) ?? 1)
        match (roll // 5) % 4 {
            0 => Int.zero
            1 => room
            2 => share(room, 2)
            _ => share(room, 2 + (roll // 20) % 50)
        }
    }
    { seed: after, steps: acc.steps.append({ name, above }) }
}).steps

pick : List(Poly), List(Step) -> Try(List(Pick), [NoNumbers])
pick = |facts, steps| {
    var $facts = facts
    var $picks = []
    for step in steps {
        (low, high) = bounds($facts, step.name)?
        gap = high.map_ok(|h| Int.minus(h, low))
        if gap.map_ok(|g| g.is_negative()) ?? Bool.False {
            return Err(NoNumbers)
        }
        above = (step.above)(gap)
        value = Int.plus(low, above)
        $picks = $picks.append({ name: step.name, above, value })
        $facts = $facts.map(|p| Poly.substitute(p, step.name, Poly.constant(value)))
        if $facts.any(|p| Poly.as_constant(p).map_ok(|n| n.is_negative()) ?? Bool.False) {
            return Err(NoNumbers)
        }
    }
    Ok($picks)
}

at_most : Int, Try(Int, [Unlimited]) -> Int
at_most = |n, limit| match limit {
    Ok(most) if Int.is_lt(most, n) => most
    _ => n
}

share : Int, U64 -> Int
share = |n, parts| Int.div_mod(n, Int.of_u64(parts)).map_ok(|(q, _)| q) ?? Int.zero

# The least and the greatest value that the facts about nothing else allow.
bounds : List(Poly), Str -> Try((Int, Try(Int, [Unlimited])), [NoNumbers])
bounds = |facts, name| {
    var $low = Int.zero
    var $high = Err(Unlimited)
    for p in facts {
        if Poly.vars(p) == [name] and Poly.degree(p, name) == 1 {
            part = Poly.linear_in(p, name)
            factor = Poly.as_constant(part.factor) ? |_| NoNumbers
            rest = Poly.as_constant(part.rest) ? |_| NoNumbers
            if factor.is_negative() {
                (most, _) = Int.div_mod(rest, factor.negate()) ? |_| NoNumbers
                tighter = match $high {
                    Ok(h) => Int.is_lt(most, h)
                    Err(_) => Bool.True
                }
                if tighter {
                    $high = Ok(most)
                }
            } else {
                (below, _) = Int.div_mod(rest, factor) ? |_| NoNumbers
                if Int.is_lt($low, below.negate()) {
                    $low = below.negate()
                }
            }
        }
    }
    Ok(($low, $high))
}

known : List((Str, Int)), Poly -> Int
known = |values, p| Poly.evaluate(p, |v| values.find_first(|(n, _)| n == v).map_ok(|(_, n)| n)) ?? Int.zero

# Numbers far from zero, and tied to each other, are found too.
expect {
    v = |name| Poly.named(name)
    large = Poly.minus(v("a"), Poly.of(4611686018427387903))
    ties = [large, Poly.minus(v("b"), v("a")), Poly.minus(v("a"), v("b")), Poly.minus(Poly.times(v("b"), v("c")), v("d"))]
    values = Example.find(ties, [Poly.minus(v("a"), v("d"))], 3000)
    !values.is_empty() and ties.all(|p| !known(values, p).is_negative()) and known(values, Poly.minus(v("a"), v("d"))).is_negative()
}
# There is nothing to find when the goal follows.
expect Example.find([Poly.minus(Poly.named("a"), Poly.named("b"))], [Poly.minus(Poly.named("a"), Poly.named("b"))], 3000) == []
# Of all prices with a rounded payment, one of the simplest is found.
expect {
    v = |name| Poly.named(name)
    whole = |name| Poly.minus(v(name), Poly.of(1))
    owed = Poly.times(v("n"), v("num"))
    paid = Poly.times(v("paid"), v("den"))
    rounded = Poly.minus(Poly.plus(paid, Poly.minus(v("den"), Poly.of(1))), owed)
    found = Example.find([whole("n"), whole("den"), rounded], [Poly.minus(paid, owed)], 3000)
    !found.is_empty() and found.all(|(_, x)| !Int.is_lt(Int.of(2), x))
}
