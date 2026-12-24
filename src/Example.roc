# Finds numbers that satisfy every hypothesis and break a goal.
#
# Numbers are picked one quantity at a time. What is already picked bounds the next one, and the
# extremes of what remains are tried most often, since that is where contracts break.

import Int
import Poly

Example :: [].{
    find : List(Poly), List(Poly), U64 -> List((Str, Int))
    find = |hypotheses, goals, tries| goals.fold([], |found, goal| if found.is_empty() { search(hypotheses.append(broken(goal)), goal, tries) } else { found })
}

broken : Poly -> Poly
broken = |goal| Poly.minus(Poly.negate(goal), Poly.of(1))

search : List(Poly), Poly, U64 -> List((Str, Int))
search = |facts, goal, tries| {
    names = unique(facts.join_map(Poly.vars))
    # What the goal is about comes last, so that everything else bounds it.
    order = names.drop_if(|n| Poly.mentions(goal, n)).concat(names.keep_if(|n| Poly.mentions(goal, n)))
    var $seed = 7.U64
    var $tries = 0.U64
    while $tries < tries {
        $seed = next($seed)
        # Rotating the order gives each quantity a turn at being free.
        first = if $tries % 2 == 0 { 0 } else { $seed % order.len().max(1) }
        match pick(facts, order.drop_first(first).concat(order.take_first(first)), $seed) {
            Ok(values) => return values
            Err(_) => {}
        }
        $tries = $tries + 1
    }
    []
}

# A linear congruential generator is random enough to vary the numbers.
next : U64 -> U64
next = |seed| (seed * 1103515245 + 12345) % 2147483648

unique : List(Str) -> List(Str)
unique = |names| names.fold([], |all, n| if all.contains(n) { all } else { all.append(n) })

pick : List(Poly), List(Str), U64 -> Try(List((Str, Int)), [NoNumbers])
pick = |facts, order, seed| {
    var $facts = facts
    var $values = []
    var $seed = seed
    for name in order {
        (low, high) = bounds($facts, name)?
        $seed = next($seed)
        roll = $seed // 65536
        # Without a limit, small numbers keep the example readable.
        most = high ?? Int.plus(low, Int.of([1, 3, 10, 100, 100000].get(roll % 5) ?? 1))
        if Int.is_lt(most, low) {
            return Err(NoNumbers)
        }
        gap = Int.minus(most, low)
        value = match (roll // 5) % 4 {
            0 => low
            1 => most
            2 => Int.plus(low, share(gap, 2))
            _ => Int.plus(low, share(gap, 2 + (roll // 20) % 50))
        }
        $values = $values.append((name, value))
        $facts = $facts.map(|p| Poly.substitute(p, name, Poly.constant(value)))
        if $facts.any(|p| Poly.as_constant(p).map_ok(|n| n.is_negative()) ?? Bool.False) {
            return Err(NoNumbers)
        }
    }
    Ok($values)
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
