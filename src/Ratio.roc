# Quotients of polynomials.

import Int
import Poly

# `by` is everything that was divided by on the way, which only makes sense if it is at least one.
# Then the denominator is positive.
Ratio := { num : Poly, den : Poly, by : List(Poly) }.{
    # The same quotient in the same form.
    is_eq : Ratio, Ratio -> Bool
    is_eq = |a, b| a.num == b.num and a.den == b.den

    of : Poly -> Ratio
    of = |p| { num: p, den: Poly.of(1), by: [] }

    named : Str -> Ratio
    named = |name| Ratio.of(Poly.named(name))

    constant : Int -> Ratio
    constant = |n| Ratio.of(Poly.constant(n))

    is_whole : Ratio -> Bool
    is_whole = |r| r.den == Poly.of(1)

    ## Before rounding a flow, check whether the division is exact for every amount.
    ## The divisors still have to be positive.
    simplify : Ratio -> Ratio
    simplify = |r| if r.is_whole() { r } else {
        match Poly.divide(r.num, r.den) {
            Ok(q) => { ..r, num: q, den: Poly.of(1) }
            Err(_) => r
        }
    }

    plus : Ratio, Ratio -> Ratio
    plus = |a, b| {
        by = a.by.concat(b.by)
        if a.den == b.den {
            { num: Poly.plus(a.num, b.num), den: a.den, by }
        } else {
            { num: Poly.plus(Poly.times(a.num, b.den), Poly.times(b.num, a.den)), den: Poly.times(a.den, b.den), by }
        }
    }

    negate : Ratio -> Ratio
    negate = |a| { ..a, num: Poly.negate(a.num) }

    minus : Ratio, Ratio -> Ratio
    minus = |a, b| Ratio.plus(a, Ratio.negate(b))

    times : Ratio, Ratio -> Ratio
    times = |a, b| {
        by = a.by.concat(b.by)
        if a.num == b.den {
            { num: b.num, den: a.den, by }
        } else if b.num == a.den {
            { num: a.num, den: b.den, by }
        } else {
            { num: Poly.times(a.num, b.num), den: Poly.times(a.den, b.den), by }
        }
    }

    over : Ratio, Ratio -> Ratio
    over = |a, b| Ratio.times(a, { num: b.den, den: b.num, by: b.by.concat(Poly.factors(b.num)) })

    ## `a - b` multiplied by both denominators: positive exactly when `a > b`.
    excess : Ratio, Ratio -> Poly
    excess = |a, b| Poly.minus(Poly.times(a.num, b.den), Poly.times(b.num, a.den))

    map : Ratio, (Poly -> Poly) -> Ratio
    map = |r, f| { num: f(r.num), den: f(r.den), by: r.by.map(f) }

    to_str : Ratio -> Str
    to_str = |r| if Ratio.is_whole(r) { r.num.to_str() } else { "(${r.num.to_str()}) / (${r.den.to_str()})" }
}

expect {
    x = Ratio.named("x")
    half = Ratio.over(x, Ratio.of(Poly.of(2)))
    Ratio.simplify(half) == half and Ratio.simplify(Ratio.plus(half, half)) == x
}

expect {
    x = Ratio.named("x")
    q = Ratio.simplify(Ratio.over(Ratio.times(x, x), x))
    q == x and q.by == [Poly.named("x")]
}
