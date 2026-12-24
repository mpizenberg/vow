# Quotients of polynomials. Denominators are positive whenever a contract is well formed.

import Int
import Poly

Ratio := { num : Poly, den : Poly }.{
    # The same quotient in the same form.
    is_eq : Ratio, Ratio -> Bool
    is_eq = |a, b| a.num == b.num and a.den == b.den

    of : Poly -> Ratio
    of = |p| { num: p, den: Poly.of(1) }

    zero : Ratio
    zero = Ratio.of(Poly.zero)

    named : Str -> Ratio
    named = |name| Ratio.of(Poly.named(name))

    constant : Int -> Ratio
    constant = |n| Ratio.of(Poly.constant(n))

    is_whole : Ratio -> Bool
    is_whole = |r| r.den == Poly.of(1)

    plus : Ratio, Ratio -> Ratio
    plus = |a, b| if a.den == b.den {
        { num: Poly.plus(a.num, b.num), den: a.den }
    } else {
        { num: Poly.plus(Poly.times(a.num, b.den), Poly.times(b.num, a.den)), den: Poly.times(a.den, b.den) }
    }

    negate : Ratio -> Ratio
    negate = |a| { ..a, num: Poly.negate(a.num) }

    minus : Ratio, Ratio -> Ratio
    minus = |a, b| Ratio.plus(a, Ratio.negate(b))

    times : Ratio, Ratio -> Ratio
    times = |a, b| if a.num == b.den {
        { num: b.num, den: a.den }
    } else if b.num == a.den {
        { num: a.num, den: b.den }
    } else {
        { num: Poly.times(a.num, b.num), den: Poly.times(a.den, b.den) }
    }

    over : Ratio, Ratio -> Ratio
    over = |a, b| Ratio.times(a, { num: b.den, den: b.num })

    ## `a - b` multiplied by both denominators: positive exactly when `a > b`.
    excess : Ratio, Ratio -> Poly
    excess = |a, b| Poly.minus(Poly.times(a.num, b.den), Poly.times(b.num, a.den))

    map : Ratio, (Poly -> Poly) -> Ratio
    map = |r, f| { num: f(r.num), den: f(r.den) }

    to_str : Ratio -> Str
    to_str = |r| if Ratio.is_whole(r) { r.num.to_str() } else { "(${r.num.to_str()}) / (${r.den.to_str()})" }
}
