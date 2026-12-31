# Polynomials with integer coefficients over named quantities, such as `pool.asset`.
#
# Everything a contract computes is a ratio of two of these, so divisions and their rounding
# become inequalities between polynomials.

import Int
import Ledger

Poly := { terms : List({ vars : List(Str), factor : Int }) }.{
    # Terms are sorted by `vars_order`, with no zero factor, so equal polynomials look the same.
    is_eq : Poly, Poly -> Bool
    is_eq = |a, b| a.terms == b.terms

    zero : Poly
    zero = { terms: [] }

    of : I128 -> Poly
    of = |n| Poly.constant(Int.of(n))

    constant : Int -> Poly
    constant = |n| { terms: if n.is_zero() { [] } else { [{ vars: [], factor: n }] } }

    named : Str -> Poly
    named = |name| { terms: [{ vars: [name], factor: Int.one }] }

    plus : Poly, Poly -> Poly
    plus = |a, b| {
        var $out = List.with_capacity(a.terms.len() + b.terms.len())
        var $i = 0
        var $j = 0
        while $i < a.terms.len() or $j < b.terms.len() {
            match (a.terms.get($i), b.terms.get($j)) {
                (Ok(x), Ok(y)) => match vars_order(x.vars, y.vars) {
                    Before => {
                        $out = $out.append(x)
                        $i = $i + 1
                    }
                    After => {
                        $out = $out.append(y)
                        $j = $j + 1
                    }
                    Same => {
                        sum = Int.plus(x.factor, y.factor)
                        if !sum.is_zero() {
                            $out = $out.append({ vars: x.vars, factor: sum })
                        }
                        $i = $i + 1
                        $j = $j + 1
                    }
                }
                (Ok(x), Err(_)) => {
                    $out = $out.append(x)
                    $i = $i + 1
                }
                (Err(_), Ok(y)) => {
                    $out = $out.append(y)
                    $j = $j + 1
                }
                _ => {
                    break
                }
            }
        }
        { terms: $out }
    }

    scale : Poly, Int -> Poly
    scale = |a, k| if k.is_zero() { Poly.zero } else { { terms: a.terms.map(|t| { ..t, factor: Int.times(t.factor, k) }) } }

    negate : Poly -> Poly
    negate = |a| Poly.scale(a, Int.of(-1))

    minus : Poly, Poly -> Poly
    minus = |a, b| Poly.plus(a, Poly.negate(b))

    times : Poly, Poly -> Poly
    times = |a, b| b.terms.fold(Poly.zero, |sum, t| Poly.plus(sum, times_term(a, t)))

    is_zero : Poly -> Bool
    is_zero = |a| a.terms.is_empty()

    as_constant : Poly -> Try(Int, [NotConstant])
    as_constant = |a| match a.terms {
        [] => Ok(Int.zero)
        [{ vars: [], factor }] => Ok(factor)
        _ => Err(NotConstant)
    }

    is_unit : Poly -> Bool
    is_unit = |a| a == Poly.of(1) or a == Poly.of(-1)

    vars : Poly -> List(Str)
    vars = |a| a.terms.fold([], |found, t| t.vars.fold(found, |acc, v| if acc.contains(v) { acc } else { acc.append(v) }))

    mentions : Poly, Str -> Bool
    mentions = |a, name| a.terms.any(|t| t.vars.contains(name))

    ## Highest power of a variable.
    degree : Poly, Str -> U64
    degree = |a, name| a.terms.fold(0, |d, t| d.max(t.vars.count_if(|v| v == name)))

    ## Splits `a` as `factor * name + rest`, for a variable of degree at most one.
    linear_in : Poly, Str -> { factor : Poly, rest : Poly }
    linear_in = |a, name| {
        factor: { terms: a.terms.keep_if(|t| t.vars.contains(name)).map(|t| { ..t, vars: t.vars.drop_if(|v| v == name) }) },
        rest: { terms: a.terms.drop_if(|t| t.vars.contains(name)) },
    }

    ## `a / b` when it leaves no remainder.
    divide : Poly, Poly -> Try(Poly, [Inexact])
    divide = |a, b| match (a.terms.last(), b.terms.last()) {
        (Err(_), _) => Ok(Poly.zero)
        (Ok(x), Ok(y)) => {
            left = without(x.vars, y.vars)?
            (q, r) = Int.quot_rem(x.factor, y.factor) ? |_| Inexact
            if !r.is_zero() {
                return Err(Inexact)
            }
            first = { terms: [{ vars: left, factor: q }] }
            remainder = Poly.minus(a, Poly.times(first, b))
            others = Poly.divide(remainder, b)?
            Ok(Poly.plus(first, others))
        }
        _ => Err(Inexact)
    }

    ## Substitutes several variables at once: values may mention the variables they replace.
    replace : Poly, List({ name : Str, value : Poly }) -> Poly
    replace = |a, all| {
        if !all.any(|x| Poly.mentions(a, x.name)) {
            return a
        }
        a.terms.fold(Poly.zero, |sum, t| Poly.plus(sum, t.vars.fold({ terms: [{ vars: [], factor: t.factor }] }, |product, v| {
            Poly.times(product, all.find_first(|x| x.name == v).map_ok(|x| x.value) ?? Poly.named(v))
        })))
    }

    substitute : Poly, Str, Poly -> Poly
    substitute = |a, name, value| {
        if !Poly.mentions(a, name) {
            return a
        }
        a.terms.fold(Poly.zero, |sum, t| {
            others = t.vars.drop_if(|v| v == name)
            power = t.vars.len() - others.len()
            var $product = { terms: [{ vars: others, factor: t.factor }] }
            var $k = 0
            while $k < power {
                $product = Poly.times($product, value)
                $k = $k + 1
            }
            Poly.plus(sum, $product)
        })
    }

    ## Every term has a positive factor, so it is non-negative when all its variables are.
    all_positive : Poly -> Bool
    all_positive = |a| a.terms.all(|t| !t.factor.is_negative())

    ## Divides all factors by their greatest common divisor.
    reduced : Poly -> Poly
    reduced = |a| {
        g = a.terms.fold(Int.zero, |acc, t| gcd(acc, t.factor.abs()))
        if g.is_zero() or g == Int.one {
            a
        } else {
            { terms: a.terms.map(|t| { ..t, factor: Int.quot_rem(t.factor, g).map_ok(|(q, _)| q) ?? t.factor }) }
        }
    }

    ## Divides by the number that all terms share, and by those of the given factors that divide
    ## it. If these are positive, the result is negative exactly when the original is.
    simplest : Poly, List(Poly) -> Poly
    simplest = |p, dividers| {
        small = Poly.reduced(p)
        if small.terms.is_empty() {
            return small
        }
        smaller = dividers.fold(Err(Inexact), |found, f| if found.is_ok() { found } else { Poly.divide(small, f) })
        match smaller {
            Err(_) => small
            Ok(q) => Poly.simplest(q, dividers)
        }
    }

    ## The variables that all terms share, and what is left without them if that is not a number.
    factors : Poly -> List(Poly)
    factors = |p| match Poly.vars(p).find_first(|v| p.terms.all(|t| t.vars.contains(v))) {
        Ok(v) => [Poly.named(v)].concat(Poly.factors(Poly.divide(p, Poly.named(v)) ?? Poly.of(1)))
        Err(_) => if Poly.vars(p).is_empty() { [] } else { [Poly.reduced(p)] }
    }

    evaluate : Poly, (Str -> Try(Int, err)) -> Try(Int, err)
    evaluate = |a, lookup| a.terms.fold_try(Int.zero, |sum, t| {
        product = t.vars.fold_try(t.factor, |acc, v| {
            x = lookup(v)?
            Ok(Int.times(acc, x))
        })?
        Ok(Int.plus(sum, product))
    })

    to_str : Poly -> Str
    to_str = |a| {
        if a.terms.is_empty() {
            return "0"
        }
        a.terms.map_with_index(|t, i| {
            size = t.factor.abs()
            sign = if t.factor.is_negative() { if i == 0 { "-" } else { " - " } } else if i == 0 { "" } else { " + " }
            names = t.vars->Str.join_with(" * ")
            text = if t.vars.is_empty() { size.to_str() } else if size == Int.one { names } else { "${size.to_str()} * ${names}" }
            sign.concat(text)
        })->Str.join_with("")
    }
}

times_term : Poly, { vars : List(Str), factor : Int } -> Poly
times_term = |a, t| { terms: a.terms.map(|x| { vars: merge(x.vars, t.vars), factor: Int.times(x.factor, t.factor) }) }

without : List(Str), List(Str) -> Try(List(Str), [Inexact])
without = |from, removed| removed.fold_try(from, |left, v| {
    i = left.find_first_index(|w| w == v) ? |_| Inexact
    Ok(left.drop_at(i))
})

merge : List(Str), List(Str) -> List(Str)
merge = |xs, ys| if ys.is_empty() { xs } else { xs.concat(ys).sort_with(name_order) }

name_order : Str, Str -> [Before, Same, After]
name_order = |a, b| if a == b { Same } else { Ledger.byte_order(a.to_utf8(), b.to_utf8()) }

# Lexicographic order of exponents, which multiplying both sides by a term preserves.
vars_order : List(Str), List(Str) -> [Before, Same, After]
vars_order = |xs, ys| {
    var $i = 0
    for x in xs {
        match ys.get($i) {
            Err(_) => return After
            Ok(y) => if x != y {
                return name_order(y, x)
            }
        }
        $i = $i + 1
    }
    if xs.len() == ys.len() { Same } else { Before }
}

gcd : Int, Int -> Int
gcd = |a, b| if b.is_zero() { a } else { gcd(b, Int.quot_rem(a, b).map_ok(|(_, r)| r) ?? Int.zero) }

px : Poly
px = Poly.named("x")

py : Poly
py = Poly.named("y")

expect Poly.times(Poly.plus(px, py), Poly.minus(px, py)) == Poly.minus(Poly.times(px, px), Poly.times(py, py))
expect Poly.replace(px, [{ name: "x", value: py }, { name: "y", value: px }]) == py
expect Poly.substitute(Poly.times(px, px), "x", Poly.plus(py, Poly.of(1))).to_str() == "1 + 2 * y + y * y"
expect Poly.linear_in(Poly.plus(Poly.times(px, py), Poly.of(3)), "x") == { factor: py, rest: Poly.of(3) }
expect Poly.reduced(Poly.plus(Poly.scale(px, Int.of(6)), Poly.of(-9))).to_str() == "-3 + 2 * x"
expect Poly.divide(Poly.minus(Poly.times(px, px), Poly.times(py, py)), Poly.plus(px, py)) == Ok(Poly.minus(px, py))
expect Poly.divide(Poly.plus(Poly.times(px, py), Poly.of(1)), px) == Err(Inexact)
