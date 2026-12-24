# Proofs that a polynomial is never negative, and their checker.
#
# All quantities are integers that are zero or more. A proof removes one quantity at a time: if
# `scale * goal = factor * hypothesis + rest`, with `scale` positive, `factor` and `rest` not
# negative, then the goal is not negative either. Checking a proof only expands polynomials, so
# trusting a proof means trusting `Proof.check` and not the search that found it.

import Poly

Proof := [
    # Every term of the goal has a positive factor, once each quantity known to be at least one is
    # written as one plus the rest of it.
    Evident,
    # Were the goal negative, it would be at most -1, and zero would be at most -1.
    Absurd(Proof),
    # Two opposite hypotheses say what a quantity equals, so it can be replaced everywhere.
    Replace({ name : Str, hypothesis : U64, opposite : U64, proof : Proof }),
    Step({ scale : Poly, factor : Poly, hypothesis : U64, factor_proof : Proof, rest_proof : Proof }),
].{
    ## Whether `proof` shows that `goal` is at least zero when all hypotheses are.
    check : List(Poly), Poly, Proof -> Bool
    check = |hypotheses, goal, proof| match proof {
        Evident => Poly.all_positive(shifted(hypotheses, goal))
        Absurd(p) => Proof.check(hypotheses.append(opposite(goal)), Poly.of(-1), p)
        Replace(r) => match (hypotheses.get(r.hypothesis), hypotheses.get(r.opposite)) {
            (Ok(h), Ok(o)) if Poly.is_zero(Poly.plus(h, o)) => match value_of(h, r.name) {
                Ok(value) => {
                    (known, wanted) = replaced(hypotheses, goal, r.name, value)
                    Proof.check(known, wanted, r.proof)
                }
                Err(_) => Bool.False
            }
            _ => Bool.False
        }
        Step(s) => match hypotheses.get(s.hypothesis) {
            Ok(h) => {
                rest = Poly.minus(Poly.times(s.scale, goal), Poly.times(s.factor, h))
                is_positive(hypotheses, s.scale)
                    and Proof.check(hypotheses, s.factor, s.factor_proof)
                    and Proof.check(hypotheses, rest, s.rest_proof)
            }
            Err(_) => Bool.False
        }
    }

    ## Looks for a proof with at most `depth` steps on any path.
    find : List(Poly), Poly, U64 -> Try(Proof, [NotFound])
    find = |hypotheses, goal, depth| {
        match equality(hypotheses) {
            Ok(e) => {
                (known, wanted) = replaced(hypotheses, goal, e.name, e.value)
                proof = Proof.find(known, wanted, depth)?
                return Ok(Proof.Replace({ name: e.name, hypothesis: e.hypothesis, opposite: e.opposite, proof }))
            }
            Err(_) => {}
        }
        var $limit = 0
        while $limit <= depth {
            match search(hypotheses, goal, $limit) {
                Ok(proof) => return Ok(proof)
                Err(_) => {}
            }
            match search(hypotheses.append(opposite(goal)), Poly.of(-1), $limit) {
                Ok(proof) => return Ok(Proof.Absurd(proof))
                Err(_) => {}
            }
            $limit = $limit + 1
        }
        Err(NotFound)
    }

    size : Proof -> U64
    size = |proof| match proof {
        Evident => 0
        Absurd(p) => Proof.size(p)
        Replace(r) => Proof.size(r.proof)
        Step(s) => 1 + Proof.size(s.factor_proof) + Proof.size(s.rest_proof)
    }
}

# What a quantity equals when `p` is zero.
value_of : Poly, Str -> Try(Poly, [Unclear])
value_of = |p, name| {
    part = Poly.linear_in(p, name)
    if Poly.mentions(part.rest, name) {
        Err(Unclear)
    } else if part.factor == Poly.of(1) {
        Ok(Poly.negate(part.rest))
    } else if part.factor == Poly.of(-1) {
        Ok(part.rest)
    } else {
        Err(Unclear)
    }
}

# What replaces a quantity is not negative either.
replaced : List(Poly), Poly, Str, Poly -> (List(Poly), Poly)
replaced = |hypotheses, goal, name, value| {
    put = |p| Poly.substitute(p, name, value)
    (hypotheses.map(put).append(value), put(goal))
}

equality : List(Poly) -> Try({ name : Str, value : Poly, hypothesis : U64, opposite : U64 }, [NotFound])
equality = |hypotheses| {
    var $i = 0
    for h in hypotheses {
        names = Poly.vars(h).keep_if(|name| value_of(h, name).is_ok())
        match (names.first(), hypotheses.find_first_index(|o| Poly.is_zero(Poly.plus(h, o)))) {
            (Ok(name), Ok(j)) => return Ok({ name, value: value_of(h, name) ?? Poly.zero, hypothesis: $i, opposite: j })
            _ => {}
        }
        $i = $i + 1
    }
    Err(NotFound)
}

opposite : Poly -> Poly
opposite = |goal| Poly.minus(Poly.negate(goal), Poly.of(1))

shifted : List(Poly), Poly -> Poly
shifted = |hypotheses, p| {
    at_least_one = |v| hypotheses.contains(Poly.minus(Poly.named(v), Poly.of(1)))
    Poly.vars(p).keep_if(at_least_one).fold(p, |acc, v| Poly.substitute(acc, v, Poly.plus(Poly.named(v), Poly.of(1))))
}

is_positive : List(Poly), Poly -> Bool
is_positive = |hypotheses, p| {
    q = shifted(hypotheses, p)
    Poly.all_positive(q) and q.terms.any(|t| t.vars.is_empty())
}

search : List(Poly), Poly, U64 -> Try(Proof, [NotFound])
search = |hypotheses, goal, depth| {
    if Poly.all_positive(shifted(hypotheses, goal)) {
        return Ok(Proof.Evident)
    }
    if depth == 0 or hopeless(goal) {
        return Err(NotFound)
    }
    var $i = 0
    for h in hypotheses {
        for move in moves(goal, h) {
            if is_positive(hypotheses, move.scale) {
                rest = Poly.minus(Poly.times(move.scale, goal), Poly.times(move.factor, h))
                found = match search(hypotheses, move.factor, depth - 1) {
                    Ok(factor_proof) => match search(hypotheses, rest, depth - 1) {
                        Ok(rest_proof) => Ok(Proof.Step({ scale: move.scale, factor: move.factor, hypothesis: $i, factor_proof, rest_proof }))
                        Err(_) => Err(NotFound)
                    }
                    Err(_) => Err(NotFound)
                }
                match found {
                    Ok(proof) => return Ok(proof)
                    Err(_) => {}
                }
            }
        }
        $i = $i + 1
    }
    Err(NotFound)
}

# Goals not worth the time: larger than any contract needs, or with nothing on the positive side.
hopeless : Poly -> Bool
hopeless = |p| p.terms.len() > 60 or (p.terms.len() > 0 and p != Poly.of(-1) and Poly.all_positive(Poly.negate(p)))

# The ways to use a hypothesis that cancel one quantity from the goal.
moves : Poly, Poly -> List({ scale : Poly, factor : Poly })
moves = |goal, h| {
    if goal.terms.all(|t| t.vars.is_empty()) {
        return [{ scale: Poly.of(1), factor: Poly.of(1) }]
    }
    Poly.vars(h).keep_if(|v| Poly.degree(h, v) == 1 and Poly.degree(goal, v) == 1).join_map(|v| {
        in_goal = Poly.linear_in(goal, v).factor
        in_h = Poly.linear_in(h, v).factor
        (scale, factor) = if Poly.all_positive(in_h) { (in_h, in_goal) } else { (Poly.negate(in_h), Poly.negate(in_goal)) }
        # A common factor of both would only make the proof larger.
        match Poly.divide(factor, scale) {
            Ok(q) => [{ scale: Poly.of(1), factor: q }]
            Err(_) => if Poly.all_positive(scale) { [{ scale, factor }] } else { [] }
        }
    })
}

v : Str -> Poly
v = |name| Poly.named(name)

proved : List(Poly), Poly -> Bool
proved = |hypotheses, goal| match Proof.find(hypotheses, goal, 5) {
    Ok(proof) => Proof.check(hypotheses, goal, proof)
    Err(_) => Bool.False
}

# x <= y and y <= z give x <= z.
expect proved([Poly.minus(v("y"), v("x")), Poly.minus(v("z"), v("y"))], Poly.minus(v("z"), v("x")))
expect !proved([Poly.minus(v("y"), v("x"))], Poly.minus(v("x"), v("y")))
# A share price that rounds down: b * q <= a * s and s <= b give q <= a.
expect {
    rounded = Poly.minus(Poly.times(v("a"), v("s")), Poly.times(v("b"), v("q")))
    proved([rounded, Poly.minus(v("b"), v("s")), Poly.minus(v("b"), Poly.of(1))], Poly.minus(v("a"), v("q")))
}
# Without `b >= 1` the same claim is false.
expect {
    rounded = Poly.minus(Poly.times(v("a"), v("s")), Poly.times(v("b"), v("q")))
    !proved([rounded, Poly.minus(v("b"), v("s"))], Poly.minus(v("a"), v("q")))
}
# Integer reasoning: 1 <= c * a and c * a <= b * d leave no room for d = 0.
expect {
    one = |name| Poly.minus(v(name), Poly.of(1))
    proved([Poly.minus(Poly.times(v("b"), v("d")), Poly.times(v("c"), v("a"))), one("a"), one("c")], one("d"))
}
# A quantity that is zero disappears: x == 0 and y <= x * z give y <= 0.
expect proved([v("x"), Poly.negate(v("x")), Poly.minus(Poly.times(v("x"), v("z")), v("y"))], Poly.negate(v("y")))
# A forged proof is refused.
expect !Proof.check([v("x"), v("x")], Poly.negate(v("x")), Proof.Replace({ name: "x", hypothesis: 0, opposite: 1, proof: Proof.Evident }))
expect !Proof.check([v("x")], Poly.negate(v("x")), Proof.Evident)
# Any mix of trades in both directions, with fees and rounding, never lowers a * b.
expect {
    times = |ps| ps.fold(Poly.of(1), Poly.times)
    kept = Poly.minus(v("den"), v("fee"))
    a_in = Poly.plus(v("a"), v("n"))
    b_in = Poly.plus(v("b"), v("m"))
    facts = [
        Poly.minus(times([v("n"), kept, b_in]), times([v("x"), v("den"), a_in])),
        Poly.minus(times([v("m"), kept, a_in]), times([v("y"), v("den"), b_in])),
        kept,
        Poly.minus(v("den"), Poly.of(1)),
        Poly.minus(v("a"), Poly.of(1)),
        Poly.minus(v("b"), Poly.of(1)),
    ]
    goal = Poly.minus(Poly.times(Poly.minus(a_in, v("y")), Poly.minus(b_in, v("x"))), Poly.times(v("a"), v("b")))
    proved(facts, goal)
}
