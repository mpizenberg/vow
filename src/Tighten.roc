# Makes each script check exactly what is needed: what keeps its states well formed and cannot be
# proved is added, and what the other checks already imply is removed.

import Expr
import Model
import Poly
import Proof
import Rule
import Syntax

Tighten :: [].{
    ## Facts that hold in every state of a kind: those the source states, amounts that something is
    ## divided by, and what the types of its fields promise.
    invariants : Model.Protocol, Model.Kind -> List(Model.Fact)
    invariants = |protocol, kind| {
        stored = kind.holds.map(|h| Rule.quantity(kind, h.asset)).concat(kind.reads.map(|x| x.name))
        divisors = protocol.deals.keep_if(|d| d.state == Ok(kind.name)).join_map(|d| {
            amounts = d.moves.map(|m| m.amount.den).concat(d.payments.map(|p| p.amount.den)).join_map(Poly.vars)
            amounts.keep_if(|v| stored.contains(v) and !Tighten.follows(implied(kind, d), Model.Fact.AtLeastZero(at_least_one(v))))
        })
        unique(kind.invariants.concat(divisors.map(|v| Model.Fact.AtLeastZero(at_least_one(v)))).concat(typed(kind.fields, "${Model.variable(kind.name)}.")))
    }

    ## What is known about the numbers a rule meets. The state it spends is well formed. A new state
    ## is only what the rule checks.
    known : Model.Protocol, Model.Kind, Rule.Rule -> List(Poly)
    known = |protocol, kind, r| {
        inherited = match r.next {
            Appears(_) => []
            _ => Tighten.invariants(protocol, kind)
        }
        facts = r.facts.concat(inherited).concat(typed(protocol.params, ""))
        polys = Tighten.hypotheses(facts).map(|p| Rule.through_finals(kind, r, p))
        # A transaction is valid during some moment.
        polys.append(Poly.minus(Poly.minus(Poly.named("now.until"), Poly.named("now.from")), Poly.of(1)))
    }

    ## What facts say about numbers, as polynomials that are never negative.
    hypotheses : List(Model.Fact) -> List(Poly)
    hypotheses = |facts| facts.join_map(|f| numeric(f) ?? [])

    ## Whether a proof that a fact follows was found and checked. Only facts about numbers have one.
    follows : List(Poly), Model.Fact -> Bool
    follows = |hyps, f| numeric(f).is_ok() and Tighten.hypotheses([f]).all(|p| {
        proved = |goal| match Proof.find(hyps, goal, 4) {
            Ok(proof) => Proof.check(hyps, goal, proof)
            Err(_) => Bool.False
        }
        # Without its common factors a goal is easier to prove, but false where a factor is zero.
        simple = Poly.simplest(p, |_| Bool.True)
        proved(simple) or (simple != p and proved(p))
    })

    spending : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    spending = |protocol, kind| {
        rules = Rule.spending(protocol, kind)?
        Ok(merged(kind, rules.map(|r| {
            kept = after(protocol, kind, r)
            missing = kept.drop_if(|f| Tighten.follows(Tighten.known(protocol, kind, r), f))
            lean(protocol, kind, { ..r, facts: r.facts.concat(missing) })
        })))
    }

    creating : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    creating = |protocol, kind| {
        rules = Rule.creating(protocol, kind)?
        Ok(rules.map(|r| lean(protocol, kind, { ..r, facts: unique(r.facts.concat(Tighten.invariants(protocol, kind)).concat(natural(kind))) })))
    }
}

# Proofs take the numbers in a datum to be at least zero.
natural : Model.Kind -> List(Model.Fact)
natural = |kind| kind.reads.map(|x| x.name)
    .keep_if(|v| kind.fields.any(|f| v == "${Model.variable(kind.name)}.${f.name}" or v.starts_with("${Model.variable(kind.name)}.${f.name}.")))
    .map(|v| Model.Fact.AtLeastZero(Poly.named(v)))

# What must hold for the state that a rule leads to, unless its own policy checks it.
after : Model.Protocol, Model.Kind, Rule.Rule -> List(Model.Fact)
after = |protocol, kind, r| {
    stated = |facts, values| facts.map(|f| Model.Fact.map(f, |p| Poly.replace(p, values)))
    match r.next {
        Stays => stated(Tighten.invariants(protocol, kind), Rule.finals(kind, r))
        Turns(c) if c.kind == kind.name => stated(unique(Tighten.invariants(protocol, kind).concat(natural(kind))), Rule.finals(kind, r))
        Turns(c) if c.claim.is_err() => match protocol.kinds.find_first(|k| k.name == c.kind) {
            Ok(k) => stated(unique(Tighten.invariants(protocol, k).concat(natural(k))), Rule.becoming(kind, r, c))
            Err(_) => []
        }
        _ => []
    }
}

numeric : Model.Fact -> Try(List(Poly), [NotNumeric])
numeric = |f| match f {
    AtLeastZero(p) => Ok([p])
    IsZero(p) => Ok([p, Poly.negate(p)])
    SameData(_, _) | Approved(_) => Err(NotNumeric)
}

# What using an action says about the state it uses: amounts are positive, and nothing can leave
# that isn't there, nor claims return that don't exist.
implied : Model.Kind, Model.Deal -> List(Poly)
implied = |kind, d| {
    limits = d.moves.join_map(|m| {
        held = Poly.named(Rule.quantity(kind, m.asset))
        if m.into == (Ok(m.asset.key) == kind.claim) and m.amount.is_whole() { [Poly.minus(held, m.amount.num)] } else { [] }
    })
    d.params.map(at_least_one).concat(limits).concat(Tighten.hypotheses(d.facts))
}

at_least_one : Str -> Poly
at_least_one = |v| Poly.minus(Poly.named(v), Poly.of(1))

unique : List(Model.Fact) -> List(Model.Fact)
unique = |facts| facts.fold([], |all, f| if all.contains(f) { all } else { all.append(f) })

# What the type of a field says about its numbers.
typed : List(Syntax.Param), Str -> List(Model.Fact)
typed = |fields, prefix| fields.join_map(|f| {
    part = |name| "${prefix}${f.name}.${name}"
    match f.type {
        Named("Price") => [Model.Fact.AtLeastZero(at_least_one(part("den")))]
        Named("Fraction") => [
            Model.Fact.AtLeastZero(at_least_one(part("den"))),
            Model.Fact.AtLeastZero(Poly.minus(Poly.named(part("den")), Poly.named(part("num")))),
        ]
        _ => []
    }
})

# Someone who may take everything a state holds could also start over with any other state. So
# whatever else needs their approval needs no check of its own, unless there are claims to honor.
merged : Model.Kind, List(Rule.Rule) -> List(Rule.Rule)
merged = |kind, rules| {
    takes_all = |r| match r.next {
        Ends(Err(_)) => kind.claim.is_err() and r.payments.is_empty()
        _ => Bool.False
    }
    match rules.find_first(takes_all) {
        Err(_) => rules
        Ok(free) => {
            covered = |r| r.name != free.name and free.facts.all(|f| r.facts.contains(f))
            same = rules.keep_if(covered)
            all = { ..free, name: [free.name].concat(same.map(|r| r.name))->Str.join_with(" / "), actions: free.actions.concat(same.join_map(|r| r.actions)) }
            rules.drop_if(covered).map(|r| if r.name == free.name { all } else { r })
        }
    }
}

# Removes each fact that the others imply. Proofs take every quantity to be at least zero, which
# for a number from the redeemer is only true because the script checks it.
lean : Model.Protocol, Model.Kind, Rule.Rule -> Rule.Rule
lean = |protocol, kind, r| {
    var $r = r
    bound = |f| match f {
        AtLeastZero(p) => Rule.unsure(r).any(|h| p == Poly.named(h) or p == at_least_one(h))
        _ => Bool.False
    }
    for f in r.facts.drop_if(bound) {
        others = { ..$r, facts: $r.facts.drop_if(|x| x == f) }
        stated = Model.Fact.map(f, |p| Rule.through_finals(kind, r, p))
        if Tighten.follows(Tighten.known(protocol, kind, others), stated) {
            $r = others
        }
    }
    positive = |p| Rule.unsure(r).any(|h| p == Poly.named(h) and $r.facts.contains(Model.Fact.AtLeastZero(at_least_one(h))))
    { ..$r, facts: $r.facts.drop_if(|f| match f {
        AtLeastZero(p) => positive(p)
        _ => Bool.False
    }) }
}

# An approval is never implied by numbers.
expect !Tighten.follows([Poly.of(-1)], Model.Fact.Approved(Model.Approval.Signature(Expr.bytes([]))))
