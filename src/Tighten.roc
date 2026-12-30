# Makes each script check exactly what is needed: what keeps its states well-formed and cannot be
# proved is added, and what the other checks already imply is removed.

import Example
import Expr
import Model
import Poly
import Prim
import Proof
import Rule
import Syntax
import Unique

Tighten :: [].{
    # A protocol whose kinds list everything that holds in their states, with every way to spend
    # and to create one.
    Checked : { protocol : Model.Protocol, spends : List(Rule.Rule), creates : List(Rule.Rule) }

    checked : Model.Protocol -> Try(Tighten.Checked, Syntax.Error)
    checked = |declared| {
        _ = declared.deals.map_try(Rule.alone_where_needed)?
        _ = declared.deals.map_try(|d| Rule.totals_met(declared, d))?
        full = { ..declared, kinds: declared.kinds.map(|k| { ..k, invariants: invariants(declared, k) }) }
        spends = full.kinds.map_try(|k| spending(full, k))?.join()
        creates = full.kinds.map_try(|k| creating(full, k))?.join()
        Ok({ protocol: full, spends, creates })
    }

    ## Every way to spend a state when some actions don't take part.
    without : Tighten.Checked, List(Str), Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    without = |{ protocol, spends, .. }, actions, kind| {
        involved = |r| r.actions.any(|a| actions.contains(a))
        all = spends.keep_if(|r| r.kind == kind.name)
        others = all.keep_if(involved).join_map(|r| r.actions).drop_if(|a| actions.contains(a))
        again = if others.is_empty() { [] } else { spending({ ..protocol, deals: protocol.deals.keep_if(|d| others.contains(d.action)) }, kind)? }
        Ok(all.drop_if(involved).concat(again))
    }

    ## What is known about the numbers a rule meets. The state it spends is well-formed. A new state
    ## is only what the rule checks.
    known : Model.Protocol, Model.Kind, Rule.Rule -> List(Poly)
    known = |protocol, kind, r| {
        inherited = match r.next {
            Appears(_) => []
            _ => kind.invariants.concat(beside(protocol, r)).concat(members(protocol, kind)).map(|f| during(f, Poly.minus(Poly.named("now.until"), Poly.of(1))))
        }
        # A state only ends with all its seals, so nothing belongs to it any more.
        left = match r.next {
            Ends(_) | Closes if kind.seal.is_ok() => {
                totals = Unique.of(Tighten.hypotheses(kind.invariants).join_map(Poly.vars).keep_if(is_total))
                totals.map(|v| Model.Fact.IsZero(Poly.replace(Poly.named(v), Rule.finals(kind, r))))
            }
            _ => []
        }
        facts = r.facts.concat(inherited).concat(left).concat(protocol.param_facts)
        polys = Tighten.hypotheses(facts).map(|p| Rule.through_finals(kind, r, p))
        # A transaction is valid during some moment.
        polys.append(Poly.minus(Poly.minus(Poly.named("now.until"), Poly.named("now.from")), Poly.of(1)))
    }

    ## Whether every state of a kind is known to be well-formed. Anyone can make one without claims.
    is_checked : Model.Kind -> Bool
    is_checked = |kind| kind.claim.is_ok() or kind.of.is_ok()

    ## All that proofs take for granted about a state that no script makes, if the state alone can
    ## tell it.
    well_formed : Model.Protocol, Model.Kind -> Try(List(Model.Fact), [CannotTell])
    well_formed = |protocol, kind| {
        values = kind.well_formed?
        groups = protocol.deals.keep_if(|d| d.state == Ok(kind.name)).join_map(|d| d.facts).join_map(|f| match f {
            # Who else is in a group may only be known when the state is used.
            Approved(OutOf(n, list, _)) if Expr.free(list).all(|v| v.starts_with("param:") or v.starts_with("${Model.variable(kind.name)}.")) => [Model.Fact.Real(Expr.Call(Prim.list_data, [list]), AtLeast(n))]
            _ => []
        })
        facts = Unique.of(values.concat(kind.shape).concat(natural(kind)).concat(kind.invariants).concat(groups))
        if Tighten.hypotheses(facts).join_map(Poly.vars).any(|v| v == "now" or is_total(v)) { Err(CannotTell) } else { Ok(facts) }
    }

    ## What is known without trusting the maker of a state that nothing checks. Its numbers may be
    ## negative, so each becomes the difference of two quantities, which `seen` does to a goal.
    certain : Model.Protocol, Model.Kind, Rule.Rule -> { known : List(Poly), seen : Poly -> Poly }
    certain = |protocol, kind, r| if Tighten.is_checked(kind) {
        { known: Tighten.known(protocol, kind, r), seen: |p| p }
    } else {
        Tighten.doubtful(protocol, kind, r)
    }

    ## What is known of a state that may be a fake.
    doubtful : Model.Protocol, Model.Kind, Rule.Rule -> { known : List(Poly), seen : Poly -> Poly }
    doubtful = |protocol, kind, r| {
        chosen = r.reads.keep_if(|x| Expr.free(x.expr).any(|n| n.starts_with("hint:"))).map(|x| x.name)
        free = fields(kind).concat(chosen).join_map(|v| [v, "final ${v}"])
        seen = |p| Poly.replace(p, free.map(|v| { name: v, value: Poly.minus(Poly.named(v), Poly.named("${v} below zero")) }))
        { known: Tighten.known(protocol, { ..kind, invariants: [], seal: Err(NoSeal) }, r).map(seen), seen }
    }

    ## Nothing belongs to a new state.
    none_yet : Poly -> Poly
    none_yet = |p| Poly.replace(p, Poly.vars(p).keep_if(is_total).map(|v| { name: v, value: Poly.zero }))

    ## What facts say about numbers, as polynomials that are never negative.
    hypotheses : List(Model.Fact) -> List(Poly)
    hypotheses = |facts| facts.join_map(Model.Fact.bounds)

    ## Whether a proof that a fact follows was found and checked. Only facts about numbers have one.
    follows : List(Poly), Model.Fact -> Bool
    follows = |hyps, f| !Model.Fact.bounds(f).is_empty() and Model.Fact.bounds(f).all(|p| {
        # Without its common factors a goal is easier to prove, but false where a factor is zero.
        simple = Poly.simplest(p, Poly.vars(p).map(Poly.named))
        proved = |depth| (if simple == p { [p] } else { [simple, p] }).any(|goal| match Proof.find(hyps, goal, depth) {
            Ok(proof) => Proof.check(hyps, goal, proof)
            Err(_) => Bool.False
        })
        # Most true goals have a short proof, and most false ones a counterexample that is quicker to
        # find than long proofs are to rule out.
        proved(2) or (!Example.exists(hyps, p, 200) and proved(4))
    })
}

# Facts that hold in every state of a kind: those the source and its types state, and that nothing
# is divided by zero.
invariants : Model.Protocol, Model.Kind -> List(Model.Fact)
invariants = |protocol, kind| {
    stored = kind.holds.map(|h| Rule.quantity(kind, h.asset)).concat(kind.reads.map(|x| x.name))
    # An action that is absent has amounts of zero.
    none = protocol.deals.join_map(|x| x.params).join_map(|n| [n, "total ${n}"]).map(|name| { name, value: Poly.zero })
    divisors = protocol.deals.keep_if(|d| d.state == Ok(kind.name) or d.side == Ok(kind.name)).join_map(|d| {
        mixed = protocol.deals.any(|x| x.action != d.action and Rule.together(x, d))
        parts = Rule.divisors(d).map(|p| Poly.replace(p, none)).join_map(Poly.factors)
        parts.map(|p| Model.Fact.AtLeastZero(Poly.minus(p, Poly.of(1)))).keep_if(|f| {
            Tighten.hypotheses([f]).join_map(Poly.vars).all(|v| stored.contains(v)) and !Tighten.follows(implied(kind, d, mixed), f)
        })
    })
    Unique.of(kind.invariants.concat(divisors))
}

spending : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
spending = |protocol, kind| {
    # Claims can often return without ever being the last ones.
    rules = Rule.spending(protocol, kind)?.drop_if(|r| Rule.is_closing(r) and !is_possible(protocol, kind, r)).map_try(|r| {
        if !is_possible(protocol, kind, r) {
            return refused(protocol, r, "`${r.name}` is never possible: its conditions can't all hold during a whole interval.")
        }
        kept = after(protocol, kind, r)
        # A condition on data only follows from the same one.
        given = r.facts.concat(kind.invariants)
        missing = kept.drop_if(|f| given.contains(f) or Tighten.follows(Tighten.known(protocol, kind, r), f))
        match missing.find_first(|f| Tighten.hypotheses([f]).any(|p| Poly.vars(p).any(is_total))) {
            # No transaction shows all states, so no script can check their sum.
            Ok(f) => refused(protocol, r, "`${r.name}` can break what `${kind.name}` says about a total: it would need ${Model.Fact.to_str(f, protocol.names)}.")
            Err(_) => Ok(lean(protocol, kind, { ..r, facts: r.facts.concat(missing) }))
        }
    })?
    Ok(merged(kind, rules))
}

refused : Model.Protocol, Rule.Rule, Str -> Try(_, Syntax.Error)
refused = |protocol, r, message| Err({ at: protocol.deals.find_first(|d| r.actions.contains(d.action)).map_ok(|d| d.at) ?? { line: 1, col: 1 }, message })

is_possible : Model.Protocol, Model.Kind, Rule.Rule -> Bool
is_possible = |protocol, kind, r| !Tighten.follows(Tighten.known(protocol, kind, r), Model.Fact.AtLeastZero(Poly.of(-1)))

creating : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
creating = |protocol, kind| {
    Rule.creating(protocol, kind)?.map_try(|r| {
        needed = { ..r, facts: Unique.of(r.facts.concat(kind.invariants).concat(kind.genuine).concat(natural(kind))).map(|f| during(Model.Fact.map(f, Tighten.none_yet), Poly.named("now.from"))) }
        if is_possible(protocol, kind, needed) {
            Ok(lean(protocol, kind, needed))
        } else {
            refused(protocol, r, "`${r.name}` can never create a `${kind.name}`: it would break what is always true of one, or divide by zero later.")
        }
    })
}

# Proofs take the numbers in a datum to be at least zero.
natural : Model.Kind -> List(Model.Fact)
natural = |kind| fields(kind).map(|v| Model.Fact.AtLeastZero(Poly.named(v)))

# The names of the numbers in the datum of a state.
fields : Model.Kind -> List(Str)
fields = |kind| {
    named = kind.fields.map(|f| "${Model.variable(kind.name)}.${f.name}")
    kind.reads.map(|x| x.name).keep_if(|v| named.any(|f| v == f or v.starts_with("${f}.")))
}

# What a state says about time stays true once it is. So it must hold from the start of the
# transaction that makes the state, and is known at the end of any later one.
during : Model.Fact, Poly -> Model.Fact
during = |f, moment| Model.Fact.map(f, |p| Poly.replace(p, [{ name: "now", value: moment }]))

is_total : Str -> Bool
is_total = |v| v.starts_with("total ")

# What is known about a state that ends beside its whole. Its numbers are part of the totals.
beside : Model.Protocol, Rule.Rule -> List(Model.Fact)
beside = |protocol, r| {
    member = r.side.map_err(|_| NotFound)
    match protocol.kinds.find_first(|k| Ok(k.name) == member) {
        Ok(k) => {
            parts = natural(k).join_map(|f| Tighten.hypotheses([f])).map(|p| Model.Fact.AtLeastZero(Poly.minus(Poly.replace(p, Poly.vars(p).map(|v| { name: v, value: Poly.named("total ${v}") })), p)))
            k.invariants.concat(parts)
        }
        Err(_) => []
    }
}

# What is known about all states that belong to one, which has given each a seal. What is true of each
# adds up: if every debt is at least one, there are no more loans than the total debt.
members : Model.Protocol, Model.Kind -> List(Model.Fact)
members = |protocol, kind| match (kind.seal, protocol.kinds.keep_if(|k| k.of == Ok(kind.name))) {
    (Ok(seal), kinds) => {
        count = Poly.minus(Poly.of(Model.whole_supply), Poly.named(Rule.quantity(kind, seal)))
        sums = match kinds {
            [one] => {
                adds_up = |p| p.terms.all(|t| t.vars.len() < 2 and t.vars.all(|v| fields(one).contains(v)))
                over_all = |p| p.terms.fold(Poly.zero, |sum, t| Poly.plus(sum, match t.vars {
                    [v] => Poly.times({ terms: [{ ..t, vars: [] }] }, Poly.named("total ${v}"))
                    _ => Poly.times({ terms: [t] }, count)
                }))
                Tighten.hypotheses(one.invariants).keep_if(adds_up).map(over_all)
            }
            _ => []
        }
        [count].concat(sums).map(|p| Model.Fact.AtLeastZero(p))
    }
    _ => []
}

# A condition on the data of a new state, in terms of what the action puts there.
of_new : Model.Fact, Model.Creation -> Model.Fact
of_new = |f, c| {
    staking = { old: Model.staking_of(Model.variable(c.kind)), new: c.stake }
    Model.Fact.renamed(f, Rule.shown_data(c).map(|x| { old: x.shown, new: x.value }).append(staking))
}

# What must hold for a state that a rule creates beside the one it changes.
new_beside : Model.Protocol, Model.Kind, Rule.Rule -> List(Model.Fact)
new_beside = |protocol, kind, r| r.payments.map_with_index(|p, i| (p, i)).join_map(|(p, i)| match p.made {
    Ok(c) => match protocol.kinds.find_first(|k| k.name == c.kind) {
        Ok(k) => {
            amounts = c.assets.map(|a| { name: a.name, value: Poly.named(Rule.paid(i, a.asset)) })
            numbers = c.slots.join_map(|s| match s {
                Computed(name, value) => [{ name, value: Rule.through_finals(kind, r, value) }]
                Stored(_) => []
            })
            Unique.of(k.invariants.concat(natural(k))).map(|f| of_new(Model.Fact.map(f, |q| Poly.replace(q, amounts.concat(numbers))), c))
        }
        Err(_) => []
    }
    Err(_) => []
})

# Totals only change when their whole does.
same_parts : Model.Protocol, Model.Kind, Rule.Rule -> List(Model.Fact)
same_parts = |protocol, kind, r| match protocol.kinds.find_first(|k| Ok(k.name) == kind.of.map_err(|_| NotFound)) {
    Ok(whole) => {
        stated = Tighten.hypotheses(whole.invariants).join_map(Poly.vars)
        Rule.finals(kind, r).keep_if(|x| stated.contains("total ${x.name}")).map(|x| Model.Fact.IsZero(Poly.minus(x.value, Poly.named(x.name))))
    }
    Err(_) => []
}

# What must hold for the states that a rule leads to, unless their own policy checks it.
after : Model.Protocol, Model.Kind, Rule.Rule -> List(Model.Fact)
after = |protocol, kind, r| {
    stated = |facts, values| facts.map(|f| Model.Fact.map(f, |p| Poly.replace(p, values)))
    next = match r.next {
        Stays => stated(kind.invariants.concat(kind.genuine), Rule.finals(kind, r))
        Turns(c) if c.kind == kind.name => stated(Unique.of(kind.invariants.concat(kind.genuine).concat(natural(kind))), Rule.finals(kind, r)).map(|f| of_new(f, c))
        Turns(c) if c.claim.is_err() => match protocol.kinds.find_first(|k| k.name == c.kind) {
            Ok(k) => stated(Unique.of(k.invariants.concat(natural(k))), Rule.becoming(kind, r, c)).map(|f| of_new(Model.Fact.map(f, Tighten.none_yet), c))
            Err(_) => []
        }
        _ => []
    }
    next.concat(new_beside(protocol, kind, r)).concat(same_parts(protocol, kind, r)).map(|f| during(f, Poly.named("now.from")))
}

# What using an action says about the state it uses: amounts are positive, unless the action may be
# absent from a mix, and nothing can leave that isn't there, nor claims return that don't exist.
implied : Model.Kind, Model.Deal, Bool -> List(Poly)
implied = |kind, d, mixed| {
    # Claims that return leave circulation.
    leaves = |m| m.into == (Ok(m.asset.key) == kind.claim)
    limits = Unique.of(d.moves.keep_if(leaves).map(|m| m.asset.key)).join_map(|key| {
        moves = d.moves.keep_if(|m| m.asset.key == key)
        # What leaves after rounding is at least zero, but what comes in may be more than its whole part.
        exact = moves.keep_if(|m| m.round == Exact)
        if moves.any(|m| !leaves(m) and m.round != Exact) {
            return []
        }
        moves.first().map_ok(|m| [exact.fold(Poly.named(Rule.quantity(kind, m.asset)), |left, x| if leaves(x) { Poly.minus(left, x.amount.num) } else { Poly.plus(left, x.amount.num) })]) ?? []
    })
    (if mixed { [] } else { d.params.map(at_least_one) }).concat(limits).concat(Tighten.hypotheses(d.facts))
}

at_least_one : Str -> Poly
at_least_one = |v| Poly.minus(Poly.named(v), Poly.of(1))

# Someone who may take everything a state holds could also start over with any other state. So
# whatever else needs their approval needs no check of its own, unless there are claims to honor.
merged : Model.Kind, List(Rule.Rule) -> List(Rule.Rule)
merged = |kind, rules| {
    takes_all = |r| match r.next {
        Ends(Err(_)) => kind.claim.is_err() and r.payments.is_empty() and !r.facts.any(Model.is_paid)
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
    is_genuine = |f| kind.genuine.contains(f)
    # What proves that a state is genuine comes last. It can't follow from what only holds for such.
    for f in r.facts.drop_if(|f| bound(f) or is_genuine(f)).concat(r.facts.keep_if(is_genuine)) {
        others = { ..$r, facts: $r.facts.drop_if(|x| x == f) }
        stated = Model.Fact.map(f, |p| Rule.through_finals(kind, r, p))
        implied_by = if is_genuine(f) {
            Tighten.doubtful(protocol, kind, others)
        } else {
            { known: Tighten.known(protocol, kind, others), seen: |p| p }
        }
        if Tighten.follows(implied_by.known, Model.Fact.map(stated, implied_by.seen)) {
            $r = others
        }
    }
    unsure = Rule.unsure(r)
    sure = |p| Poly.all_positive(p) and Poly.vars(p).all(|v| !unsure.contains(v) and !v.starts_with(Rule.net("")))
    positive = |p| unsure.any(|h| p == Poly.named(h)) and $r.facts.any(|f| match f {
        AtLeastZero(q) => q != p and sure(Poly.minus(p, q))
        IsZero(q) => q == p or q == Poly.negate(p)
        _ => Bool.False
    })
    { ..$r, facts: $r.facts.drop_if(|f| match f {
        AtLeastZero(p) => positive(p)
        _ => Bool.False
    }) }
}

# An approval is never implied by numbers.
expect !Tighten.follows([Poly.of(-1)], Model.Fact.Approved(Model.Approval.Signature(Expr.bytes([]))))
# Nothing is both zero and at least one.
expect Tighten.follows([Poly.minus(Poly.named("a"), Poly.of(1)), Poly.named("a"), Poly.negate(Poly.named("a"))], Model.Fact.AtLeastZero(Poly.of(-1)))
