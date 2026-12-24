# From actions to what a script must check.
#
# Several actions can change one state in the same transaction, each used any number of times.
# Their contributions add up, so a script only needs to see the net change. This module sums the
# actions that can combine, then eliminates the individual amounts it can do without.

import Expr
import Int
import Model
import Poly
import Ratio
import Syntax

Rule :: [].{
    Line : { asset : Model.Asset, amount : Poly }

    ## One way to spend or create a state.
    Rule : {
        name : Str,
        kind : Str,
        actions : List(Str),
        # Numbers the transaction's builder writes in the redeemer.
        hints : List(Str),
        facts : List(Model.Fact),
        # Net change of what the state holds.
        changes : List(Rule.Line),
        payments : List({ to : Expr, lines : List(Rule.Line) }),
        next : [Stays, Turns(Model.Creation), Ends(Try(Expr, [ToCaller])), Closes(Try(Expr, [ToCaller])), Appears],
        reads : List(Model.Read),
    }

    ## Every way to spend a state of this kind.
    spending : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    spending = |protocol, kind| {
        deals = protocol.deals.keep_if(|d| d.state == Ok(kind.name))
        groups = deals.fold([], |found, d| {
            joins = |group| match group {
                [first, ..] => combine(first) and combine(d) and first.facts == d.facts
                [] => Bool.False
            }
            match found.find_first_index(joins) {
                Ok(i) => found.update(i, |g| g.append(d)) ?? found
                Err(_) => found.append([d])
            }
        })
        rules = groups.map_try(|g| rule(kind, g))?
        # When the last claim returns, the state ends and its remainder leaves with it.
        Ok(rules.join_map(|r| match closing(kind, r) {
            Ok(last) => [r, last]
            Err(_) => [r]
        }))
    }

    ## Every way to create a state whose claims are minted with it.
    creating : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    creating = |protocol, kind| {
        opened = protocol.deals.keep_if(|d| d.state.is_err() and d.creates.any(|c| c.kind == kind.name)).map_try(|d| opening(kind, d))?
        derived = protocol.deals.any(|d| match d.next {
            Become(c) => c.kind == kind.name
            _ => Bool.False
        })
        from_others = if derived {
            [{
                name: "create ${kind.name}",
                kind: kind.name,
                actions: [],
                hints: [],
                facts: kind.invariants,
                changes: [],
                payments: [],
                next: Appears,
                reads: kind.reads,
            }]
        } else {
            []
        }
        Ok(opened.concat(from_others))
    }

    ## Names the amount of an asset that the output of a payment holds.
    paid : U64, Model.Asset -> Str
    paid = |k, asset| "paid:${k.to_str()}:${asset.key}"

    ## What the source calls an asset that a state holds.
    label_of : Model.Kind, Model.Asset -> Str
    label_of = |kind, asset| kind.holds.find_first(|h| h.asset.key == asset.key).map_ok(|h| h.label) ?? asset.key

    ## Names the net change of an asset in a state.
    net : Str -> Str
    net = |key| "net:${key}"

    ## The quantity that an asset held by a state stands for: an amount, or the claims in
    ## circulation, which are those that the state does not hold.
    quantity : Model.Kind, Model.Asset -> Str
    quantity = |kind, asset| if Ok(asset.key) == kind.claim { "${asset.key}.supply" } else { "${Model.variable(kind.name)}.${Rule.label_of(kind, asset)}" }

    ## Every quantity that a rule changes, with its value afterwards.
    finals : Model.Kind, Rule.Rule -> List({ name : Str, value : Poly })
    finals = |kind, r| r.changes.map(|c| {
        name = Rule.quantity(kind, c.asset)
        value = if c.amount == Poly.named(Rule.net(c.asset.key)) {
            Poly.named("final ${name}")
        } else {
            change = Rule.through_finals(kind, r, c.amount)
            Poly.plus(Poly.named(name), if Ok(c.asset.key) == kind.claim { Poly.negate(change) } else { change })
        }
        { name, value }
    })

    ## States a polynomial with final amounts instead of net changes.
    through_finals : Model.Kind, Rule.Rule, Poly -> Poly
    through_finals = |kind, r, p| r.changes.fold(p, |acc, c| {
        name = Rule.quantity(kind, c.asset)
        change = Poly.minus(Poly.named("final ${name}"), Poly.named(name))
        Poly.substitute(acc, Rule.net(c.asset.key), if Ok(c.asset.key) == kind.claim { Poly.negate(change) } else { change })
    })
}

combine : Model.Deal -> Bool
combine = |d| {
    stays = match d.next {
        Stay => Bool.True
        _ => Bool.False
    }
    stays and !d.alone and d.payments.is_empty() and d.choices.is_empty() and d.creates.is_empty()
}

# ---- summing ----

Sum : {
    # Amounts chosen by the people acting, then amounts that are the result of rounding.
    unknown : List(Str),
    facts : List(Model.Fact),
    nets : List({ asset : Model.Asset, amount : Poly }),
}

add_net : List({ asset : Model.Asset, amount : Poly }), Model.Asset, Poly -> List({ asset : Model.Asset, amount : Poly })
add_net = |nets, asset, amount| match nets.find_first_index(|n| n.asset.key == asset.key) {
    Ok(i) => nets.update(i, |n| { ..n, amount: Poly.plus(n.amount, amount) }) ?? nets
    Err(_) => nets.append({ asset, amount })
}

# The amount of a move, as a new unknown when it involves a division. Whoever submits the
# transaction can always refuse it, so only the other side needs protection: a state or a party
# must receive at least its due, and a state must give at most what it owes.
settle : Sum, Str, Ratio, Model.Rounding, Bool -> (Sum, Poly)
settle = |sum, name, amount, round, at_least| {
    if round == Exact {
        return (sum, amount.num)
    }
    got = Poly.named(name)
    surplus = Poly.minus(Poly.times(got, amount.den), amount.num)
    almost = Poly.minus(amount.den, Poly.of(1))
    fair = if at_least {
        if round == Up { surplus } else { Poly.plus(surplus, almost) }
    } else {
        if round == Down { Poly.negate(surplus) } else { Poly.minus(almost, surplus) }
    }
    ({ ..sum, unknown: sum.unknown.append(name), facts: sum.facts.append(Model.Fact.AtLeastZero(fair)) }, got)
}

add_moves : Sum, Str, List(Model.Move) -> Sum
add_moves = |sum, action, moves| {
    var $sum = sum
    var $i = 0.U64
    for m in moves {
        (next, amount) = settle($sum, "${action}#${$i.to_str()}", m.amount, m.round, m.into)
        signed = if m.into { amount } else { Poly.negate(amount) }
        $sum = { ..next, nets: add_net(next.nets, m.asset, signed) }
        $i = $i + 1
    }
    $sum
}

rule : Model.Kind, List(Model.Deal) -> Try(Rule.Rule, Syntax.Error)
rule = |kind, deals| {
    first = match deals {
        [d, ..] => d
        [] => return Err({ at: { line: 0, col: 0 }, message: "no action" })
    }
    single = deals.len() == 1
    # An amount of zero is not an action. In a mix, each action may be absent.
    least = if single { 1 } else { 0 }
    var $sum = { unknown: [], facts: first.facts, nets: [] }
    for d in deals {
        additive(d)?
        positive = d.params.map(|p| Model.Fact.AtLeastZero(Poly.minus(Poly.named(p), Poly.of(least))))
        $sum = add_moves({ ..$sum, unknown: d.params.concat($sum.unknown), facts: $sum.facts.concat(positive) }, d.action, d.moves)
    }
    # What each party must receive. The script reads what it does receive from the outputs.
    var $payments = []
    var $k = 0.U64
    for p in first.payments {
        (next, amount) = settle($sum, "pay#${$k.to_str()}", p.amount, p.round, Bool.True)
        $sum = next
        $payments = match $payments.find_first_index(|q| q.to == p.to) {
            Ok(i) => $payments.update(i, |q| { ..q, lines: add_net(q.lines, p.asset, amount) }) ?? $payments
            Err(_) => $payments.append({ to: p.to, lines: [{ asset: p.asset, amount }] })
        }
        $k = $k + 1
    }
    paid = $payments.map_with_index(|q, i| { ..q, lines: q.lines.map(|l| { ..l, amount: Poly.named(Rule.paid(i, l.asset)) }) })
    due = List.map2($payments, paid, |q, r| List.map2(q.lines, r.lines, |owed, got| Model.Fact.AtLeastZero(Poly.minus(got.amount, owed.amount)))).join()
    $sum = { ..$sum, facts: $sum.facts.concat(due) }
    # In a transaction, the sum of a parameter over all uses of an action is the net check's own
    # parameter.
    totals = deals.join_map(|d| d.params)
    in_total = |p| totals.fold(p, |acc, x| Poly.substitute(acc, "total ${x}", Poly.named(x)))
    finals = |p| $sum.nets.fold(p, |acc, n| {
        name = Rule.quantity(kind, n.asset)
        change = if Ok(n.asset.key) == kind.claim { Poly.negate(n.amount) } else { n.amount }
        Poly.substitute(acc, "final ${name}", Poly.plus(Poly.named(name), change))
    })
    ready = |p| moment(in_total(finals(p)))
    facts = $sum.facts.map(|f| Model.Fact.map(f, ready))
    nets = $sum.nets.map(|n| { ..n, amount: in_total(n.amount) })
    solved = solve({ unknown: $sum.unknown, facts, nets })
    Ok({
        name: deals.map(|d| d.action)->Str.join_with(" + "),
        kind: kind.name,
        actions: deals.map(|d| d.action),
        hints: first.choices.concat(solved.unknown),
        facts: tidy(solved.facts, solved.unknown),
        changes: solved.nets,
        payments: paid,
        next: match first.next {
            Stay => Stays
            Become(c) => Turns(c)
            End(_, whom) => Ends(whom)
        },
        reads: first.reads,
    })
}

# Contributions add up only if each is proportional to the amounts its own action chooses.
additive : Model.Deal -> Try({}, Syntax.Error)
additive = |d| {
    amounts = d.moves.map(|m| m.amount)
    curved = |r| {
        power = |p| p.terms.fold(0.U64, |n, t| n.max(t.vars.count_if(|v| d.params.contains(v))))
        power(r.num) > 1 or power(r.den) > 0
    }
    if combine(d) and amounts.any(curved) {
        Err({ at: d.at, message: "The effect of `${d.action}` is not proportional to its amounts, so several uses would not add up. Mark it `alone`." })
    } else {
        Ok({})
    }
}

# A condition on `now` must hold throughout the interval in which the transaction is valid, so
# the uncertainty always counts against whoever submits it.
moment : Poly -> Poly
moment = |p| {
    if !Poly.mentions(p, "now") {
        return p
    }
    factor = Poly.linear_in(p, "now").factor
    Poly.substitute(p, "now", Poly.named(if Poly.all_positive(factor) { "now.from" } else { "now.until" }))
}

# ---- eliminating ----

# Expresses all facts through the net changes, which outputs show, and as few other unknown
# amounts as possible. Those that remain have to be in the redeemer.
solve : Sum -> Sum
solve = |sum| {
    polys = sum.facts.join_map(|f| match f {
        AtLeastZero(p) | IsZero(p) => [p]
        _ => []
    }).concat(sum.nets.map(|n| n.amount))
    # Elimination needs unknown amounts that do not multiply each other.
    tangled = polys.any(|p| p.terms.any(|t| t.vars.count_if(|v| sum.unknown.contains(v)) > 1))
    # Name the net changes, and express the unknown amounts through them.
    var $facts = sum.facts
    var $unknown = sum.unknown
    var $replace = []
    var $nets = []
    for n in sum.nets {
        amount = $replace.fold(n.amount, |acc, r| Poly.substitute(acc, r.name, r.value))
        # Rounded amounts go first: what remains is then never negative.
        solvable = $unknown.find_last(|u| is_unit(Poly.linear_in(amount, u).factor))
        match solvable {
            Ok(u) => {
                name = Rule.net(n.asset.key)
                part = Poly.linear_in(amount, u)
                gap = Poly.minus(Poly.named(name), part.rest)
                value = if Poly.all_positive(part.factor) { gap } else { Poly.negate(gap) }
                $facts = $facts.map(|f| Model.Fact.map(f, |p| Poly.substitute(p, u, value)))
                $nets = $nets.append({ ..n, amount: Poly.named(name) })
                $replace = $replace.map(|r| { ..r, value: Poly.substitute(r.value, u, value) }).append({ name: u, value })
                $unknown = $unknown.drop_if(|x| x == u)
            }
            Err(_) => {
                $nets = $nets.append({ ..n, amount })
            }
        }
    }
    var $hints = []
    for u in $unknown {
        match if tangled { Err(Stuck) } else { eliminate($facts, u) } {
            Ok(facts) => {
                $facts = facts
            }
            Err(_) => {
                # Whoever writes the redeemer could write a negative number.
                at_least = |n| Model.Fact.AtLeastZero(Poly.minus(Poly.named(u), Poly.of(n)))
                if !$facts.contains(at_least(0)) and !$facts.contains(at_least(1)) {
                    $facts = $facts.append(at_least(0))
                }
                $hints = $hints.append(u)
            }
        }
    }
    { unknown: $hints, facts: $facts, nets: $nets }
}

is_unit : Poly -> Bool
is_unit = |p| p == Poly.of(1) or p == Poly.of(-1)

# Fourier-Motzkin: some value of `name` satisfies all facts exactly when every lower bound is at
# most every upper bound.
eliminate : List(Model.Fact), Str -> Try(List(Model.Fact), [Stuck])
eliminate = |facts, name| {
    var $free = []
    var $lower = []
    var $upper = []
    for f in facts {
        match f {
            AtLeastZero(p) if Poly.mentions(p, name) => {
                part = Poly.linear_in(p, name)
                if Poly.all_positive(part.factor) {
                    $lower = $lower.append(part)
                } else if Poly.all_positive(Poly.negate(part.factor)) {
                    $upper = $upper.append({ factor: Poly.negate(part.factor), rest: part.rest })
                } else {
                    return Err(Stuck)
                }
            }
            IsZero(p) if Poly.mentions(p, name) => return Err(Stuck)
            _ => {
                $free = $free.append(f)
            }
        }
    }
    pairs = $lower.join_map(|l| $upper.map(|u| {
        Model.Fact.AtLeastZero(Poly.plus(Poly.times(l.rest, u.factor), Poly.times(u.rest, l.factor)))
    }))
    Ok($free.concat(pairs))
}

# Removes facts that hold by themselves, repeated facts and common factors. `loose` amounts come
# from the redeemer, so nothing is known about them.
tidy : List(Model.Fact), List(Str) -> List(Model.Fact)
tidy = |facts, loose| {
    natural = |v| !loose.contains(v) and !v.starts_with(Rule.net(""))
    var $kept = []
    for f in facts.map(|x| Model.Fact.map(x, |p| Poly.simplest(p, natural))) {
        obvious = match f {
            AtLeastZero(p) => Poly.all_positive(p) and Poly.vars(p).all(natural)
            IsZero(p) => Poly.is_zero(p)
            _ => Bool.False
        }
        if !obvious and !$kept.contains(f) {
            $kept = $kept.append(f)
        }
    }
    $kept
}

# No transaction satisfies the facts.
impossible : List(Model.Fact) -> Bool
impossible = |facts| facts.any(|f| match f {
    AtLeastZero(p) => Poly.all_positive(Poly.negate(p)) and p.terms.any(|t| t.vars.is_empty())
    _ => Bool.False
})

# ---- ending and creating ----

closing : Model.Kind, Rule.Rule -> Try(Rule.Rule, [CannotClose])
closing = |kind, r| {
    claim = kind.claim ? |_| CannotClose
    returned = r.changes.find_first(|c| c.asset.key == claim) ? |_| CannotClose
    stays = match r.next {
        Stays => Bool.True
        _ => Bool.False
    }
    # Only a rule whose net return of claims is free can return all of them.
    if !stays or returned.amount != Poly.named(Rule.net(claim)) {
        return Err(CannotClose)
    }
    everything = r.changes.join_map(|c| match c.amount.terms {
        [{ vars: [name], .. }] if name == Rule.net(claim) and c.asset.key == claim => [{ name, value: Poly.named("${claim}.supply") }]
        [{ vars: [name], .. }] if name != Rule.net(claim) => [{ name, value: Poly.negate(Poly.named(Rule.quantity(kind, c.asset))) }]
        _ => []
    })
    fill = |p| everything.fold(p, |acc, e| Poly.substitute(acc, e.name, e.value))
    facts = tidy(r.facts.map(|f| Model.Fact.map(f, fill)), r.hints)
    if impossible(facts) {
        return Err(CannotClose)
    }
    Ok({
        ..r,
        name: "last ${r.name}",
        hints: r.hints.drop_if(|h| everything.any(|e| e.name == h)),
        # Claims are outstanding as long as the state lives.
        facts: facts.drop_if(|f| f == Model.Fact.AtLeastZero(Poly.minus(Poly.named("${claim}.supply"), Poly.of(1)))),
        changes: r.changes.map(|c| { ..c, amount: fill(c.amount) }),
        next: Closes(Err(ToCaller)),
    })
}

# Creating a state is a change from nothing, so its first amounts are the net changes.
opening : Model.Kind, Model.Deal -> Try(Rule.Rule, Syntax.Error)
opening = |kind, d| {
    holds = d.creates.keep_if(|c| c.kind == kind.name).join_map(|c| c.holds)
    positive = d.params.map(|p| Model.Fact.AtLeastZero(Poly.minus(Poly.named(p), Poly.of(1))))
    sum = add_moves({ unknown: d.params, facts: d.facts.concat(positive), nets: [] }, d.action, holds)
    solved = solve(sum)
    first_amounts = solved.nets.map(|n| {
        first_amount = Poly.named(Rule.quantity(kind, n.asset))
        amount = if Ok(n.asset.key) == kind.claim { Poly.negate(first_amount) } else { first_amount }
        { name: Rule.net(n.asset.key), change: n.amount, amount }
    })
    named = |p| first_amounts.fold(p, |acc, x| Poly.substitute(acc, x.name, x.amount))
    # A net change that depends on another one must equal the amount the state starts with.
    linked = first_amounts.drop_if(|x| x.change == Poly.named(x.name)).map(|x| Model.Fact.IsZero(Poly.minus(named(x.change), x.amount)))
    Ok({
        name: d.action,
        kind: kind.name,
        actions: [d.action],
        hints: solved.unknown.drop_if(|h| h.starts_with(Rule.net(""))),
        facts: tidy(solved.facts.map(|f| Model.Fact.map(f, |p| moment(named(p)))).concat(linked), solved.unknown),
        changes: [],
        payments: [],
        next: Appears,
        reads: kind.reads,
    })
}
