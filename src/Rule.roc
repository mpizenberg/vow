# From actions to what a script must check.
#
# Several actions can change one state in the same transaction, each used any number of times.
# Their contributions add up, so a script only needs to see the net change. This module sums the
# actions that can combine, then eliminates the individual amounts it can do without.

import Expr
import Int
import Model
import Poly
import Prim
import Ratio
import Syntax
import Unique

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
        # `made` is the state that a payment creates, if any.
        payments : List({ to : Expr, lines : List(Rule.Line), made : Try(Model.Creation, [Nothing]) }),
        side : Try(Str, [NoSide]),
        next : [Stays, Turns(Model.Creation), Ends(Try(Expr, [Anywhere])), Closes, Appears(Try(Model.Creation, [FromOthers]))],
        reads : List(Model.Read),
    }

    ## Every way to spend a state of this kind.
    spending : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    spending = |protocol, kind| {
        deals = protocol.deals.keep_if(|d| d.state == Ok(kind.name))
        groups = deals.fold([], |found, d| {
            joins = |group| match group {
                [first, ..] => Rule.together(first, d)
                [] => Bool.False
            }
            match found.find_first_index(joins) {
                Ok(i) => found.update(i, |g| g.append(d)) ?? found
                Err(_) => found.append([d])
            }
        })
        rules = groups.map_try(|g| {
            r = rule(kind, protocol.deals, g)?
            # When the last claim returns, the state ends and its remainder leaves with it.
            leaving = g.drop_if(|d| d.needs_claims)
            last = if leaving.is_empty() { Err(CannotClose) } else { closing(kind, rule(kind, protocol.deals, leaving)?) }
            Ok(match last {
                Ok(l) => [r, l]
                Err(_) => [r]
            })
        })?
        Ok(rules.join())
    }

    ## Whether a rule ends a state because its last claims return.
    is_closing : Rule.Rule -> Bool
    is_closing = |r| match r.next {
        Closes => Bool.True
        _ => Bool.False
    }

    ## Every way to create a state whose claims are minted with it.
    creating : Model.Protocol, Model.Kind -> Try(List(Rule.Rule), Syntax.Error)
    creating = |protocol, kind| {
        opened = protocol.deals.keep_if(|d| d.state.is_err() and d.creates.any(|c| c.kind == kind.name)).map_try(|d| opening(kind, d))?
        from_others = protocol.deals.map_try(|d| match d.next {
            Become(c) if c.kind == kind.name and d.state != Ok(kind.name) and kind.claim.is_ok() => {
                facts = Rule.throughout(d, restated(protocol, kind, d, c))?
                Ok([{
                    name: d.action,
                    kind: kind.name,
                    actions: [d.action],
                    hints: [],
                    # The state that this one replaces keeps most of the claims in one output, so both
                    # scripts mean the same one.
                    facts: facts.concat(kind.shape),
                    changes: [],
                    payments: [],
                    side: Err(NoSide),
                    next: Appears(Err(FromOthers)),
                    reads: kind.reads.concat(d.reads.keep_if(published)),
                }])
            }
            _ => Ok([])
        })?.join()
        Ok(opened.concat(from_others))
    }

    ## Names the amount of an asset that the output of a payment holds.
    paid : U64, Model.Asset -> Str
    paid = |k, asset| "paid:${k.to_str()}:${asset.key}"

    ## Names the rounded amount of a move, by its place in the action.
    moved : Str, U64 -> Str
    moved = |action, i| "${action}#${i.to_str()}"

    ## Names the rounded amount of a payment, by its place in the action.
    owed : U64 -> Str
    owed = |k| "pay#${k.to_str()}"

    ## What the source calls an asset that a state holds.
    label_of : Model.Kind, Model.Asset -> Str
    label_of = |kind, asset| kind.holds.find_first(|h| h.asset.key == asset.key).map_ok(|h| h.label) ?? asset.key

    ## What the amounts of an action divide by.
    divisors : Model.Deal -> List(Poly)
    divisors = |d| {
        claims = match d.next {
            Become(c) => c.holds
            _ => []
        }
        moves = d.moves.concat(claims).concat(d.creates.join_map(|c| c.holds))
        Unique.of(moves.map(|m| m.amount).concat(d.payments.map(|p| p.amount)).join_map(|r| r.by))
    }

    ## The ends of a transaction's interval where `p` can be lowest. What grows or falls evenly is
    ## never lower in between.
    ends : Poly -> List(Str)
    ends = |p| {
        factor = Poly.linear_in(p, "now").factor
        if Poly.all_positive(factor) {
            ["now.from"]
        } else if Poly.all_positive(Poly.negate(factor)) {
            ["now.until"]
        } else {
            ["now.from", "now.until"]
        }
    }

    ## `p` at one end of the interval.
    at_end : Poly, Str -> Poly
    at_end = |p, end| Poly.replace(p, [{ name: "now", value: Poly.named(end) }])

    ## Conditions on `now` must hold throughout the interval in which the transaction is valid, so
    ## the uncertainty always counts against whoever submits it.
    throughout : Model.Deal, List(Model.Fact) -> Try(List(Model.Fact), Syntax.Error)
    throughout = |d, facts| facts.map_try(|f| {
        polys = Model.Fact.bounds(f)
        if polys.any(|p| Poly.degree(p, "now") > 1) {
            return Err({ at: d.at, message: "`${d.action}` multiplies the time by itself. A script only checks the ends of the interval, and here the worst moment could be between them. Take the moment as a parameter, and say `before` or `after` it." })
        }
        Ok(if polys.is_empty() { [f] } else { Unique.of(polys.join_map(Rule.ends)).map(|end| Model.Fact.map(f, |p| Rule.at_end(p, end))) })
    }).map_ok(|all| all.join())

    ## What makes `got` a fair amount for a flow, when this is at least zero. Whoever submits the
    ## transaction can always refuse it, so only the other side needs protection: a state or a party
    ## must receive at least its due, and a state must give at most what it owes.
    fair : Poly, Ratio, Model.Rounding, Bool -> Poly
    fair = |got, amount, round, at_least| {
        surplus = Poly.minus(Poly.times(got, amount.den), amount.num)
        favored = if at_least { surplus } else { Poly.negate(surplus) }
        if (round == Up) == at_least { favored } else { Poly.plus(favored, Poly.minus(amount.den, Poly.of(1))) }
    }

    ## Whether two actions can act on the same state in one transaction.
    together : Model.Deal, Model.Deal -> Bool
    together = |a, b| a.state == b.state and combine(a) and combine(b) and a.facts == b.facts and a.reads == b.reads

    ## An action says `alone` where other uses would be added to it and must not be, and only there.
    ## Contributions have a total only if each is proportional to the amounts its own action chooses.
    alone_where_needed : Model.Deal -> Try({}, Syntax.Error)
    alone_where_needed = |d| {
        curved = |r| {
            power = |p| p.terms.fold(0.U64, |n, t| n.max(t.vars.count_if(|v| d.params.contains(v))))
            power(r.num) > 1 or power(r.den) > 0
        }
        if d.alone and !adds_up(d) {
            Err({ at: d.at, message: "`${d.action}` is used once and with no other action anyway, so `alone` changes nothing. Remove it." })
        } else if combine(d) and d.moves.any(|m| curved(m.amount)) {
            Err({ at: d.at, message: "The effect of `${d.action}` is not proportional to its amounts, so several uses would not add up. Mark it `alone`." })
        } else {
            Ok({})
        }
    }

    ## `p` where only some of all the actions take part. The sum of a parameter over all uses is then the
    ## net check's own parameter, and zero for the other actions.
    among : List(Model.Deal), List(Model.Deal), Poly -> Poly
    among = |all, some, p| Poly.replace(p, all.join_map(|d| d.params.map(|x| { name: "total ${x}", value: if some.any(|s| s.action == d.action) { Poly.named(x) } else { Poly.zero } })))

    ## An action that counts what others do has to share its transaction with them, or the total is always zero.
    ## With `alone`, the source says so itself.
    totals_met : Model.Protocol, Model.Deal -> Try({}, Syntax.Error)
    totals_met = |protocol, d| {
        amounts = d.moves.map(|m| m.amount).concat(d.payments.map(|p| p.amount)).join_map(|r| [r.num, r.den])
        fields = match d.next {
            Become(c) => numbers(c).map(|x| x.value)
            _ => []
        }
        used = d.facts.join_map(numbers_of).concat(amounts.concat(fields).join_map(Poly.vars))
        apart = |x| x.state == d.state and x.action != d.action and !x.alone and !Rule.together(d, x)
        match protocol.deals.keep_if(|x| !d.alone and apart(x)).join_map(|x| x.params.map(|n| (x, "total ${n}"))).find_first(|(_, n)| used.contains(n)) {
            Err(_) => Ok({})
            Ok((x, total)) => {
                only = |a, b| a.facts.drop_if(|f| b.facts.contains(f)).map(|f| "only `${a.action}` needs ${Model.Fact.to_str(f, protocol.names)}")
                why = match [d, x].find_first(|a| !adds_up(a)) {
                    Ok(a) => "`${a.action}` is used once and with no other action"
                    Err(_) => only(d, x).concat(only(x, d)).first() ?? "they read different things"
                }
                Err({ at: d.at, message: "`${d.action}` uses `${total}`, which is always zero, because `${d.action}` and `${x.action}` can't share a transaction: ${why}." })
            }
        }
    }

    ## Names the net change of an asset in a state.
    net : Str -> Str
    net = |key| "net:${key}"

    ## The quantity that an asset held by a state stands for: an amount, or the claims in
    ## circulation, which are those that the state does not hold.
    quantity : Model.Kind, Model.Asset -> Str
    quantity = |kind, asset| if Ok(asset.key) == kind.claim { "${asset.key}.supply" } else { "${Model.variable(kind.name)}.${Rule.label_of(kind, asset)}" }

    ## Numbers that a script reads without knowing that they are at least zero, because whoever
    ## builds the transaction chooses them.
    unsure : Rule.Rule -> List(Str)
    unsure = |r| {
        # The datum of an existing state was checked when it was made.
        new = match r.next {
            Appears(_) => Bool.True
            _ => Bool.False
        }
        chosen = r.reads.keep_if(|x| match x.expr {
            Call(f, [slot]) if f == Prim.un_i => Expr.free(slot).any(|n| n.starts_with("arg:") or n.starts_with("fact:") or (new and n.ends_with(".slots")))
            _ => Bool.False
        }).map(|x| x.name)
        r.hints.concat(chosen).concat(shown(r))
    }

    ## The same rule with other ways to write its numbers.
    map : Rule.Rule, (Poly -> Poly) -> Rule.Rule
    map = |r, f| {
        lines = |list| list.map(|l| { ..l, amount: f(l.amount) })
        {
            ..r,
            facts: r.facts.map(|x| Model.Fact.map(x, f)),
            changes: lines(r.changes),
            payments: r.payments.map(|p| { ..p, lines: lines(p.lines), made: p.made.map_ok(|c| in_creation(c, f)) }),
            next: match r.next {
                Turns(c) => Turns(in_creation(c, f))
                Appears(Ok(c)) => Appears(Ok(in_creation(c, f)))
                other => other
            },
        }
    }

    ## Where a new state shows the data in its fields, with what an action puts there.
    shown_data : Model.Creation -> List({ shown : Expr, value : Expr })
    shown_data = |c| c.slots.map_with_index(|s, i| match s {
        Stored(e) => [{ shown: Expr.Item(Expr.Free("${Model.variable(c.kind)}.slots"), i + c.head.len()), value: e }]
        Computed(_, _) => []
    }).join()

    ## Claims handed out when one state becomes another.
    issued : Model.Creation -> Poly
    issued = |c| c.holds.fold(Poly.zero, |sum, m| if m.into { Poly.minus(sum, m.amount.num) } else { Poly.plus(sum, m.amount.num) })

    ## What the state a rule leads to calls its amounts and numbers, with their values. Only for a
    ## state that takes the place of this one.
    becoming : Model.Kind, Rule.Rule, Model.Creation -> List({ name : Str, value : Poly })
    becoming = |kind, r, c| {
        after = remaining(kind, r)
        amounts = c.assets.map(|a| {
            before = Rule.quantity(kind, a.asset)
            { name: a.name, value: after.find_first(|x| x.name == before).map_ok(|x| x.value) ?? Poly.named(before) }
        })
        values = amounts.concat(stored(kind, r))
        match c.claim {
            Ok(name) if c.kind != kind.name => values.append({ name: "${name}.supply", value: Rule.through_finals(kind, r, Rule.issued(c)) })
            _ => values
        }
    }

    ## Every quantity and number that a rule changes, with its value afterwards.
    finals : Model.Kind, Rule.Rule -> List({ name : Str, value : Poly })
    finals = |kind, r| (match r.next {
        # A name may stand for another asset than before.
        Turns(c) if c.kind == kind.name => {
            named = Rule.becoming(kind, r, c)
            named.drop_if(|x| x.value == Poly.named(x.name)).concat(remaining(kind, r).drop_if(|x| named.any(|n| n.name == x.name)))
        }
        _ => remaining(kind, r)
    }).concat(totals(kind, r))

    ## States a polynomial with final amounts instead of net changes.
    through_finals : Model.Kind, Rule.Rule, Poly -> Poly
    through_finals = |kind, r, p| final_amounts(kind, r.changes, p)
}

final_amounts : Model.Kind, List(Rule.Line), Poly -> Poly
final_amounts = |kind, changes, p| Poly.replace(p, changes.map(|c| {
    name = Rule.quantity(kind, c.asset)
    change = Poly.minus(Poly.named("final ${name}"), Poly.named(name))
    { name: Rule.net(c.asset.key), value: if Ok(c.asset.key) == kind.claim { Poly.negate(change) } else { change } }
}))

# What is left of the assets that a rule moves, by the names that the state had for them.
remaining : Model.Kind, Rule.Rule -> List({ name : Str, value : Poly })
remaining = |kind, r| r.changes.map(|c| {
    name = Rule.quantity(kind, c.asset)
    value = if c.amount == Poly.named(Rule.net(c.asset.key)) {
        Poly.named("final ${name}")
    } else {
        change = Rule.through_finals(kind, r, c.amount)
        Poly.plus(Poly.named(name), if Ok(c.asset.key) == kind.claim { Poly.negate(change) } else { change })
    }
    { name, value }
})

published : Model.Read -> Bool
published = |x| Expr.free(x.expr).any(|n| n.starts_with("fact:"))

# What an action asks for when it turns another state into this one, as far as the new state shows
# it. Whoever makes up the old state chooses the rest.
restated : Model.Protocol, Model.Kind, Model.Deal, Model.Creation -> List(Model.Fact)
restated = |protocol, kind, d, c| {
    own = Model.variable(kind.name)
    numbers_kept = c.slots.join_map(|s| match s {
        Computed(name, { terms: [{ vars: [v], factor }] }) if factor == Int.one => [{ name: v, value: Poly.named(name) }]
        _ => []
    })
    outside = protocol.param_reads.concat(d.reads.keep_if(published)).map(|x| x.name).append("now")
    visible_number = |v| outside.contains(v) or numbers_kept.any(|n| n.name == v)
    number = |p| Poly.replace(p, numbers_kept)
    owner = Model.staker(Model.staking_of(own))
    parts_kept = Rule.shown_data(c).map(|x| { old: x.value, new: x.shown }).concat(d.facts.join_map(|f| match f {
        Approved(Credential(e)) if c.stake == Model.staked_by(e) => [{ old: e, new: owner }]
        _ => []
    }))
    part = |e| Expr.renamed(e, parts_kept)
    visible_part = |e| Expr.free(part(e)).all(|n| n.starts_with("param:") or n.starts_with("fact:") or n.starts_with("${own}."))
    facts = d.facts.join_map(|f| match f {
        AtLeastZero(p) | IsZero(p) if Poly.vars(p).all(visible_number) => [Model.Fact.map(f, number)]
        Approved(Signature(e)) if visible_part(e) => [Model.Fact.Approved(Signature(part(e)))]
        Approved(Credential(e)) if visible_part(e) => [Model.Fact.Approved(Credential(part(e)))]
        Approved(Secret(g, u)) if visible_part(g) and visible_part(u) => [Model.Fact.Approved(Secret(part(g), part(u)))]
        Approved(OutOf(n, e, group)) if visible_part(e) => [Model.Fact.Approved(OutOf(n, part(e), group))]
        _ => []
    })
    issued = Rule.issued(c)
    supply = kind.claim.map_ok(|name| Poly.named("${name}.supply")) ?? Poly.zero
    if Poly.vars(issued).all(visible_number) { facts.append(Model.Fact.IsZero(Poly.minus(supply, number(issued)))) } else { facts }
}

# The numbers in the datum of the state that a rule leads to.
stored : Model.Kind, Rule.Rule -> List({ name : Str, value : Poly })
stored = |kind, r| match r.next {
    Turns(c) => numbers(c).map(|x| { ..x, value: Rule.through_finals(kind, r, x.value) })
    _ => []
}

# How a rule changes the sums over all states that belong to this one.
totals : Model.Kind, Rule.Rule -> List({ name : Str, value : Poly })
totals = |kind, r| {
    added = made_beside(r.payments).map_ok(numbers) ?? []
    removed = match r.side {
        Ok(member) => r.reads.map(|x| x.name).keep_if(|n| n.starts_with("${Model.variable(member)}."))
        Err(_) => []
    }
    names = added.map(|x| x.name).concat(removed.drop_if(|n| added.any(|x| x.name == n)))
    names.map(|name| {
        more = added.find_first(|x| x.name == name).map_ok(|x| Rule.through_finals(kind, r, x.value)) ?? Poly.zero
        less = if removed.contains(name) { Poly.named(name) } else { Poly.zero }
        { name: "total ${name}", value: Poly.plus(Poly.named("total ${name}"), Poly.minus(more, less)) }
    })
}

made_beside : List({ made : Try(Model.Creation, [Nothing]), .. }) -> Try(Model.Creation, [Nothing])
made_beside = |payments| payments.fold(Err(Nothing), |found, p| if found.is_ok() { found } else { p.made })

# The numbers in new datums that the script reads instead of computing.
shown : Rule.Rule -> List(Str)
shown = |r| {
    next = match r.next {
        Turns(c) => numbers(c).map(|x| { ..x, name: "final ${x.name}" })
        _ => []
    }
    beside = made_beside(r.payments).map_ok(|c| numbers(c).map(|x| { ..x, name: "new ${x.name}" })) ?? []
    all = next.concat(beside)
    all.map(|x| x.name).keep_if(|f| all.any(|x| x.value == Poly.named(f)))
}

numbers : Model.Creation -> List({ name : Str, value : Poly })
numbers = |c| c.slots.join_map(|s| match s {
    Computed(name, value) => [{ name, value }]
    Stored(_) => []
})

combine : Model.Deal -> Bool
combine = |d| adds_up(d) and !d.alone

# Whether an action only moves amounts that its people choose, so that several uses have a total.
adds_up : Model.Deal -> Bool
adds_up = |d| {
    stays = match d.next {
        Stay => Bool.True
        _ => Bool.False
    }
    # What an action moves however often it is used can't be added up.
    counted = d.moves.all(|m| m.amount.num.terms.all(|t| t.vars.any(|v| d.params.contains(v))))
    stays and counted and d.payments.is_empty() and !d.facts.any(Model.is_paid) and d.choices.is_empty() and d.creates.is_empty() and d.side.is_err()
}

# ---- summing ----

Sum : {
    # Amounts chosen by the people acting, then amounts that are the result of rounding.
    unknown : List(Str),
    facts : List(Model.Fact),
    nets : List({ asset : Model.Asset, amount : Poly }),
    # The state that this one becomes, if any.
    made : Try(Model.Creation, [Nothing]),
    # The state that is created beside it, if any.
    beside : Try(Model.Creation, [Nothing]),
    # A state that ends has no output to show its net changes.
    ends : Bool,
}

add_net : List({ asset : Model.Asset, amount : Poly }), Model.Asset, Poly -> List({ asset : Model.Asset, amount : Poly })
add_net = |nets, asset, amount| match nets.find_first_index(|n| n.asset.key == asset.key) {
    Ok(i) => nets.update(i, |n| { ..n, amount: Poly.plus(n.amount, amount) }) ?? nets
    Err(_) => nets.append({ asset, amount })
}

# A flow never goes the other way. What is due over the whole interval is the most that is due at any
# moment in it.
forward : List({ amount : Ratio, .. }), Bool -> List(Model.Fact)
forward = |flows, due| flows.map(|m| m.amount.num).keep_if(|p| p.terms.any(|t| t.factor.is_negative())).join_map(|p| {
    Rule.ends(if due { Poly.negate(p) } else { p }).map(|end| Model.Fact.AtLeastZero(Rule.at_end(p, end)))
})

# The amount of a move, as a new unknown when it involves a division.
settle : Sum, Str, Ratio, Model.Rounding, Bool -> (Sum, Poly)
settle = |sum, name, amount, round, at_least| {
    if round == Exact {
        return (sum, amount.num)
    }
    got = Poly.named(name)
    ({ ..sum, unknown: sum.unknown.append(name), facts: sum.facts.append(Model.Fact.AtLeastZero(Rule.fair(got, amount, round, at_least))) }, got)
}

add_moves : Sum, Str, List(Model.Move) -> Sum
add_moves = |sum, action, moves| {
    var $sum = sum
    var $i = 0.U64
    for m in moves {
        (next, amount) = settle($sum, Rule.moved(action, $i), m.amount, m.round, m.into)
        signed = if m.into { amount } else { Poly.negate(amount) }
        $sum = { ..next, nets: add_net(next.nets, m.asset, signed) }
        $i = $i + 1
    }
    $sum
}

# `all` are the actions of the protocol, of which `deals` take part.
rule : Model.Kind, List(Model.Deal), List(Model.Deal) -> Try(Rule.Rule, Syntax.Error)
rule = |kind, all, deals| {
    first = match deals {
        [d, ..] => d
        [] => return Err({ at: { line: 0, col: 0 }, message: "no action" })
    }
    single = deals.len() == 1
    # An amount of zero is not an action. In a mix, each action may be absent.
    least = if single { 1 } else { 0 }
    made = match first.next {
        Become(c) => Ok(c)
        _ => Err(Nothing)
    }
    ends = match first.next {
        End(_) => Bool.True
        _ => Bool.False
    }
    moves = deals.join_map(|d| d.moves)
    flows = forward(moves.keep_if(|m| m.into), Bool.True).concat(forward(moves.drop_if(|m| m.into), Bool.False)).concat(forward(first.payments, Bool.True))
    some_left = if deals.any(|d| d.needs_claims) {
        claim = kind.claim.map_ok(|c| "final ${c}.supply") ?? ""
        [Model.Fact.AtLeastZero(Poly.minus(Poly.named(claim), Poly.of(1)))]
    } else { [] }
    few = match made {
        Ok(c) if !c.holds.is_empty() => [Model.minority(Rule.issued(c))]
        _ => []
    }
    var $sum = { unknown: [], facts: first.facts.concat(flows).concat(few).concat(some_left), nets: [], made, beside: made_beside(first.payments), ends }
    for d in deals {
        positive = d.params.map(|p| Model.Fact.AtLeastZero(Poly.minus(Poly.named(p), Poly.of(least))))
        $sum = add_moves({ ..$sum, unknown: d.params.concat($sum.unknown), facts: $sum.facts.concat(positive) }, d.action, d.moves)
    }
    # What each party must receive. The script reads what it does receive from the outputs.
    var $payments = []
    var $k = 0.U64
    for p in first.payments {
        (next, amount) = settle($sum, Rule.owed($k), p.amount, p.round, Bool.True)
        $sum = next
        # Two names may stand for the same asset, so each gets an output of its own.
        joins = |q| q.to == p.to and if p.made.is_ok() { q.made.is_ok() } else { q.made.is_err() and q.lines.any(|l| l.asset.key == p.asset.key) }
        $payments = match $payments.find_first_index(joins) {
            Ok(i) => $payments.update(i, |q| { ..q, lines: add_net(q.lines, p.asset, amount) }) ?? $payments
            Err(_) => $payments.append({ to: p.to, lines: [{ asset: p.asset, amount }], made: p.made })
        }
        $k = $k + 1
    }
    paid = $payments.map_with_index(|q, i| { ..q, lines: q.lines.map(|l| { ..l, amount: Poly.named(Rule.paid(i, l.asset)) }) })
    due = List.map2($payments, paid, |q, r| List.map2(q.lines, r.lines, |owed, got| Model.Fact.AtLeastZero(Poly.minus(got.amount, owed.amount)))).join()
    $sum = { ..$sum, facts: $sum.facts.concat(due) }
    in_total = |p| Rule.among(all, deals, p)
    changed = made_numbers($sum).map(|x| "final ${x.name}")
    unchanged = |p| Poly.replace(p, Poly.vars(p).keep_if(|v| v.starts_with("final ") and !changed.contains(v)).map(|v| { name: v, value: Poly.named(v.drop_prefix("final ")) }))
    held = match made {
        Ok(c) if c.kind == kind.name => c.assets
        _ => []
    }
    shown_after = held.concat($sum.nets.map(|n| { name: Rule.quantity(kind, n.asset), asset: n.asset }).drop_if(|n| held.any(|h| h.name == n.name)))
    finals = |p| unchanged(Poly.replace(p, shown_after.map(|x| {
        net = $sum.nets.find_first(|n| n.asset.key == x.asset.key).map_ok(|n| n.amount) ?? Poly.zero
        change = if Ok(x.asset.key) == kind.claim { Poly.negate(net) } else { net }
        { name: "final ${x.name}", value: Poly.plus(Poly.named(Rule.quantity(kind, x.asset)), change) }
    })))
    facts = Rule.throughout(first, $sum.facts.map(|f| Model.Fact.map(f, |p| in_total(finals(p)))))?
    nets = $sum.nets.map(|n| { ..n, amount: in_total(n.amount) }).drop_if(|n| Poly.is_zero(n.amount))
    not_zero = deals.join_map(Rule.divisors)
    solved = solve({ unknown: $sum.unknown, facts, nets, made: $sum.made.map_ok(|c| in_creation(c, in_total)), beside: $sum.beside.map_ok(|c| in_creation(c, in_total)), ends }, not_zero, |p| final_amounts(kind, nets, p))
    # An asset that the source doesn't list as held is only read where it moves, or where the state
    # comes to hold it.
    unlisted = nets.map(|n| n.asset).concat(made.map_ok(|c| c.assets.map(|a| a.asset).drop_if(|a| nets.any(|n| n.asset.key == a.key))) ?? []).drop_if(|a| Ok(a.key) == kind.claim or kind.holds.any(|h| h.asset.key == a.key))
    found = unlisted.map(|a| { name: Rule.quantity(kind, a), expr: Expr.Call(Prim.lookup_coin, [a.policy, a.name, Expr.Free("${Model.variable(kind.name)}.value")]) })
    next = match (first.next, solved.made) {
        (Stay, _) => Stays
        (End(whom), _) => Ends(whom)
        (_, Ok(c)) => Turns(c)
        (_, Err(_)) => Stays
    }
    r = {
        name: deals.map(|d| d.action)->Str.join_with(" + "),
        kind: kind.name,
        actions: deals.map(|d| d.action),
        hints: first.choices.map(|c| c.name).concat(solved.unknown),
        facts: solved.facts,
        changes: solved.nets,
        payments: paid.map(|p| if p.made.map_ok(|c| !c.slots.is_empty()) == Ok(Bool.True) { { ..p, made: solved.beside } } else { p }),
        side: first.side,
        next,
        reads: first.reads.concat(found),
    }
    # Nothing else says that numbers chosen by the builder are not negative.
    used = solved.facts.join_map(numbers_of).concat(datum_numbers(solved).map(|x| x.value).concat(solved.nets.map(|n| n.amount)).join_map(Poly.vars))
    checked = Rule.unsure(r).keep_if(|v| used.contains(v)).map(|v| Model.Fact.AtLeastZero(Poly.named(v)))
    Ok({ ..r, facts: tidy(solved.facts.concat(checked), Rule.unsure(r), not_zero) })
}

# ---- eliminating ----

# Expresses all facts through the net changes, which outputs show, and as few other unknown
# amounts as possible. Those that remain have to be in the redeemer.
solve : Sum, List(Poly), (Poly -> Poly) -> Sum
solve = |sum, not_zero, by_finals| {
    var $sum = sum
    # Name everything that the next output shows, and express the unknown amounts through it.
    var $i = 0.U64
    while $i < visible(sum).len() {
        seen = visible($sum).get($i) ?? { name: "", value: Poly.zero }
        $i = $i + 1
        # Rounded amounts go first: what remains is then never negative.
        match $sum.unknown.find_last(|u| is_unit(Poly.linear_in(seen.value, u).factor)) {
            Ok(u) => {
                part = Poly.linear_in(seen.value, u)
                gap = Poly.minus(Poly.named(seen.name), part.rest)
                value = if Poly.all_positive(part.factor) { gap } else { Poly.negate(gap) }
                $sum = rewrite({ ..$sum, unknown: $sum.unknown.drop_if(|x| x == u) }, |p| Poly.substitute(p, u, value))
            }
            Err(_) => {}
        }
    }
    var $hints = []
    # Rounded amounts, which come last, only meet the bounds of their own flow.
    for u in $sum.unknown.iter_rev() {
        exposed = $sum.nets.any(|n| Poly.mentions(n.amount, u)) or made_polys($sum).any(|p| Poly.mentions(p, u))
        match if exposed { Err(Stuck) } else { eliminate($sum.facts, u, not_zero, by_finals) } {
            Ok(facts) => {
                $sum = { ..$sum, facts }
            }
            Err(_) => {
                $hints = $hints.append(u)
            }
        }
    }
    { ..$sum, unknown: $hints }
}

polys_of : Model.Fact -> List(Poly)
polys_of = |f| match f {
    AtLeastZero(p) | IsZero(p) => [p]
    _ => []
}

numbers_of : Model.Fact -> List(Str)
numbers_of = |f| polys_of(f).join_map(Poly.vars)

made_numbers : Sum -> List({ name : Str, value : Poly })
made_numbers = |sum| sum.made.map_ok(numbers) ?? []

# The numbers in all new datums, as a script reads them.
datum_numbers : Sum -> List({ name : Str, value : Poly })
datum_numbers = |sum| made_numbers(sum).map(|x| { ..x, name: "final ${x.name}" }).concat((sum.beside.map_ok(numbers) ?? []).map(|x| { ..x, name: "new ${x.name}" }))

# What outputs show: net changes, then numbers in datums.
visible : Sum -> List({ name : Str, value : Poly })
visible = |sum| (if sum.ends { [] } else { sum.nets }).map(|n| { name: Rule.net(n.asset.key), value: n.amount }).concat(datum_numbers(sum))

# Every number that a new state depends on.
made_polys : Sum -> List(Poly)
made_polys = |sum| datum_numbers(sum).map(|x| x.value).concat(sum.made.map_ok(|c| c.holds.map(|m| m.amount.num)) ?? [])

rewrite : Sum, (Poly -> Poly) -> Sum
rewrite = |sum, f| {
    ..sum,
    facts: sum.facts.map(|x| Model.Fact.map(x, f)),
    nets: sum.nets.map(|n| { ..n, amount: f(n.amount) }),
    made: sum.made.map_ok(|c| in_creation(c, f)),
    beside: sum.beside.map_ok(|c| in_creation(c, f)),
}

in_creation : Model.Creation, (Poly -> Poly) -> Model.Creation
in_creation = |c, f| {
    ..c,
    slots: c.slots.map(|s| match s {
        Computed(name, value) => Computed(name, f(value))
        Stored(_) => s
    }),
    holds: c.holds.map(|m| { ..m, amount: Ratio.of(f(m.amount.num)) }),
}

is_unit : Poly -> Bool
is_unit = |p| p == Poly.of(1) or p == Poly.of(-1)

# Fourier-Motzkin: some value of `name` satisfies all facts exactly when every lower bound is at
# most every upper bound. Where a factor is zero, the rest alone must not be negative, which only a
# bound on the other side with a positive factor still says.
eliminate : List(Model.Fact), Str, List(Poly), (Poly -> Poly) -> Try(List(Model.Fact), [Stuck])
eliminate = |facts, name, not_zero, seen| {
    constant = |p| p.terms.any(|t| t.vars.is_empty())
    term_is_positive = |t| constant(Poly.simplest({ terms: [t] }, not_zero))
    positive = |part| Poly.simplest(part.factor, not_zero).terms.any(term_is_positive)
    var $free = []
    var $lower = []
    var $upper = []
    for f in facts {
        match f {
            AtLeastZero(p) if Poly.mentions(p, name) => {
                part = Poly.linear_in(p, name)
                if Poly.all_positive(seen(part.factor)) {
                    $lower = $lower.append(part)
                } else if Poly.all_positive(seen(Poly.negate(part.factor))) {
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
    if !($lower.all(positive) or $upper.any(positive)) or !($upper.all(positive) or $lower.any(positive)) {
        return Err(Stuck)
    }
    pairs = $lower.join_map(|l| $upper.map(|u| {
        Model.Fact.AtLeastZero(Poly.plus(Poly.times(l.rest, u.factor), Poly.times(u.rest, l.factor)))
    }))
    Ok($free.concat(pairs))
}

expect {
    at_least = |p| Model.Fact.AtLeastZero(p)
    price = Poly.named("price")
    n = Poly.named("n")
    due = at_least(Poly.minus(Poly.named("paid"), Poly.times(n, price)))
    least = |factor| at_least(Poly.minus(Poly.times(n, factor), Poly.named("got")))
    joined = |factor| at_least(Poly.minus(Poly.times(Poly.named("paid"), factor), Poly.times(Poly.named("got"), price)))
    eliminate([due], "n", [], |p| p) == Err(Stuck)
        and eliminate([due, least(price)], "n", [], |p| p) == Err(Stuck)
            and eliminate([due, least(Poly.of(1))], "n", [], |p| p) == Ok([joined(Poly.of(1))])
                and eliminate([due, least(price)], "n", [price], |p| p) == Ok([joined(price)])
}

# What is left of an amount isn't negative, though a difference looks as if it could be.
expect {
    v = |name| Poly.named(name)
    facts = [Poly.minus(v("paid"), v("n")), Poly.minus(Poly.times(v("n"), Poly.minus(v("held"), v("gone"))), v("got"))].map(|p| Model.Fact.AtLeastZero(p))
    by_finals = |p| Poly.replace(p, [{ name: "gone", value: Poly.minus(v("held"), v("left")) }])
    eliminate(facts, "n", [], |p| p) == Err(Stuck) and eliminate(facts, "n", [], by_finals).is_ok()
}

# Removes facts that hold by themselves, repeated facts and common factors that are not zero.
# `loose` amounts come from the redeemer, so nothing is known about them.
tidy : List(Model.Fact), List(Str), List(Poly) -> List(Model.Fact)
tidy = |facts, loose, not_zero| {
    natural = |v| !loose.contains(v) and !v.starts_with(Rule.net(""))
    var $kept = []
    for f in facts.map(|x| Model.Fact.map(x, |p| Poly.simplest(p, not_zero))) {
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
    fill = |p| Poly.replace(p, everything)
    some = Model.Fact.AtLeastZero(Poly.minus(Poly.named("${claim}.supply"), Poly.of(1)))
    # Whatever else the state holds is not theirs to take.
    changes = r.changes.map(|c| { ..c, amount: fill(c.amount) })
    left = kind.holds.map(|h| {
        change = changes.find_first(|c| c.asset.key == h.asset.key).map_ok(|c| c.amount) ?? Poly.zero
        Model.Fact.IsZero(Poly.plus(Poly.named(Rule.quantity(kind, h.asset)), change))
    })
    # Nor can it end before all that belongs to it has.
    alone = match kind.seal {
        Ok(seal) => [Model.Fact.IsZero(Poly.minus(Poly.named(Rule.quantity(kind, seal)), Poly.of(Model.whole_supply)))]
        Err(_) => []
    }
    # Whoever returns all claims in circulation has shown that there is no other state with them.
    facts = tidy(r.facts.drop_if(|f| kind.genuine.contains(f)).map(|f| Model.Fact.map(f, fill)).concat(left).concat(alone).append(some), r.hints, [])
    if impossible(facts) {
        return Err(CannotClose)
    }
    Ok({
        ..r,
        name: "last ${r.name}",
        hints: r.hints.drop_if(|h| everything.any(|e| e.name == h)),
        facts,
        changes,
        next: Closes,
    })
}

# Creating a state is a change from nothing, so its first amounts are the net changes.
opening : Model.Kind, Model.Deal -> Try(Rule.Rule, Syntax.Error)
opening = |kind, d| {
    created = d.creates.find_first(|c| c.kind == kind.name) ? |_| { at: d.at, message: "`${d.action}` creates no `${kind.name}`." }
    positive = d.params.map(|p| Model.Fact.AtLeastZero(Poly.minus(Poly.named(p), Poly.of(1))))
    # Typed parameters are only given where the new state doesn't show them.
    typed = d.reads.keep_if(|x| Expr.free(x.expr).any(|n| n.starts_with("arg:"))).map(|x| x.name)
    sum = add_moves({ unknown: d.params.concat(typed), facts: d.facts.concat(positive).concat(typed.map(|n| Model.Fact.AtLeastZero(Poly.named(n)))).concat(forward(created.holds, Bool.False)), nets: [], made: Ok(created), beside: Err(Nothing), ends: Bool.False }, d.action, created.holds)
    solved = solve({ ..sum, made: Ok({ ..created, holds: [] }) }, Rule.divisors(d), |p| p)
    first_amounts = solved.nets.map(|n| {
        first_amount = Poly.named(created.assets.find_first(|a| a.asset.key == n.asset.key).map_ok(|a| a.name) ?? Rule.quantity(kind, n.asset))
        amount = if Ok(n.asset.key) == kind.claim { Poly.negate(first_amount) } else { first_amount }
        { name: Rule.net(n.asset.key), change: n.amount, amount }
    }).concat(made_numbers(solved).map(|x| { name: "final ${x.name}", change: x.value, amount: Poly.named(x.name) }))
    named = |p| Poly.replace(p, first_amounts.map(|x| { name: x.name, value: x.amount }))
    # What the new state shows must be what the action says, unless it only shows a parameter.
    stated = first_amounts.drop_if(|x| x.change == Poly.named(x.name)).map(|x| Model.Fact.IsZero(Poly.minus(named(x.change), x.amount)))
    # Claims that the action doesn't mention don't circulate.
    linked = match kind.claim {
        Ok(c) if !solved.nets.any(|n| n.asset.key == c) => stated.append(Model.Fact.IsZero(Poly.named("${c}.supply")))
        _ => stated
    }
    Ok({
        name: d.action,
        kind: kind.name,
        actions: [d.action],
        hints: solved.unknown.drop_if(|h| typed.contains(h)),
        facts: tidy(Rule.throughout(d, solved.facts.map(|f| Model.Fact.map(f, named)))?.concat(linked), solved.unknown, Rule.divisors(d)),
        changes: [],
        payments: [],
        side: Err(NoSide),
        next: Appears(Ok(created)),
        reads: kind.reads.concat(d.reads),
    })
}

# A condition on time holds throughout an interval when it does at the ends that matter.
expect {
    now = Poly.named("now")
    deal = { action: "a", at: { line: 1, col: 1 }, alone: Bool.False, state: Err(Creates), inputs: [], params: [], choices: [], given: [], facts: [], window: [], needs_claims: Bool.False, names: [], moves: [], payments: [], next: Stay, creates: [], side: Err(NoSide), reads: [] }
    ends = |p| Rule.throughout(deal, [Model.Fact.AtLeastZero(p)]).map_ok(|fs| fs.join_map(numbers_of).keep_if(|v| v.starts_with("now"))) ?? []
    unclear = Poly.minus(Poly.named("a"), Poly.named("b"))
    ends(now) == ["now.from"]
        and Rule.throughout(deal, [Model.Fact.IsZero(now)]).map_ok(|fs| fs.join_map(numbers_of)) == Ok(["now.from", "now.until"])
        and ends(Poly.negate(now)) == ["now.until"]
        and ends(Poly.times(now, unclear)).any(|v| v == "now.from")
        and ends(Poly.times(now, unclear)).any(|v| v == "now.until")
        and ends(Poly.times(now, now)).is_empty()
}
