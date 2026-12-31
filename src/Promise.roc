# Checks every promise of a protocol against the rules its scripts enforce.
#
# The rules bound net changes, so a proof covers any number of actions in one transaction.

import Elab
import Expr
import Example
import Int
import Model
import Parser
import Poly
import Ratio
import Rule
import Syntax
import Tighten

Promise :: [].{
    Verdict : [
        Proved,
        # True of every well-formed state of this kind. No script makes them.
        ProvedFor(Str),
        # Stated by the source, for readers.
        Assumed(Str),
        # Where the promise breaks, with numbers that show it if some were found, and the rule that
        # allows them.
        Broken(Str, List((Str, Int)), Try(Rule.Rule, [NoRule])),
        # A number counts another asset after this rule. That breaks the promise whatever the numbers
        # are, so these only serve to build a transaction.
        Recounted(Str, List((Str, Int)), Rule.Rule),
    ]

    judge : Syntax.Protocol, Tighten.Checked -> Try(List({ name : Str, verdict : Promise.Verdict }), Syntax.Error)
    judge = |source, checked| source.promises.map_try(|p| {
        verdict = match p.claim {
            Assumes(text) => Assumed(text)
            OnlyLower(names, e) => steps(source, checked, names, e, p.at, |before, after| Model.Fact.AtLeastZero(Ratio.excess(after, before)))?
            OnlyMove(names, e) => steps(source, checked, names, e, p.at, |before, after| Model.Fact.IsZero(Ratio.excess(after, before)))?
            Keeps(e) => keeps(source, checked, e, p.at)?
            Pays(name, who, due, each) => pays(source, checked, name, who, due, each, p.at)?
            NeverBoth(a, b) => never_both(checked, a, b, p.at)?
            Can(who, name, args, conditions) => can(source, checked, who, name, args, conditions, p.at)?
        }
        Ok({ name: p.name, verdict })
    })
}

error : Syntax.Pos, Str -> Try(_, Syntax.Error)
error = |at, message| Err({ at, message })

subject : Syntax.Protocol, Model.Protocol, Syntax.Exp, Syntax.Pos -> Try(Model.Kind, Syntax.Error)
subject = |source, protocol, e, at| match Elab.subject(source, protocol, e) {
    Ok(k) => Ok(k)
    Err(_) => error(at, "This promise should name a state or a claim, as in `pool.asset`.")
}

# ---- verdicts ----

settle : Str, List(Poly), List(Model.Fact) -> Promise.Verdict
settle = |place, hypotheses, goals| match goals.find_first(|g| !Tighten.follows(hypotheses, g)) {
    Err(_) => Proved
    Ok(g) => Broken(place, Example.find(hypotheses, Tighten.hypotheses([g]), 3000), Err(NoRule))
}

# The same, for a promise about what one rule does.
allowed_by : Rule.Rule, List(Poly), List(Model.Fact) -> Promise.Verdict
allowed_by = |r, hypotheses, goals| match settle(r.name, hypotheses, goals) {
    Broken(place, numbers, _) => Broken(place, numbers, Ok(r))
    other => other
}

# The verdict on several goals together.
worst : List(Promise.Verdict) -> Promise.Verdict
worst = |all| all.fold(Proved, |found, v| match (found, v) {
    (Broken(_, _, _), _) | (Recounted(_, _, _), _) | (_, Proved) => found
    (ProvedFor(_), ProvedFor(_)) => found
    _ => v
})

# Proves a goal without relying on the maker of a state that nothing checks, or else says so.
sure : Model.Protocol, Model.Kind, Rule.Rule, List(Model.Fact) -> Promise.Verdict
sure = |protocol, kind, r, goals| {
    # A time-dependent promise must hold at any moment in the interval, even if a field
    # that controls the direction of a price has the wrong sign.
    now = Poly.named("now")
    window = if Tighten.hypotheses(goals).any(|p| Poly.mentions(p, "now")) {
        [Poly.minus(now, Poly.named("now.from")), Poly.minus(Poly.named("now.until"), now)]
    } else { [] }
    if !Tighten.is_checked(kind) and !may_repeat(kind) {
        doubtful = Tighten.doubtful(protocol, kind, r)
        if goals.all(|g| Tighten.follows(doubtful.known.concat(window), Model.Fact.map(g, doubtful.seen))) {
            return Proved
        }
    }
    conditional(protocol, kind, allowed_by(r, Tighten.known(protocol, kind, r).concat(window), goals))
}

conditional : Model.Protocol, Model.Kind, Promise.Verdict -> Promise.Verdict
conditional = |protocol, kind, verdict| match verdict {
    Proved if !Tighten.is_checked(kind) => if_well_formed(protocol, kind)
    _ => verdict
}

if_well_formed : Model.Protocol, Model.Kind -> Promise.Verdict
if_well_formed = |protocol, kind| if Tighten.well_formed(protocol, kind).is_ok() { ProvedFor(kind.name) } else { Broken("a `${kind.name}` that is not well-formed, which nothing can tell", [], Err(NoRule)) }

# Whether the fields of a state may name the same asset twice.
may_repeat : Model.Kind -> Bool
may_repeat = |kind| kind.shape.any(|f| match f {
    Different(a, b) => [a.policy, b.policy].join_map(Expr.free).any(|n| !n.starts_with("param:"))
    _ => Bool.False
})

# ---- promises about every transaction ----

# How a rule leaves the quantities of a state. A state that ends has none, except for the claims
# that are still out.
ending : Model.Kind, Rule.Rule, Poly -> Poly
ending = |kind, r, p| {
    lasts = match r.next {
        Stays => Bool.True
        Turns(c) => c.kind == kind.name
        _ => Bool.False
    }
    finals = Rule.finals(kind, r)
    gone = Poly.vars(p).keep_if(|v| v.starts_with("${Model.variable(kind.name)}.")).map(|name| { name, value: Poly.zero })
    Poly.replace(p, if lasts { finals } else { gone.concat(finals.drop_if(|x| gone.any(|g| g.name == x.name))) })
}

ratio_of : Syntax.Protocol, Model.Protocol, Model.Kind, Syntax.Exp -> Try(Ratio, Syntax.Error)
ratio_of = |source, protocol, kind, e| match Elab.in_promise(source, protocol, kind.name, [], e)? {
    Num(r) => {
        about(protocol, kind, [r.num, r.den].concat(r.by), Syntax.Exp.pos(e))?
        Ok(r)
    }
    _ => error(Syntax.Exp.pos(e), "I expected an amount, and `${Syntax.Exp.show(e)}` is not one.")
}

# A promise is judged by what happens to one state, so it can't be about others. What belongs to a
# state can only change a total that the state keeps.
about : Model.Protocol, Model.Kind, List(Poly), Syntax.Pos -> Try({}, Syntax.Error)
about = |protocol, kind, polys, at| {
    kept = Tighten.hypotheses(kind.invariants).join_map(Poly.vars)
    others = protocol.kinds.drop_if(|k| k.name == kind.name)
    named = polys.join_map(Poly.vars).map(|v| v.drop_prefix("final "))
    match named.find_first(|v| others.any(|k| v.starts_with("${Model.variable(k.name)}.") or k.claim.map_ok(|c| "${c}.supply") == Ok(v))) {
        Ok(v) => return error(at, "This promise is about `${Model.variable(kind.name)}`, and `${v}` belongs to another state.")
        Err(_) => {}
    }
    match named.find_first(|v| v.starts_with("total ") and !kept.contains(v) and !is_overall(kind, v)) {
        Ok(v) => error(at, "Nothing keeps track of `${v}`. Say `where` on `${kind.name}` how it relates to its fields.")
        Err(_) => Ok({})
    }
}

# Whether this is a sum over all states of a kind that belong to no other.
is_overall : Model.Kind, Str -> Bool
is_overall = |kind, name| kind.of.is_err() and name.starts_with("total ${Model.variable(kind.name)}.")

# What a rule adds to the sum of `name` over all states of a kind. Each has its own output, and scripts
# don't count one for two. A new state that holds another asset doesn't make up for what this one loses.
added : Model.Kind, Model.Kind, Rule.Rule, Str -> Poly
added = |kind, whose, r, name| {
    of_asset = |assets, key| assets.any(|a| a.name == name and (whose.name != kind.name or a.asset.key == key))
    created = r.payments.join_map(|p| match p.made {
        Ok(c) if c.kind == kind.name => p.lines.keep_if(|l| of_asset(c.assets.keep_if(|a| a.asset.key == l.asset.key), own_asset(kind, name)))
        _ => []
    }).fold(Poly.zero, |sum, l| Poly.plus(sum, l.amount))
    changed = if whose.name == kind.name {
        Poly.minus(ending(kind, r, Poly.named(name)), Poly.named(name))
    } else {
        match r.next {
            Turns(c) if c.kind == kind.name => Rule.becoming(whose, r, c).find_first(|x| x.name == name).map_ok(|x| x.value) ?? Poly.zero
            _ => Poly.zero
        }
    }
    Poly.plus(created, changed)
}

# The key of the asset whose amount has this name.
own_asset : Model.Kind, Str -> Str
own_asset = |kind, name| kind.holds.find_first(|h| Rule.quantity(kind, h.asset) == name).map_ok(|h| h.asset.key) ?? ""

# The numbers of a state that count another asset after a rule than before, with that asset.
recounted : Model.Kind, Rule.Rule -> List(Model.Unit)
recounted = |kind, r| match r.next {
    Turns(c) if r.kind == kind.name and c.kind == kind.name => c.units.drop_if(|u| kind.units.any(|k| k.name == u.name and k.asset.key == u.asset.key))
    _ => []
}

# Amounts of two assets can't be compared. So where a rule makes one of these numbers count another asset,
# the verdict doesn't depend on how much it is.
comparable : Model.Protocol, Model.Kind, Model.Kind, Rule.Rule, List(Str) -> Try({}, Promise.Verdict)
comparable = |protocol, kind, whose, r, names| match recounted(kind, r).find_first(|u| names.contains(u.name)) {
    Ok(u) => Err(match sure(protocol, whose, r, [Model.Fact.AtLeastZero(Poly.of(-1))]) {
        Broken(place, numbers, Ok(rule)) => Recounted("${place}, which can make `${u.name}` count another asset, `${u.asset.key}`", numbers, rule)
        verdict => verdict
    })
    Err(_) => Ok({})
}

positive : Poly -> Model.Fact
positive = |p| Model.Fact.AtLeastZero(Poly.minus(p, Poly.of(1)))

# Whatever happens without the named actions meets a goal about an amount.
steps : Syntax.Protocol, Tighten.Checked, List(Str), Syntax.Exp, Syntax.Pos, (Ratio, Ratio -> Model.Fact) -> Try(Promise.Verdict, Syntax.Error)
steps = |source, checked, excepted, e, at, goal| {
    protocol = checked.protocol
    kind = subject(source, protocol, e, at)?
    before = ratio_of(source, protocol, kind, e)?
    rules = Tighten.without(checked, excepted, kind)?
    own = "${Model.variable(kind.name)}."
    # Once no claims are out, nobody has a share that could be worth less.
    shared = kind.claim.map_ok(|c| [Poly.named("${c}.supply")]) ?? []
    named = [before.num, before.den].join_map(Poly.vars)
    judged = |r, whose, leads| {
        match comparable(protocol, kind, whose, r, named.map(|n| n.drop_prefix("total "))) {
            Err(verdict) => return verdict
            Ok(_) => {}
        }
        after = Ratio.map(before, leads)
        exists = before.by.drop_if(|p| shared.contains(p)).join_map(|p| [positive(p), positive(leads(p))])
        sure(protocol, whose, r, [goal(before, after)].concat([before, after].map(|x| Model.Fact.AtLeastZero(x.den))).concat(exists))
    }
    if named.any(|v| is_overall(kind, v)) {
        if !named.all(|v| is_overall(kind, v) or v.starts_with("param:")) {
            return error(at, "A total over every `${kind.name}` can't be compared with one of them.")
        }
        all = protocol.kinds.map_try(|k| Tighten.without(checked, excepted, k).map_ok(|found| found.map(|r| (k, r))))?.join()
        return Ok(worst(all.map(|(k, r)| judged(r, k, |p| {
            Poly.replace(p, Poly.vars(p).keep_if(|v| is_overall(kind, v)).map(|v| { name: v, value: Poly.plus(Poly.named(v), added(kind, k, r, v.drop_prefix("total "))) }))
        }))))
    }
    alone = rules.map(|r| judged(r, kind, |p| ending(kind, r, p)))
    # A state that belongs to another one ends beside it.
    nothing = |p| Poly.replace(p, Poly.vars(p).keep_if(|v| v.starts_with(own)).map(|name| { name, value: Poly.zero }))
    beside = match protocol.kinds.find_first(|k| Ok(k.name) == kind.of) {
        Ok(whole) => checked.spends.keep_if(|r| r.side == Ok(kind.name) and !r.actions.any(|a| excepted.contains(a))).map(|r| judged(r, whole, nothing))
        Err(_) => []
    }
    Ok(worst(alone.concat(beside)))
}

# True of every new state, and still true after every step that keeps the state.
keeps : Syntax.Protocol, Tighten.Checked, Syntax.Exp, Syntax.Pos -> Try(Promise.Verdict, Syntax.Error)
keeps = |source, { protocol, spends, creates }, e, at| {
    kind = subject(source, protocol, e, at)?
    facts = match Elab.in_promise(source, protocol, kind.name, [], e)? {
        Truth(fs) => fs
        _ => return error(at, "`keeps` needs a condition, such as `pool.asset >= share.supply`.")
    }
    if kind.claim.is_err() {
        return error(at, "Nothing checks a new `${kind.name}`, because it has no claim. A promise about it can't start being true.")
    }
    about(protocol, kind, Tighten.hypotheses(facts), at)?
    new = creates.keep_if(|r| r.kind == kind.name).map(|r| settle(r.name, Tighten.known(protocol, kind, r), facts.map(|f| Model.Fact.map(f, Tighten.none_yet))))
    old = spends.keep_if(|r| r.kind == kind.name and match r.next {
        Stays => Bool.True
        Turns(c) => c.kind == kind.name
        _ => Bool.False
    }).map(|r| {
        hypotheses = Tighten.known(protocol, kind, r).concat(Tighten.hypotheses(facts))
        allowed_by(r, hypotheses, facts.map(|f| Model.Fact.map(f, |p| ending(kind, r, p))))
    })
    Ok(worst(new.concat(old)))
}

action : Tighten.Checked, Str, Syntax.Pos -> Try({ deal : Model.Deal, kind : Model.Kind, rules : List(Rule.Rule) }, Syntax.Error)
action = |{ protocol, spends, .. }, name, at| {
    deal = protocol.deals.find_first(|d| d.action == name) ? |_| { at, message: "There is no action `${name}`." }
    kind = protocol.kinds.find_first(|k| Ok(k.name) == deal.state) ? |_| { at, message: "`${name}` doesn't act on a state." }
    Ok({ deal, kind, rules: spends.keep_if(|r| r.actions.contains(name)) })
}

# A payment is measured at its marked outputs. The rest is a separate output, after all moves
# and without the claims and seals that end with the state.
pays : Syntax.Protocol, Tighten.Checked, Str, Syntax.Exp, Syntax.Amount, Try(Syntax.Pick, [Once]), Syntax.Pos -> Try(Promise.Verdict, Syntax.Error)
pays = |source, checked, name, who, due, each, at| {
    { deal, kind, rules } = action(checked, name, at)?
    { to, asset, amount, list } = Elab.payment(source, checked.protocol, kind, who, due, each, at)?
    about(checked.protocol, kind, [amount.num, amount.den].concat(amount.by), at)?
    whom = Syntax.Exp.show(who)
    match list {
        Ok(everyone) => return Ok(worst(rules.map(|r| pays_each(checked.protocol, kind, r, { list: everyone, to, asset, amount, whom }))))
        Err(_) => {}
    }
    approver = Elab.approver(source, checked.protocol, kind.name, who)?
    unpaid = if deal.facts.contains(Approved(approver)) {
        "which `${whom}` approves, so the script does not check what `${whom}` gets"
    } else {
        "which need not pay `${whom}` any `${asset.key}`"
    }
    afterwards = [amount.num, amount.den].join_map(Poly.vars).keep_if(|v| v.starts_with("final ")).map(|v| v.drop_prefix("final "))
    judged = rules.map(|r| {
        match comparable(checked.protocol, kind, kind, r, afterwards) {
            Err(verdict) => return verdict
            Ok(_) => {}
        }
        paid = r.payments.keep_if(|p| p.made.is_err() and p.to == to).join_map(|p| p.lines)
        # The ledger's value comparison also rejects a negative remainder.
        finals = Rule.finals(kind, r)
        left = match r.next {
            Ends(Ok(_)) => kind.holds.map(|h| {
                held = Poly.named(Rule.quantity(kind, h.asset))
                { asset: h.asset, amount: Poly.replace(held, finals) }
            })
            _ => []
        }
        rest = match r.next {
            Ends(Ok(address)) if address == to => left
            _ => []
        }
        got = paid.concat(rest).keep_if(|l| l.asset == asset).fold(Poly.zero, |sum, l| Poly.plus(sum, l.amount))
        promised = Ratio.map(amount, |p| Poly.replace(p, Poly.vars(p).keep_if(|v| v.starts_with("final ")).map(|v| {
            { name: v, value: ending(kind, r, Poly.named(v.drop_prefix("final "))) }
        })))
        enough = Model.Fact.AtLeastZero(Ratio.excess(Ratio.of(got), promised))
        goals = promised.by.map(positive).append(enough)
        possible = { ..r, facts: r.facts.concat(left.map(|l| Model.Fact.AtLeastZero(l.amount))) }
        verdict = sure(checked.protocol, kind, possible, goals)
        match verdict {
            Broken(place, numbers, rule) if got.is_zero() => Broken("${place}, ${unpaid}", numbers, rule)
            _ => verdict
        }
    })
    Ok(worst(judged))
}

# What a list holds is only known from the check that a new state goes through.
pays_each : Model.Protocol, Model.Kind, Rule.Rule, { list : Expr, to : Expr, asset : Model.Asset, amount : Ratio, whom : Str } -> Promise.Verdict
pays_each = |protocol, kind, r, due| {
    about_each = |facts, paid| facts.join_map(|f| match f {
        Every(x) if x.list == due.list and x.paid == paid => x.facts
        _ => []
    })
    got = about_each(r.facts, Ok({ to: due.to, asset: due.asset }))
    if got.is_empty() {
        return Broken("${r.name}, which need not pay each `${due.whom}` any `${due.asset.key}`", [], Err(NoRule))
    }
    values = about_each(kind.shape.concat(kind.well_formed ?? []), Err(Unpaid))
    goals = due.amount.by.map(positive).append(Model.Fact.AtLeastZero(Ratio.excess(Ratio.named("each paid"), due.amount)))
    conditional(protocol, kind, allowed_by(r, Tighten.known(protocol, kind, r).concat(Tighten.hypotheses(got.concat(values))), goals))
}

never_both : Tighten.Checked, Str, Str, Syntax.Pos -> Try(Promise.Verdict, Syntax.Error)
never_both = |checked, a, b, at| {
    protocol = checked.protocol
    x = action(checked, a, at)?
    y = action(checked, b, at)?
    # Two transactions about the same states each have their own numbers, but their intervals overlap.
    states = protocol.kinds.map(|k| "${Model.variable(k.name)}.").concat(protocol.param_reads.map(|p| p.name)).append("total ")
    claims = protocol.kinds.join_map(|k| k.claim.map_ok(|c| ["${c}.supply"]) ?? [])
    others = |p| Poly.replace(p, Poly.vars(p).drop_if(|v| claims.contains(v) or states.any(|s| v.starts_with(s))).map(|v| { name: v, value: Poly.named("other ${v}") }))
    starts_before = |from, until| Poly.minus(Poly.minus(Poly.named(until), Poly.named(from)), Poly.of(1))
    together = [starts_before("now.from", "other now.until"), starts_before("other now.from", "now.until")]
    Ok(worst(x.rules.join_map(|r| y.rules.map(|s| {
        hypotheses = Tighten.known(protocol, x.kind, r).concat(Tighten.known(protocol, y.kind, s).map(others)).concat(together)
        doubted = Tighten.certain(protocol, x.kind, r).known.concat(Tighten.certain(protocol, y.kind, s).known.map(others)).concat(together)
        goal = [Model.Fact.AtLeastZero(Poly.of(-1))]
        if r.name == s.name {
            Broken(r.name, [], Err(NoRule))
        } else {
            place = "${r.name}, ${s.name}"
            match settle(place, doubted, goal) {
                Proved => Proved
                _ => conditional(protocol, if Tighten.is_checked(x.kind) { y.kind } else { x.kind }, settle(place, hypotheses, goal))
            }
        }
    }))))
}

# ---- promises that someone can act ----

# A person who uses one action alone, with amounts rounded as the source says, meets every check
# of the script. What is left to them is their own approval and to act within the action's own time
# window, which can't be empty.
can : Syntax.Protocol, Tighten.Checked, Syntax.Exp, Str, List(Syntax.Exp), List(Syntax.Exp), Syntax.Pos -> Try(Promise.Verdict, Syntax.Error)
can = |source, checked, who, name, args, conditions, at| {
    protocol = checked.protocol
    { deal, kind, rules } = action(checked, name, at)?
    if args.len() != deal.params.len() {
        return error(at, "`${name}` takes ${deal.params.len().to_str()} arguments.")
    }
    given = List.map2(args, deal.params, |x, p| (Syntax.Exp.show(x), p))
    stated = conditions.map_try(|c| match Elab.in_promise(source, protocol, kind.name, given, c)? {
        Truth(fs) => Ok(fs)
        _ => error(Syntax.Exp.pos(c), "I expected a condition, and `${Syntax.Exp.show(c)}` is not one.")
    })?.join()
    asked = deal.facts.join_map(|f| match f {
        Approved(x) => [x]
        _ => []
    })
    allowed = if Syntax.Exp.show(who) == "anyone" {
        []
    } else {
        [Elab.approver(source, protocol, kind.name, who)?]
    }
    # A group whose members the state names may be too small.
    is_open = asked.any(|x| match x {
        OutOf(_, list, _) => Expr.free(list).any(|n| !n.starts_with("param:"))
        _ => Bool.False
    })
    judged = |verdict| match verdict {
        Proved if is_open => if_well_formed(protocol, kind)
        _ => conditional(protocol, kind, verdict)
    }
    missing = asked.drop_if(|x| allowed.contains(x))
    if !missing.is_empty() {
        names = protocol.names.concat(deal.names)
        return Ok(Broken("${name} also needs the approval of ${missing.map(|x| Model.Approval.to_str(x, names))->Str.join_with(" and ")}", [], Err(NoRule)))
    }
    if !deal.given.is_empty() {
        return Ok(Broken("${name} also needs a statement from outside", [], Err(NoRule)))
    }
    if !deal.choices.is_empty() {
        return Ok(Broken("${name} needs a choice from a list that could be empty", [], Err(NoRule)))
    }
    # The exact amounts a wallet computes for one use.
    used = amounts(deal, |p| Rule.among(protocol.deals, [deal], p))
    amounts_given = deal.params.map(|p| Poly.minus(Poly.named(p), Poly.of(1)))
    supply = kind.claim.map_ok(|c| Poly.named("${c}.supply")) ?? Poly.zero
    returned = used.nets.find_first(|n| Ok(n.key) == kind.claim).map_ok(|n| n.amount) ?? Poly.zero
    # Nobody can return more claims than exist.
    left = Poly.minus(supply, returned)
    window = Tighten.hypotheses(Rule.throughout(deal, deal.window)?).map(|p| Rule.among(protocol.deals, [deal], p))
    (opens, shuts) = (window.keep_if(|p| Poly.mentions(p, "now.from")), window.keep_if(|p| Poly.mentions(p, "now.until")))
    length = Poly.minus(Poly.minus(Poly.named("now.until"), Poly.named("now.from")), Poly.of(1))
    # What is left of the window when nothing depends on the interval any more.
    room = opens.join_map(|a| shuts.map(|b| Model.Fact.AtLeastZero(Poly.plus(Poly.plus(a, b), length))))
    allows = |r, claims| {
        # Nobody else takes part.
        others = r.actions.drop_if(|a| a == name)
        chosen = r.hints.keep_if(|h| others.any(|a| h.starts_with("${a}.") or h.starts_with("${a}#")))
        untouched = r.changes.map(|c| c.asset.key).drop_if(|key| used.nets.any(|n| n.key == key)).map(Rule.net)
        absent = chosen.concat(untouched).map(|x| { name: x, value: Poly.zero })
        concrete = |p| Poly.replace(p, used.nets.map(|n| { name: Rule.net(n.key), value: n.amount }).concat(used.paid).concat(absent))
        after = Rule.finals(kind, r).map(|x| {
            whole = used.nets.find_first(|n| kind.holds.any(|h| h.asset.key == n.key and Rule.quantity(kind, h.asset) == x.name))
            change = whole.map_ok(|n| n.amount) ?? (if Ok(x.name) == kind.claim.map_ok(|c| "${c}.supply") { Poly.negate(returned) } else { Poly.zero })
            { name: x.name, value: stored(deal, x.name) ?? Poly.plus(Poly.named(x.name), change) }
        })
        settled = |p| concrete(Poly.replace(p, after.map(|x| { ..x, name: "final ${x.name}" })))
        known = Tighten.known(protocol, kind, { ..r, facts: kind.genuine })
        conditions_met = known.concat(Tighten.hypotheses(stated)).concat(amounts_given).concat(claims)
        # A transition that issues claims must also pass the new state's minting policy.
        mint = checked.creates.keep_if(|m| m.actions.contains(name)).join_map(|m| match r.next {
            Turns(c) => {
                values = Rule.becoming(kind, r, c)
                m.facts.map(|f| Model.Fact.map(f, |p| Poly.replace(p, values)))
            }
            _ => m.facts
        })
        checks = r.facts.concat(mint).map(|f| Model.Fact.map(f, settled)).drop_if(|f| match f {
            # Whoever acts gives values that make sense.
            Approved(_) | Real(_, _) | Every(_) | Different(_, _) => Bool.True
            # Seals prove that the states are genuine, but a state can't end before all have returned.
            IsZero(p) => Poly.vars(p).any(|v| v.contains(".seal of ") and !v.starts_with("${Model.variable(kind.name)}."))
            _ => Bool.False
        })
        # A state can't hold less than nothing, nor can a person get less than nothing as its rest.
        holds = match r.next {
            Stays | Turns(_) | Ends(Ok(_)) => after.map(|x| Model.Fact.AtLeastZero(x.value))
            _ => []
        }
        worst(used.rounding.join_map(|rounding| {
            met = conditions_met.concat(rounding)
            [settle(r.name, met, room), settle(r.name, met.concat(window), checks.concat(holds))]
        }))
    }
    (closes, stays) = (rules.keep_if(Rule.is_closing), rules.drop_if(Rule.is_closing))
    if returned.is_zero() or closes.is_empty() {
        return Ok(judged(worst(stays.map(|r| allows(r, [left])))))
    }
    # Where returning the last claims needs a rule of its own, both together must cover everyone.
    match worst(stays.map(|r| allows(r, [left]))) {
        Proved => Ok(judged(Proved))
        _ => Ok(judged(worst(stays.map(|r| allows(r, [Poly.minus(left, Poly.of(1))])).concat(closes.map(|r| allows(r, [left, Poly.negate(left)]))))))
    }
}

# The value that an action gives to a number in the datum of its state.
stored : Model.Deal, Str -> Try(Poly, [Kept])
stored = |deal, name| match deal.next {
    Become(c) => c.slots.fold(Err(Kept), |found, s| match s {
        Computed(n, value) if n == name => Ok(value)
        _ => found
    })
    _ => Err(Kept)
}

Used : {
    nets : List({ key : Str, amount : Poly }),
    paid : List({ name : Str, value : Poly }),
    # What rounding says about the quotients, for each choice of the ends that decide them.
    rounding : List(List(Poly)),
}

# `once` says what a polynomial is when nobody else takes part.
amounts : Model.Deal, (Poly -> Poly) -> Used
amounts = |deal, once| {
    # A wallet gives the least that is fair, or takes the most: one unit less, or more, is not fair at
    # one end of the interval.
    quotient = |name, exact, round, incoming| if round == Exact {
        { amount: exact.num, ways: [[]] }
    } else {
        q = Poly.named(name)
        fair = Rule.fair(q, exact, round, incoming)
        spare = Poly.minus(Poly.minus(exact.den, Poly.of(1)), fair)
        ends = Rule.ends(fair)
        { amount: q, ways: ends.map(|end| ends.map(|e| Rule.at_end(fair, e)).append(Rule.at_end(spare, end))) }
    }
    var $nets = []
    var $rounding = [[]]
    var $i = 0.U64
    for m in deal.moves {
        got = quotient(Rule.moved(deal.action, $i), Ratio.map(m.amount, once), m.round, m.into)
        signed = if m.into { got.amount } else { Poly.negate(got.amount) }
        $nets = match $nets.find_first_index(|n| n.key == m.asset.key) {
            Ok(k) => $nets.update(k, |n| { ..n, amount: Poly.plus(n.amount, signed) }) ?? $nets
            Err(_) => $nets.append({ key: m.asset.key, amount: signed })
        }
        $rounding = $rounding.join_map(|known| got.ways.map(|way| known.concat(way)))
        $i = $i + 1
    }
    var $paid = []
    var $receivers = []
    var $j = 0.U64
    for p in deal.payments {
        got = quotient(Rule.owed($j), Ratio.map(p.amount, once), p.round, Bool.True)
        # A new state gets all it holds in one output, and a person one for each asset.
        receiver = (p.to, if p.made.is_ok() { "" } else { p.asset.key })
        if !$receivers.contains(receiver) {
            $receivers = $receivers.append(receiver)
        }
        k = $receivers.find_first_index(|x| x == receiver) ?? 0
        name = Rule.paid(k, p.asset)
        $paid = match $paid.find_first_index(|q| q.name == name) {
            Ok(j) => $paid.update(j, |q| { ..q, value: Poly.plus(q.value, got.amount) }) ?? $paid
            Err(_) => $paid.append({ name, value: got.amount })
        }
        $rounding = $rounding.join_map(|known| got.ways.map(|way| known.concat(way)))
        $j = $j + 1
    }
    { nets: $nets, paid: $paid, rounding: $rounding }
}

# Someone who pays a price that changes with time gives enough at both ends of the interval, whether time
# divides it or its direction depends on the state.
expect {
    can_buy = |condition, price| {
        source = "protocol P\n\nstate Lot(seller: Party, high: Int, up: Int, down: Int, start: Time) staked by seller, where ${condition}\n\nbuy by anyone, after start\n  anywhere -> seller : ${price} ada, rounding for seller\n  lot -> anywhere : rest\n\npromise open: anyone can buy\n"
        syntax = Parser.parse(source)?
        Promise.judge(syntax, Tighten.checked(Elab.protocol(syntax)?)?).map_ok(|all| all.map(|p| p.verdict))
    }
    proved = |verdicts| match verdicts {
        Ok([ProvedFor("Lot")]) => Bool.True
        _ => Bool.False
    }
    proved(can_buy("high >= 1", "high / (1 + time since start)"))
        and proved(can_buy("up >= down", "high + (up - down) * time since start"))
            and !proved(can_buy("down >= up", "high + (up - down) * time since start"))
}

# What divides by the claims that are left needs some to be, even if nobody else can use the state then.
expect {
    source = "protocol P(a: Asset)\n\nstate Pool holds a\nclaim lp of Pool\n\nopen(x, n) by anyone\n  anywhere -> new pool : x a\n  pool -> anywhere : n lp\n\ntake(n) by anyone\n  anywhere -> pool : n lp\n  pool -> anywhere : n / (lp.supply - total take.n) a, rounding for pool\n\npromise some: keeps lp.supply >= 1\n"
    judged = || {
        syntax = Parser.parse(source)?
        Promise.judge(syntax, Tighten.checked(Elab.protocol(syntax)?)?).map_ok(|all| all.map(|p| p.verdict))
    }
    match judged() {
        Ok([Proved]) => Bool.True
        _ => Bool.False
    }
}

# What a state says about its data is checked on new data, and holds as long as nobody changes it.
expect {
    source = "protocol P(good: Bytes)\n\nstate Old(coin: Asset) holds coin\n\nstate Box(token: Asset) holds token, where token.policy == good\n\nturn by anyone\n  old becomes box(coin)\n\nput(n) by anyone\n  anywhere -> box : n token\n\nswap(other: Asset) by anyone\n  box becomes box(token: other)\n\npromise open: anyone can put(n)\n"
    judged = || {
        syntax = Parser.parse(source)?
        checked = Tighten.checked(Elab.protocol(syntax)?)?
        asked = checked.spends.map(|r| (r.name, r.facts.keep_if(|f| match f {
            SameData(_, _) => Bool.True
            _ => Bool.False
        }).map(|f| Model.Fact.to_str(f, checked.protocol.names))))
        Promise.judge(syntax, checked).map_ok(|all| (asked, all.map(|p| p.verdict)))
    }
    match judged() {
        Ok((asked, [ProvedFor("Box")])) => asked == [("turn", ["old.coin.policy == good"]), ("put", []), ("swap", ["a computed value == good"])]
        _ => Bool.False
    }
}
