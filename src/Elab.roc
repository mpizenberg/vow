# Gives each declaration of a protocol its meaning.

import Data
import Expr
import Int
import Model
import Poly
import Prim
import Ratio
import Rule
import Syntax
import Unique

Elab :: [].{
    protocol : Syntax.Protocol -> Try(Model.Protocol, Syntax.Error)
    protocol = |source| {
        named = |list| list.map(|x| (x.name, x.at))
        values = named(source.params).concat(source.states.map(|s| (Model.variable(s.name), s.at))).concat(named(source.lets)).concat(named(source.claims))
        # Each list is a set of names that can be used in the same place.
        spaces = [
            named(source.types).concat(named(source.states)),
            values,
            named(source.actions),
            named(source.promises),
        ].concat(source.states.map(|s| named(s.fields)))
        # A person with such a name would look checked, and not be.
        unchecked = ["anyone", "anywhere"]
        for names in spaces {
            for (name, at) in names {
                if names.count_if(|(n, _)| n == name) > 1 {
                    return error(at, "`${name}` is declared twice.")
                }
                if unchecked.contains(name) {
                    return error(at, "`${name}` already means something else here.")
                }
            }
        }
        # A name means the same everywhere in an action.
        taken = unchecked.concat(values.concat(named(source.actions)).map(|(n, _)| n))
        for a in source.actions {
            for (name, at) in locals(a) {
                if taken.contains(name) or locals(a).count_if(|(n, _)| n == name) > 1 {
                    return error(at, "`${name}` already means something else here.")
                }
            }
        }
        for a in source.actions {
            if source.states.any(|s| Model.variable(s.name) == a.name) {
                return error(a.at, "`${a.name}` is already a state.")
            }
        }
        for c in source.claims {
            if source.claims.count_if(|x| x.of == c.of) > 1 {
                return error(c.at, "`${c.of}` can only have one claim.")
            }
        }
        unknown = |name| !source.states.any(|s| s.name == name)
        for c in source.claims.keep_if(|c| unknown(c.of)) {
            return error(c.at, "There is no state called `${c.of}`.")
        }
        has_claim = |name| source.claims.any(|c| c.of == name)
        for s in source.states {
            match s.of {
                Ok(whole) if unknown(whole) => return error(s.at, "There is no state called `${whole}`.")
                Ok(whole) if !has_claim(whole) => return error(s.at, "`${s.name}` can only belong to a state that has a claim, and `${whole}` has none.")
                Ok(_) if has_claim(s.name) or source.states.any(|x| x.of == Ok(s.name)) => return error(s.at, "`${s.name}` belongs to another state, so it can't have claims or states of its own.")
                _ => {}
            }
        }
        params = decode_all(source, source.params, |k| Expr.Free("param:${k.to_str()}"), "")?
        nameless = { source, names: params.names, shared: params.names, ids: [], kind: Err(NoState), transition: Bool.False, approver: "anywhere" }
        base = { ..nameless, ids: source.claims.map_try(|c| called(nameless, c))?.join() }
        types = param_types(source, params)?
        stated = source.rules.map_try(|e| {
            facts = condition(nameless, e)?
            free = facts.join_map(Model.Fact.vars).drop_if(|v| params.reads.any(|r| r.name == v)).concat(facts.join_map(data_of).join_map(Expr.free).drop_if(is_param))
            if free.is_empty() { Ok({ says: "`${Syntax.Exp.show(e)}`", about: Syntax.Exp.names(e), facts }) } else { error(Syntax.Exp.pos(e), "The conditions of a protocol can only be about its parameters.") }
        })?
        apart = |f| match f {
            Different(a, b) => [a.policy, a.name, b.policy, b.name].join_map(Expr.free).all(is_param)
            _ => Bool.False
        }
        bare_kinds = source.states.map_try(|s| kind(base, s))?
        bare_deals = source.actions.map_try(|a| deal(base, bare_kinds, a))?
        differ = Unique.of(bare_kinds.join_map(|k| k.shape).concat(bare_deals.join_map(|d| d.facts)).keep_if(apart))
        rules = stated.concat(differ.join_map(|f| match f {
            Different(a, b) => [{ says: "`${a.key}` is not `${b.key}`", about: [a.key, b.key].map(root), facts: [f] }]
            _ => []
        })).concat(claim_names(base)?).concat(large_enough(params, bare_deals))
        kinds = bare_kinds.map(|k| { ..k, shape: k.shape.drop_if(apart) })
        undivided = bare_deals.map(|d| { ..d, facts: d.facts.drop_if(apart) })
        deals = undivided.map(|d| divided(d, undivided, kinds, types.concat(rules).join_map(|c| c.facts)))
        for d in deals {
            known = deals.keep_if(|x| x.state == d.state).join_map(|x| x.params)
            match Rule.mentioned(d).find_first(|v| v.starts_with("total ") and !known.contains(v.drop_prefix("total "))) {
                Ok(v) => return error(d.at, "`${d.action}` needs `${v}`, but it only sees the actions on its own state. A state can keep a total in a field.")
                Err(_) => {}
            }
        }
        fields = source.states.map_try(|s| state_fields(source, s).map_ok(|d| data_in("${Model.variable(s.name)}.", d.names)))?
        claims = source.claims.join_map(|c| data_in("", [(c.name, Model.Val.AssetOf(claim_asset(base, c.name, c.of)))]))
        names = data_in("", params.names).concat(fields.join()).concat(claims)
        Ok({ name: source.name, params: source.params, param_slots: params.slots, param_reads: params.reads, param_types: types, param_rules: rules, names, kinds, deals })
    }

    ## The kind of state that a promise talks about: the first one it names, by itself, by its
    ## claim or in a definition.
    subject : Syntax.Protocol, Model.Protocol, Syntax.Exp -> Try(Model.Kind, [NoSubject])
    subject = |source, p, e| {
        named = Syntax.Exp.names(e)
        match p.kinds.find_first(|k| named.any(|n| n == Model.variable(k.name) or Ok(n) == k.claim)) {
            Ok(k) => Ok(k)
            Err(_) => source.lets.keep_if(|l| named.contains(l.name)).fold(Err(NoSubject), |found, l| if found.is_ok() { found } else { Elab.subject(source, p, l.body) })
        }
    }

    ## The meaning of an expression in a promise about a kind of state. `given` names the
    ## parameters of an action.
    in_promise : Syntax.Protocol, Model.Protocol, Str, List((Str, Str)), Syntax.Exp -> Try(Model.Val, Syntax.Error)
    in_promise = |source, p, kind_name, given, e| eval(promise_scope(source, p, kind_name, given)?, e)

    ## `list` has all those that get a payment each.
    payment : Syntax.Protocol, Model.Protocol, Model.Kind, Syntax.Exp, Syntax.Amount, Try(Syntax.Pick, [Once]), Syntax.Pos -> Try({ to : Expr, asset : Model.Asset, amount : Ratio, list : Try(Expr, [Once]) }, Syntax.Error)
    payment = |source, p, k, who, due, each, at| {
        whole = promise_scope(source, p, k.name, [])?
        (list, scope) = match each {
            Ok(pick) => {
                found = each_in(whole, pick, at)?
                (Ok(found.list), found.scope)
            }
            Err(_) => (Err(Once), whole)
        }
        to = match eval(scope, who)? {
            Party(address) => address
            _ => return error(Syntax.Exp.pos(who), "A payment promise needs a Party with an address.")
        }
        (asset, amount) = money({ ..scope, transition: Bool.True }, due, at)?
        claim_of(source, asset, [k.name], at)?
        own = "${Model.variable(k.name)}."
        known = |v| v.starts_with(own) or v.starts_with("param:") or v == "hash:${k.name}" or (v == "item" and list.is_ok())
        if ![to, asset.policy, asset.name].join_map(Expr.free).all(known) {
            return error(at, "The recipient and asset must be known to `${k.name}`.")
        }
        Ok({ to, asset, amount, list })
    }

    ## Who a promise says can act.
    approver : Syntax.Protocol, Model.Protocol, Str, Syntax.Exp -> Try(Model.Approval, Syntax.Error)
    approver = |source, p, kind_name, e| approval(promise_scope(source, p, kind_name, [])?, e)
}

Scope : {
    source : Syntax.Protocol,
    names : List((Str, Model.Val)),
    # Those that a definition for the whole protocol can use.
    shared : List((Str, Model.Val)),
    # What the claims of states are called, where it isn't the identity in the datum.
    ids : List((Str, Expr)),
    kind : Try(Str, [NoState]),
    # Whether both sides of the transaction are in scope.
    transition : Bool,
    # Whose approval an action needs, if only one. What moves between them and a state isn't checked, as with
    # `anywhere`.
    approver : Str,
}

error : Syntax.Pos, Str -> Try(_, Syntax.Error)
error = |at, message| Err({ at, message })

promise_scope : Syntax.Protocol, Model.Protocol, Str, List((Str, Str)) -> Try(Scope, Syntax.Error)
promise_scope = |source, p, kind_name, given| {
    params = decode_all(source, source.params, |k| Expr.Free("param:${k.to_str()}"), "")?
    states = p.kinds.map(|k| (Model.variable(k.name), Model.Val.StateOf(k.name)))
    own = match source.states.find_first(|s| s.name == kind_name) {
        Ok(s) => state_fields(source, s)?.names
        Err(_) => []
    }
    arguments = given.map(|(n, quantity)| (n, Model.Val.Num(Ratio.named(quantity))))
    shared = own.concat(states).concat(params.names)
    Ok({ source, names: arguments.concat(shared), shared, ids: p.kinds.map(|k| (k.name, k.id)), kind: Ok(kind_name), transition: Bool.False, approver: "anywhere" })
}

# ---- storage ----

# `facts` is what the types say about the numbers, and `slots` names what the data of each slot is.
Decoded : { names : List((Str, Model.Val)), reads : List(Model.Read), facts : List(Model.Fact), slots : List(Str) }

decode_all : Syntax.Protocol, List(Syntax.Param), (U64 -> Expr), Str -> Try(Decoded, Syntax.Error)
decode_all = |source, fields, slot, prefix| {
    var $names = []
    var $reads = []
    var $facts = []
    var $slots = []
    for f in fields {
        start = $slots.len()
        d = decode(source, f.type, |k| slot(start + k), prefix.concat(f.name), f.at)?
        $names = $names.append((f.name, d.val))
        $reads = $reads.concat(d.reads)
        $facts = $facts.concat(d.facts)
        $slots = $slots.concat(d.slots)
    }
    Ok({ names: $names, reads: $reads, facts: $facts, slots: $slots })
}

decode : Syntax.Protocol, Syntax.Type, (U64 -> Expr), Str, Syntax.Pos -> Try({ val : Model.Val, reads : List(Model.Read), facts : List(Model.Fact), slots : List(Str) }, Syntax.Error)
decode = |source, type, slot, path, at| {
    int = |k, name| { name, expr: Expr.as_int(slot(k)) }
    asset = { key: path, policy: Expr.as_bytes(slot(0)), name: Expr.as_bytes(slot(1)) }
    inner = |suffix| { ..asset, key: "${path}.${suffix}" }
    one = |val| Ok({ val, reads: [], facts: [], slots: [path] })
    named = |suffixes| suffixes.map(|suffix| "${path}.${suffix}")
    positive = |name| Model.Fact.AtLeastZero(Poly.minus(Poly.named(name), Poly.of(1)))
    match type {
        ListOf(item) => one(Model.Val.Items(Expr.as_list(slot(0)), item))
        Named("Int") | Named("Time") | Named("Duration") => Ok({ val: Model.Val.Num(Ratio.named(path)), reads: [int(0, path)], facts: [], slots: [path] })
        Named("Party") => one(Model.Val.Party(slot(0)))
        Named("Owner") => one(Model.Val.Owner(slot(0)))
        Named("Key") => one(Model.Val.Key(slot(0)))
        Named("Bytes") => one(Model.Val.Raw(slot(0)))
        Named("Stealth") => Ok({ val: Model.Val.Stealth(slot(0), slot(1)), reads: [], facts: [], slots: named(["g", "u"]) })
        Named("Asset") => Ok({ val: Model.Val.AssetOf(asset), reads: [], facts: [], slots: named(["policy", "name"]) })
        Named("Money") => {
            amount = "${path}.amount"
            Ok({ val: Model.Val.Money(inner("asset"), Ratio.named(amount)), reads: [int(2, amount)], facts: [], slots: named(["asset.policy", "asset.name", "amount"]) })
        }
        Named("Price") => {
            price = Ratio.over(Ratio.named("${path}.num"), Ratio.named("${path}.den"))
            Ok({ val: Model.Val.Price(inner("asset"), price), reads: [int(2, "${path}.num"), int(3, "${path}.den")], facts: [positive("${path}.den")], slots: named(["asset.policy", "asset.name", "num", "den"]) })
        }
        Named("Fraction") | Named("Ratio") => {
            part = Ratio.over(Ratio.named("${path}.num"), Ratio.named("${path}.den"))
            whole = Model.Fact.AtLeastZero(Poly.minus(Poly.named("${path}.den"), Poly.named("${path}.num")))
            facts = [positive("${path}.den")].concat(if type == Named("Fraction") { [whole] } else { [] })
            Ok({ val: Model.Val.Num(part), reads: [int(0, "${path}.num"), int(1, "${path}.den")], facts, slots: named(["num", "den"]) })
        }
        Named(name) => match source.types.find_first(|t| t.name == name) {
            Ok(record) => {
                d = decode_all(source, record.fields, slot, "${path}.")?
                Ok({ val: Model.Val.Group(d.names), reads: d.reads, facts: d.facts, slots: d.slots })
            }
            Err(_) => error(at, "I don't know the type `${name}`.")
        }
    }
}

# An element of a list. Those that take several slots are lists of them.
element : Syntax.Protocol, Syntax.Type, Expr, Str, Syntax.Pos -> Try({ val : Model.Val, reads : List(Model.Read), facts : List(Model.Fact), slots : List(Str) }, Syntax.Error)
element = |source, type, data, path, at| decode(source, type, |k| if Syntax.Type.is_plain(type) { data } else { Expr.Item(Expr.as_list(data), k) }, path, at)

# The list that `each p in payouts` goes through, and a scope in which `p` is any element of it.
each_in : Scope, Syntax.Pick, Syntax.Pos -> Try({ list : Expr, reads : List(Model.Read), scope : Scope }, Syntax.Error)
each_in = |scope, pick, at| match eval(scope, pick.from)? {
    Items(list, type) => {
        d = element(scope.source, type, Expr.Free("item"), "each", at)?
        Ok({ list, reads: d.reads.concat(data_in("", [("each", d.val)])), scope: { ..scope, names: [(pick.name, d.val)].concat(scope.names) } })
    }
    _ => error(at, "`${Syntax.Exp.show(pick.from)}` is not a list.")
}

# The slots that store a value of a type. `path` names it the way `decode` does.
encode : Syntax.Protocol, Syntax.Type, Str, Model.Val, Syntax.Pos -> Try(List(Model.Slot), Syntax.Error)
encode = |source, type, path, v, at| {
    of_asset = |a| [Stored(Expr.from_bytes(a.policy)), Stored(Expr.from_bytes(a.name))]
    match (type, v) {
        (Named("Int"), Num(r)) | (Named("Time"), Num(r)) | (Named("Duration"), Num(r)) => {
            if r.is_whole() { Ok([Computed(path, r.num)]) } else { error(at, "`${path}` may not be a whole number. Take it as a parameter, and `require` how it is rounded.") }
        }
        (Named("Fraction"), Num(r)) | (Named("Ratio"), Num(r)) => Ok([Computed("${path}.num", r.num), Computed("${path}.den", r.den)])
        (Named("Party"), Party(e)) | (Named("Owner"), Owner(e)) | (Named("Key"), Key(e)) | (Named("Bytes"), Raw(e)) => Ok([Stored(e)])
        (Named("Stealth"), Stealth(g, u)) => Ok([Stored(g), Stored(u)])
        (ListOf(_), Items(e, _)) => Ok([Stored(Expr.Call(Prim.list_data, [e]))])
        (Named("Asset"), AssetOf(a)) => Ok(of_asset(a))
        (Named("Money"), Money(a, amount)) if amount.is_whole() => Ok(of_asset(a).append(Computed("${path}.amount", amount.num)))
        (Named("Price"), Price(a, r)) => Ok(of_asset(a).concat([Computed("${path}.num", r.num), Computed("${path}.den", r.den)]))
        (Named(name), Group(values)) => match source.types.find_first(|t| t.name == name) {
            Ok(record) if record.fields.map(|f| f.name) == values.map(|(n, _)| n) => {
                List.map2(record.fields, values, |f, (_, x)| (f, x)).map_try(|(f, x)| encode(source, f.type, "${path}.${f.name}", x, at)).map_ok(List.join)
            }
            _ => error(at, "`${path}` should be a `${name}`.")
        }
        _ => error(at, "`${path}` should be a `${Syntax.Type.to_str(type)}`.")
    }
}

# The fields of a state being read. With a claim, the first slot of its datum is the identity that
# names its tokens. The owner that a state is staked by is part of its address, not of its datum.
state_fields : Syntax.Protocol, Syntax.State -> Try(Decoded, Syntax.Error)
state_fields = |source, s| {
    own = Model.variable(s.name)
    fields_of(source, s, |i| Expr.Item(Expr.Free("${own}.slots"), i), Model.staker(Model.staking_of(own)), "${own}.")
}

# The same, wherever its datum and the owner in its address are.
fields_of : Syntax.Protocol, Syntax.State, (U64 -> Expr), Expr, Str -> Try(Decoded, Syntax.Error)
fields_of = |source, s, slot, owner, prefix| {
    offset = head(source, s).len()
    d = decode_all(source, s.fields.drop_if(|f| is_owner(s, f)), |i| slot(i + offset), prefix)?
    owners = s.fields.keep_if(|f| is_owner(s, f)).map(|f| (f.name, Model.Val.Owner(owner)))
    Ok({ ..d, names: owners.concat(d.names) })
}

# A state with claims starts with its identity, and one that belongs to another with that one's, which
# others share, unless the claims have a name of their own.
head : Syntax.Protocol, Syntax.State -> List(Model.Head)
head = |source, s| {
    own = Model.variable(s.name)
    claim = source.claims.find_first(|c| c.of == s.of ?? s.name)
    has_claim = s.of.is_err() and claim.is_ok()
    # Whether an action leaves such a state where there was one before.
    succeeds = source.actions.any(|a| {
        turned = a.body.join_map(|line| match line.what {
            Becomes(from, to, _) => [(from, to)]
            _ => []
        })
        ends = a.body.any(|line| match line.what {
            Flow({ from: Party(e), amount: Rest, .. }) => Syntax.Exp.show(e) == own
            _ => Bool.False
        })
        turned.any(|(_, to)| to == own) or (!ends and !turned.any(|(from, _)| from == own) and mentioned([s.name], a) == [s.name])
    })
    identity = match claim {
        Ok({ called: Err(Hashed), .. }) => [Identity]
        _ => []
    }
    if succeeds and !has_claim { identity.append(Tag) } else { identity }
}

is_owner : Syntax.State, Syntax.Param -> Bool
is_owner = |s, f| s.staked == By(f.name) and match f.type {
    Named("Owner") => Bool.True
    _ => Bool.False
}

# ---- states ----

kind : Scope, Syntax.State -> Try(Model.Kind, Syntax.Error)
kind = |base, s| {
    own = Model.variable(s.name)
    claim = base.source.claims.find_first(|c| c.of == s.name).map_ok(|c| c.name).map_err(|_| NoClaim)
    d = state_fields(base.source, s)?
    scope = { ..base, names: d.names.concat(base.names) }
    holds = held_assets(scope, s)?
    for h in holds {
        if Ok(h.asset.key) == claim {
            return error(s.at, "`${h.asset.key}` is already the claim of `${s.name}`. Leave it out of `holds`.")
        }
        claim_of(base.source, h.asset, [], s.at)?
        if holds.count_if(|x| x.asset.key == h.asset.key) > 1 {
            return error(s.at, "`${s.name}` lists the same asset twice in `holds`.")
        }
    }
    value = Expr.Free("${own}.value")
    amounts = holds.map(|h| {
        name: "${own}.${h.label}",
        expr: Expr.Call(Prim.lookup_coin, [h.asset.policy, h.asset.name, value]),
    })
    supply = match claim {
        Ok(c) => {
            asset = claim_asset(base, c, s.name)
            held = Expr.Call(Prim.lookup_coin, [asset.policy, asset.name, value])
            [{ name: "${c}.supply", expr: Expr.Call(Prim.subtract, [Expr.int(Model.whole_supply), held]) }]
        }
        Err(_) => []
    }
    seal = if base.source.states.any(|x| x.of == Ok(s.name)) { Ok(seal_of(base, s.name)) } else { Err(NoSeal) }
    sealed = match (seal, s.of) {
        (Ok(a), _) => [seals_in(a, own)]
        (_, Ok(whole)) => [seals_in(member_seal(whole, id_of(base, s.name)), own)]
        _ => []
    }
    known = {
        name: s.name,
        fields: s.fields,
        holds,
        units: holds.map(|h| { name: "${own}.${h.label}", asset: h.asset }).concat(units(own, d.names)),
        claim,
        id: id_of(base, s.name),
        seed: if base.source.claims.any(|c| c.of == s.name and c.called.is_ok()) { Ok(Expr.Free("seed:${s.name}")) } else { Err(Any) },
        of: s.of,
        script: match (s.of, alike(base.source, s)) {
            (Ok(whole), _) => whole
            (_, [first, ..]) => first.name
            _ => s.name
        },
        mark: mark(base.source, s),
        head: head(base.source, s),
        seal,
        stake: stake(s, d.names, Model.staking_of(own))?,
        owner: s.fields.find_first(|f| is_owner(s, f)).map_ok(|f| f.name).map_err(|_| InDatum),
        invariants: [],
        genuine: match (s.of, claim) {
            (Ok(whole), _) => [Model.Fact.IsZero(Poly.minus(Poly.named(seals_in(seal_of(base, whole), own).name), Poly.of(1)))]
            (_, Ok(c)) => [Model.minority(Poly.named("${c}.supply"))]
            _ => []
        },
        shape: [],
        well_formed: Err(CannotTell),
        reads: d.reads.concat(amounts).concat(supply).concat(sealed),
    }
    names = base.source.states.map(|x| (Model.variable(x.name), Model.Val.StateOf(x.name))).concat(scope.names)
    inside = { ..scope, kind: Ok(s.name), names, shared: names }
    invariants = s.invariants.map_try(|e| {
        facts = condition(inside, e)?
        members = base.source.states.keep_if(|x| x.of == Ok(s.name)).map(|x| "total ${Model.variable(x.name)}.")
        if facts.join_map(Model.Fact.vars).any(|v| v.starts_with("total ") and !members.any(|m| v.starts_with(m))) {
            return error(Syntax.Exp.pos(e), "A state only knows totals over the states that belong to it.")
        }
        lasts = |p| Poly.degree(p, "now") <= 1 and Rule.ends(p) == ["now.from"]
        if facts.join_map(Model.Fact.bounds).all(lasts) { Ok(facts) } else { error(Syntax.Exp.pos(e), "This may stop being true as time passes.") }
    })?.join()
    shape = d.names.map_try(|(name, v)| shapes(base.source, v, s.at).map_err(|e| { ..e, message: "`${name}` ${e.message}" }))
    # Whoever locks assets in a state without claims is the only one who knows what is in it.
    checked = if claim.is_ok() { shape?.join().map(by_scripts) } else { [] }
    well_formed = if claim.is_ok() or s.of.is_ok() { Err(CannotTell) } else { shape.map_ok(List.join).map_err(|_| CannotTell) }
    assets = holds.map(|h| h.asset).concat(tokens(known))
    Ok({ ..known, invariants: d.facts.concat(invariants), shape: checked.concat(pairs(assets, assets)), well_formed })
}

# The claims and seals that a state holds.
tokens : Model.Kind -> List(Model.Asset)
tokens = |k| {
    claims = k.claim.map_ok(|c| [{ key: c, policy: Expr.Free("hash:${k.name}"), name: k.id }]) ?? []
    seals = match k.of {
        Ok(whole) => [member_seal(whole, k.id)]
        Err(_) => k.seal.map_ok(|s| [s]) ?? []
    }
    claims.concat(seals)
}

is_param : Str -> Bool
is_param = |name| name.starts_with("param:")

# The parameter that a path starts with.
root : Str -> Str
root = |path| path.split_on(".").first() ?? path

# What makes each parameter a value of its type.
param_types : Syntax.Protocol, Decoded -> Try(List(Model.Condition), Syntax.Error)
param_types = |source, params| {
    numbers = params.facts.concat(params.reads.map(|r| Model.Fact.AtLeastZero(Poly.named(r.name))))
    List.map2(source.params, params.names, |p, (_, v)| (p, v)).map_try(|(p, v)| {
        data = shapes(source, v, p.at) ? |e| { ..e, message: "`${p.name}` ${e.message}" }
        own = numbers.keep_if(|f| Model.Fact.vars(f).any(|x| root(x) == p.name))
        range = if p.type == Named("Fraction") { ", from 0 to 1" } else { "" }
        Ok({ says: "`${p.name}` is a valid `${Syntax.Type.to_str(p.type)}`${range}", about: [p.name], facts: data.concat(own) })
    })
}

# What lets a parameter be the name of a claim.
claim_names : Scope -> Try(List(Model.Condition), Syntax.Error)
claim_names = |scope| {
    names = scope.source.claims.join_map(|c| c.called.map_ok(|e| [e]) ?? []).map_try(|e| Ok(match eval(scope, e)? {
        Raw(name) if !Expr.free(name).is_empty() => [{ says: "`${Syntax.Exp.show(e)}` has 1 to 31 bytes", about: Syntax.Exp.names(e), facts: [Model.Fact.Real(name, claim_name)] }]
        _ => []
    }))?
    Ok(names.join())
}

# A seal has one more byte than a claim, and the ledger allows 32.
claim_name : Model.Shape
claim_name = Length(1, 31)

# Groups of approvers that the parameters list. Not even everyone together could act for a smaller one.
large_enough : Decoded, List(Model.Deal) -> List(Model.Condition)
large_enough = |params, deals| {
    names = data_in("", params.names)
    Unique.of(deals.join_map(|d| d.facts).join_map(|f| match f {
        Approved(OutOf(n, list, _)) if Model.elements(list).is_empty() and Expr.free(list).all(is_param) => [(n, Expr.Call(Prim.list_data, [list]))]
        _ => []
    })).map(|(n, list)| {
        name = Model.called(names, list)
        { says: "`${name}` has at least ${n.to_str()} members", about: [root(name)], facts: [Model.Fact.Real(list, AtLeast(n))] }
    })
}

# As long as any hash or name. Longer ones could make a transaction too large.
short : Model.Shape
short = Length(0, 64)

# Scripts don't pay for more than the size of an asset's name. Programs that run outside a transaction check that such
# an asset can exist.
by_scripts : Model.Fact -> Model.Fact
by_scripts = |f| match f {
    Real(e, Policy) | Real(e, Length(0, 32)) => Real(e, short)
    Every(each) => Every({ ..each, facts: each.facts.map(by_scripts) })
    _ => f
}

# What has to be true of data for it to be such a value. Numbers are checked where they are used.
shapes : Syntax.Protocol, Model.Val, Syntax.Pos -> Try(List(Model.Fact), Syntax.Error)
shapes = |source, v, at| match v {
    # The ledger only accepts real addresses, so an owner that is part of one is real.
    Owner(e) if Expr.free(e).any(|n| n.ends_with(".staking")) => Ok([])
    Party(e) => Ok([Model.Fact.Real(e, Address)])
    Owner(e) => Ok([Model.Fact.Real(e, Credential)])
    Key(e) => Ok([Model.Fact.Real(e, Length(28, 28))])
    Raw(e) => Ok([Model.Fact.Real(e, short)])
    Stealth(g, u) => Ok([Model.Fact.Real(g, Point), Model.Fact.Real(u, Point)])
    AssetOf(a) | Money(a, _) | Price(a, _) => Ok([Model.Fact.Real(Expr.from_bytes(a.policy), Policy), Model.Fact.Real(Expr.from_bytes(a.name), Length(0, 32))])
    Group(fields) => fields.map_try(|(_, x)| shapes(source, x, at)).map_ok(|all| all.join())
    Items(_, ListOf(_)) => error(at, "is a list of lists, which a script can't check.")
    Items(list, type) => {
        d = element(source, type, Expr.Free("item"), "each", at)?
        numbers = d.reads.map(|r| Model.Fact.AtLeastZero(Poly.named(r.name)))
        Ok([Model.Fact.Every({ list, reads: d.reads, facts: shapes(source, d.val, at)?.concat(d.facts).concat(numbers), paid: Err(Unpaid) })])
    }
    _ => Ok([])
}

# Assets are told apart by what the source calls them, so a script must know that they differ.
pairs : List(Model.Asset), List(Model.Asset) -> List(Model.Fact)
pairs = |some, all| some.join_map(|a| all.keep_if(|b| a.key != b.key).map(|b| (a, b)))
    .fold([], |found, (a, b)| if found.any(|(x, y)| x.key == b.key and y.key == a.key) { found } else { found.append((a, b)) })
    .map(|(a, b)| Model.Fact.Different(a, b))

# The place of a state among those that share its script and the shape of its datum.
mark : Syntax.Protocol, Syntax.State -> Try(U64, [NoMark])
mark = |source, s| alike(source, s).find_first_index(|x| x.name == s.name).map_err(|_| NoMark)

# The states that belong to the same one, or that turn into each other. A script would otherwise
# contain the hash of another that contains its own.
alike : Syntax.Protocol, Syntax.State -> List(Syntax.State)
alike = |source, s| {
    turns = source.actions.join_map(|a| a.body.join_map(|line| match line.what {
        Becomes(from, to, _) if from != to => [(from, to)]
        _ => []
    }))
    # All that a state can become, after as many steps as there are states.
    reached = |x| source.states.fold([x], |found, _| Unique.of(found.concat(turns.keep_if(|(from, _)| found.contains(from)).map(|(_, to)| to))))
    own = Model.variable(s.name)
    same = |x| {
        name = Model.variable(x.name)
        name == own or (reached(own).contains(name) and reached(name).contains(own))
    }
    group = if s.of.is_ok() { source.states.keep_if(|x| x.of == s.of) } else { source.states.keep_if(same) }
    if s.of.is_ok() or group.len() > 1 { group } else { [] }
}

# A path into a state, such as `order.price.asset`: the state, and what follows its name.
within : Scope, Syntax.Exp -> Try((Syntax.State, Str), [NoState])
within = |scope, e| {
    path = Syntax.Exp.show(e).split_first(".") ? |_| NoState
    match find(scope.names, path.before) {
        Ok(StateOf(name)) => Ok((scope.source.states.find_first(|s| s.name == name) ? |_| NoState, path.after))
        _ => Err(NoState)
    }
}

# Whether `holds` lists an asset by this name, which then names its amount in the state.
holds_as : Syntax.State, Str -> Bool
holds_as = |s, label| s.holds.any(|h| Syntax.Exp.show(h) == label)

# The assets whose amounts matter in a state, given the values of its fields.
held_assets : Scope, Syntax.State -> Try(List({ label : Str, asset : Model.Asset }), Syntax.Error)
held_assets = |scope, s| s.holds.map_try(|e| {
    label = match e {
        Name(_, _) | Dot(_, _, _) => Syntax.Exp.show(e)
        _ => return error(Syntax.Exp.pos(e), "Name the asset in `holds` so its amount has a name.")
    }
    match eval(scope, e)? {
        AssetOf(a) => Ok({ label, asset: a })
        Money(a, _) => Ok({ label, asset: a })
        _ => error(Syntax.Exp.pos(e), "A state can only hold assets, and `${Syntax.Exp.show(e)}` is not one.")
    }
})

# What the numbers among some values are amounts of.
units : Str, List((Str, Model.Val)) -> List(Model.Unit)
units = |path, values| values.join_map(|(field, v)| {
    name = "${path}.${field}"
    match v {
        Money(asset, _) => [{ name: "${name}.amount", asset }]
        Price(asset, _) => [{ name: "${name}.num", asset }, { name: "${name}.den", asset }]
        Group(fields) => units(name, fields)
        _ => []
    }
})

# Where the data in some values is, by what the source calls it.
data_in : Str, List((Str, Model.Val)) -> List(Model.Read)
data_in = |prefix, values| values.join_map(|(field, v)| {
    path = "${prefix}${field}"
    named = |expr| { name: path, expr }
    match v {
        # The same value may appear in a datum, an address or an approval.
        Party(e) => [named(e), named(Expr.field(e, 0))]
        Owner(e) => [named(e), named(Model.staked_by(e)), { name: "${path}.hash", expr: Expr.field(e, 0) }]
        Key(e) => [named(e), named(Expr.constr(0, [e]))]
        Items(e, _) => [named(e), named(Expr.Call(Prim.list_data, [e]))]
        Raw(e) => [named(e)]
        Stealth(g, u) => [{ name: "${path}.g", expr: g }, { name: "${path}.u", expr: u }]
        AssetOf(a) | Money(a, _) | Price(a, _) => [{ name: "${a.key}.policy", expr: Expr.from_bytes(a.policy) }, { name: "${a.key}.name", expr: Expr.from_bytes(a.name) }]
        Group(fields) => data_in("${path}.", fields)
        _ => []
    }
})

# The staking part of the address of a state, given the values of its fields, and what it is where
# they don't say.
stake : Syntax.State, List((Str, Model.Val)), Expr -> Try(Expr, Syntax.Error)
stake = |s, values, otherwise| match s.staked {
    Nobody => Ok(Expr.data(Data.Constr(1, [])))
    Anyone => Ok(otherwise)
    By(name) => match find(values, name) {
        Ok(Party(address)) => Ok(Expr.field(address, 1))
        Ok(Owner(cred)) => Ok(Model.staked_by(cred))
        Ok(Key(hash)) => Ok(Model.staked_by(Expr.constr(0, [hash])))
        _ => error(s.at, "`${name}` should be a field of `${s.name}` of type Party, Owner or Key.")
    }
}

claim_asset : Scope, Str, Str -> Model.Asset
claim_asset = |scope, claim, state| { key: claim, policy: Expr.Free("hash:${state}"), name: id_of(scope, state) }

id_of : Scope, Str -> Expr
id_of = |scope, state| find(scope.ids, state) ?? Expr.Free("${Model.variable(state)}.id")

# The name that the source gives to a claim, for its state and those that belong to it.
called : Scope, Syntax.Claim -> Try(List((Str, Expr)), Syntax.Error)
called = |scope, c| match c.called {
    Err(Hashed) => Ok([])
    Ok(e) => match eval(scope, e)? {
        Raw(Lit(CData(B(b)))) if b.is_empty() or b.len() > 31 => error(c.at, "The name of `${c.name}` should have 1 to 31 bytes.")
        Raw(name) if Expr.free(name).all(is_param) => {
            many = scope.source.actions.any(|a| a.body.any(|line| match line.what {
                Becomes(from, to, _) => from != to and to == Model.variable(c.of)
                _ => Bool.False
            }))
            if many {
                return error(c.at, "Another state can become a `${c.of}` any number of times, so `${c.name}` can't have one name. Leave out `as`.")
            }
            Ok(scope.source.states.keep_if(|s| s.name == c.of or s.of == Ok(c.of)).map(|s| (s.name, Expr.as_bytes(name))))
        }
        _ => error(c.at, "The name of `${c.name}` should be a text, such as \"vGOLD\", or a parameter of type Bytes.")
    }
}

# The claims of a state are named by its identity, and its seals by a zero before it.
seal_of : Scope, Str -> Model.Asset
seal_of = |scope, state| member_seal(state, id_of(scope, state))

# The same seal, as a state that stores the same identity names it.
member_seal : Str, Expr -> Model.Asset
member_seal = |whole, id| {
    key: "seal of ${whole}",
    policy: Expr.Free("hash:${whole}"),
    name: Expr.Call(Prim.cons_bytes, [Expr.int(0), id]),
}

seals_in : Model.Asset, Str -> Model.Read
seals_in = |seal, state| {
    name: "${state}.${seal.key}",
    expr: Expr.Call(Prim.lookup_coin, [seal.policy, seal.name, Expr.Free("${state}.value")]),
}

# ---- expressions ----

find : List((Str, a)), Str -> Try(a, [Missing])
find = |names, name| match names.find_first(|(n, _)| n == name) {
    Ok((_, v)) => Ok(v)
    Err(_) => Err(Missing)
}

eval : Scope, Syntax.Exp -> Try(Model.Val, Syntax.Error)
eval = |scope, e| match e {
    Number(n) => Ok(Model.Val.Num(Ratio.constant(n)))
    Text(t) => Ok(Model.Val.Raw(Expr.data(Data.B(t.to_utf8()))))
    Name(name, at) => match find(scope.names, name) {
        Ok(v) => Ok(v)
        Err(_) => {
            if name == "ada" {
                return Ok(Model.Val.AssetOf({ key: "ada", policy: Expr.bytes([]), name: Expr.bytes([]) }))
            }
            match scope.source.claims.find_first(|c| c.name == name) {
                Ok(c) => return Ok(Model.Val.AssetOf(claim_asset(scope, c.name, c.of)))
                Err(_) => {}
            }
            match scope.source.lets.find_first(|l| l.name == name and l.params.is_empty()) {
                Ok(l) => eval({ ..scope, names: scope.shared }, l.body)
                Err(_) => error(at, "I don't know what `${name}` is.")
            }
        }
    }
    Apply(name, args, at) => match scope.source.lets.find_first(|l| l.name == name) {
        Ok(l) if l.params.len() == args.len() => {
            values = args.map_try(|a| eval(scope, a))?
            eval({ ..scope, names: List.map2(l.params, values, |p, v| (p, v)).concat(scope.shared) }, l.body)
        }
        Ok(l) => error(at, "`${name}` takes ${l.params.len().to_str()} arguments.")
        Err(_) => error(at, "I don't know the function `${name}`.")
    }
    Dot(Name(claim, _), "supply", _) if scope.source.claims.any(|c| c.name == claim) => {
        Ok(Model.Val.Num(Ratio.named("${claim}.supply")))
    }
    Dot(inner, f, at) => {
        match within(scope, e) {
            Ok((s, label)) if holds_as(s, label) => return Ok(Model.Val.Num(Ratio.named(Syntax.Exp.show(e))))
            _ => {}
        }
        v = eval(scope, inner)?
        missing = error(at, "`${Syntax.Exp.show(inner)}` has no `${f}`.")
        match v {
            StateOf(name) => {
                fields = match scope.source.states.find_first(|s| s.name == name) {
                    Ok(s) => state_fields(scope.source, s)?.names
                    Err(_) => []
                }
                match find(fields, f) {
                    Ok(x) => Ok(x)
                    Err(_) => missing
                }
            }
            Money(a, amount) => match f {
                "asset" => Ok(Model.Val.AssetOf(a))
                "amount" => Ok(Model.Val.Num(amount))
                _ => missing
            }
            Price(a, _) if f == "asset" => Ok(Model.Val.AssetOf(a))
            AssetOf(a) if f == "policy" => Ok(Model.Val.Raw(Expr.from_bytes(a.policy)))
            AssetOf(a) if f == "name" => Ok(Model.Val.Raw(Expr.from_bytes(a.name)))
            Owner(credential) if f == "hash" => Ok(Model.Val.Raw(Expr.field(credential, 0)))
            Key(hash) if f == "hash" => Ok(Model.Val.Raw(hash))
            Group(fields) => match find(fields, f) {
                Ok(x) => Ok(x)
                Err(_) => missing
            }
            _ => missing
        }
    }
    # Over all the states of a kind that belong to one other, or over all there are.
    Total(Dot(_, _, at) as inner, _) if within(scope, inner).is_ok() => {
        sums = within(scope, inner).map_ok(|(s, label)| if s.of.is_ok() { s.fields.any(|f| f.name == label) } else { holds_as(s, label) }) ?? Bool.False
        path = Syntax.Exp.show(inner)
        match eval(scope, inner)? {
            Num(r) if sums and r == Ratio.named(path) => Ok(Model.Val.Num(Ratio.named("total ${path}")))
            _ => error(at, "Only an amount that a state holds has a total or, if it belongs to another state, a field that is a number.")
        }
    }
    Total(Dot(Name(action, _), param, _), _) => Ok(Model.Val.Num(Ratio.named("total ${action}.${param}")))
    Total(_, at) => error(at, "`total` sums a parameter of an action, as in `total sell.n`.")
    Final(_, at) if !scope.transition => error(at, "Use `final` in a `require` or a payment promise. Here the expression describes a single state.")
    Final(inner, at) => match eval({ ..scope, transition: Bool.False }, inner)? {
        Num(r) => Ok(Model.Val.Num(Ratio.map(r, |p| {
            Poly.replace(p, Poly.vars(p).map(|v| { name: v, value: Poly.named("final ${v}") }))
        })))
        _ => error(at, "`final` applies to amounts.")
    }
    Since(inner, at) => {
        moment = number(scope, inner)?
        if moment.is_whole() {
            Ok(Model.Val.Num(Ratio.minus(Ratio.named("now"), moment)))
        } else {
            error(at, "`time since` needs a moment.")
        }
    }
    Quorum(_, _, at) | Listed(_, _, at) => error(at, "A group of signers can only follow `by`.")
    Not(inner) => error(Syntax.Exp.pos(inner), "`not` is not supported here. State the opposite condition.")
    Binary(op, a, b, at) => {
        if op == "and" {
            return Ok(Model.Val.Truth(condition(scope, a)?.concat(condition(scope, b)?)))
        }
        x = eval(scope, a)?
        y = eval(scope, b)?
        clash = error(at, "I can't compute `${Syntax.Exp.show(e)}`: `${Syntax.Exp.show(a)}` is ${what_is(x)}, and `${Syntax.Exp.show(b)}` is ${what_is(y)}.")
        match (x, y) {
            (_, Num(q)) if op == "/" and Poly.all_positive(Poly.negate(q.num)) => error(at, "The divisor `${Syntax.Exp.show(b)}` can never be positive.")
            (Num(p), Num(q)) => match op {
                "+" => Ok(Model.Val.Num(Ratio.plus(p, q)))
                "-" => Ok(Model.Val.Num(Ratio.minus(p, q)))
                "*" => Ok(Model.Val.Num(Ratio.times(p, q)))
                "/" => Ok(Model.Val.Num(Ratio.over(p, q)))
                "<=" => Ok(compared(p, q, AtLeastZero(Ratio.excess(q, p))))
                ">=" => Ok(compared(p, q, AtLeastZero(Ratio.excess(p, q))))
                "<" => Ok(compared(p, q, AtLeastZero(Poly.minus(Ratio.excess(q, p), Poly.of(1)))))
                ">" => Ok(compared(p, q, AtLeastZero(Poly.minus(Ratio.excess(p, q), Poly.of(1)))))
                "==" => Ok(compared(p, q, IsZero(Ratio.excess(p, q))))
                _ => clash
            }
            (Num(n), Price(asset, p)) if op == "*" => Ok(Model.Val.Money(asset, Ratio.times(n, p)))
            (Price(asset, p), Num(n)) if op == "*" => Ok(Model.Val.Money(asset, Ratio.times(n, p)))
            (Num(n), Money(asset, m)) if op == "*" => Ok(Model.Val.Money(asset, Ratio.times(n, m)))
            (Money(asset, m), Num(n)) if op == "*" => Ok(Model.Val.Money(asset, Ratio.times(n, m)))
            (Money(asset, m), Num(n)) if op == "/" => Ok(Model.Val.Money(asset, Ratio.over(m, n)))
            (Money(p, m), Money(q, n)) if p.key == q.key => match op {
                "+" => Ok(Model.Val.Money(p, Ratio.plus(m, n)))
                "-" => Ok(Model.Val.Money(p, Ratio.minus(m, n)))
                _ => clash
            }
            (Party(p), Party(q)) | (Owner(p), Owner(q)) | (Key(p), Key(q)) | (Raw(p), Raw(q)) if op == "==" => {
                Ok(Model.Val.Truth([Model.Fact.SameData(p, q)]))
            }
            (AssetOf(p), AssetOf(q)) if op == "==" => {
                Ok(Model.Val.Truth([(p.policy, q.policy), (p.name, q.name)].map(|(m, n)| Model.Fact.SameData(Expr.from_bytes(m), Expr.from_bytes(n)))))
            }
            (Raw(p), Raw(q)) if op == "<" => Ok(Model.Val.Truth([Model.Fact.Before(p, q)]))
            (Raw(p), Raw(q)) if op == ">" => Ok(Model.Val.Truth([Model.Fact.Before(q, p)]))
            _ => clash
        }
    }
}

what_is : Model.Val -> Str
what_is = |v| match v {
    Num(_) => "a number"
    Truth(_) => "a condition"
    AssetOf(_) => "an asset"
    Money(_, _) => "money, whose number is its `.amount`"
    Price(_, _) => "a price"
    Party(_) => "a party"
    Owner(_) => "an owner"
    Key(_) => "a key"
    Raw(_) => "bytes"
    Stealth(_, _) => "a stealth owner"
    Items(_, _) => "a list"
    Group(_) => "a record"
    StateOf(_) => "a state"
}

# A comparison only makes sense if nothing in it is divided by zero.
compared : Ratio, Ratio, Model.Fact -> Model.Val
compared = |p, q, fact| Model.Val.Truth([fact].concat(p.by.concat(q.by).map(|d| Model.Fact.AtLeastZero(Poly.minus(d, Poly.of(1))))))

number : Scope, Syntax.Exp -> Try(Ratio, Syntax.Error)
number = |scope, e| match eval(scope, e)? {
    Num(r) => Ok(r)
    _ => error(Syntax.Exp.pos(e), "I expected a number, and `${Syntax.Exp.show(e)}` is not one.")
}

condition : Scope, Syntax.Exp -> Try(List(Model.Fact), Syntax.Error)
condition = |scope, e| match eval(scope, e)? {
    Truth(facts) => Ok(facts)
    _ => error(Syntax.Exp.pos(e), "I expected a condition, and `${Syntax.Exp.show(e)}` is not one.")
}

approval : Scope, Syntax.Exp -> Try(Model.Approval, Syntax.Error)
approval = |scope, e| match e {
    Quorum(n, members, _) => {
        parts = members.map_try(|m| match approval(scope, m)? {
            Secret(_, _) => error(Syntax.Exp.pos(m), "`${Syntax.Exp.show(m)}` can only approve alone, not in a group.")
            one => Ok(one)
        })?
        keys = parts.join_map(|p| match p {
            Signature(k) => [k]
            _ => []
        })
        credentials = parts.join_map(|p| match p {
            Signature(k) => [Expr.constr(0, [k])]
            Credential(c) => [c]
            _ => []
        })
        Ok(if keys.len() == parts.len() { Model.Approval.OutOf(n, Expr.list_of(keys), Keys) } else { Model.Approval.OutOf(n, Expr.list_of(credentials), Credentials) })
    }
    Listed(n, group, at) => match eval(scope, group)? {
        Items(list, Named("Key")) => Ok(Model.Approval.OutOf(n, list, Keys))
        Items(list, Named("Owner")) => Ok(Model.Approval.OutOf(n, list, Credentials))
        Items(list, Named("Party")) => Ok(Model.Approval.OutOf(n, list, Addresses))
        _ => error(at, "`${Syntax.Exp.show(group)}` should be a list of Key, Owner or Party.")
    }
    _ => match eval(scope, e)? {
        Party(address) => Ok(Model.Approval.member(address, Addresses))
        Owner(credential) => Ok(Model.Approval.Credential(credential))
        Key(hash) => Ok(Model.Approval.Signature(hash))
        Stealth(g, u) => Ok(Model.Approval.Secret(g, u))
        _ => error(Syntax.Exp.pos(e), "`${Syntax.Exp.show(e)}` can't approve anything. It should be a Party, an Owner, a Key or a Stealth.")
    }
}

# ---- actions ----

Holder : [Anywhere, State(Str), Fresh(Str, List(Syntax.Arg)), Someone(Expr)]

holder : Scope, Syntax.End, Syntax.Pos -> Try(Holder, Syntax.Error)
holder = |scope, end, at| match end {
    New(name, args) => {
        match scope.source.states.find_first(|s| Model.variable(s.name) == name) {
            Ok(s) => Ok(Fresh(s.name, args))
            Err(_) => error(at, "There is no state called `${name}`.")
        }
    }
    Party(e) => {
        text = Syntax.Exp.show(e)
        if text == "anywhere" or text == scope.approver {
            return Ok(Anywhere)
        }
        match eval(scope, e)? {
            StateOf(kind_name) => Ok(State(kind_name))
            Party(address) => Ok(Someone(address))
            _ => error(at, "Value can only move between `anywhere`, a party and a state of this protocol, and `${text}` is none of these.")
        }
    }
}

is_amount : Syntax.Type -> Bool
is_amount = |type| match type {
    Named("Int") => Bool.True
    _ => Bool.False
}

# The states an action finds, which are those it mentions before creating one of the same kind.
mentioned : List(Str), Syntax.Action -> List(Str)
mentioned = |names, a| {
    found = a.body.fold({ used: [], made: [] }, |acc, s| {
        (uses, makes) = match s.what {
            Flow({ from, to, .. }) => {
                parties = [from, to].join_map(|end| match end {
                    Party(e) => [Syntax.Exp.show(e)]
                    New(_, _) => []
                })
                (parties, match to {
                    New(v, _) => [v]
                    _ => []
                })
            }
            Becomes(v, w, _) => ([v], [w])
            _ => ([], [])
        }
        { used: acc.used.concat(uses.drop_if(|v| acc.made.contains(v))), made: acc.made.concat(makes) }
    })
    names.keep_if(|k| found.used.contains(Model.variable(k)))
}

deal : Scope, List(Model.Kind), Syntax.Action -> Try(Model.Deal, Syntax.Error)
deal = |base, kinds, a| {
    ended = a.body.join_map(|s| match s.what {
        Flow({ from: Party(e), amount: Rest, .. }) => [{ name: Syntax.Exp.show(e), at: s.at }]
        _ => []
    })
    for e in ended {
        if ended.count_if(|x| x.name == e.name) > 1 {
            return error(e.at, "`${e.name}` can only end once, and one person gets its rest.")
        }
    }
    states = mentioned(kinds.map(|k| k.name), a)
    state : Try(Str, [Creates])
    state = match states {
        [] => Err(Creates)
        [one] => Ok(one)
        # One of them is the whole that the others belong to.
        _ => match states.find_first(|s| states.all(|x| x == s or kinds.any(|k| k.name == x and k.of == Ok(s)))) {
            Ok(whole) => Ok(whole)
            Err(_) => return error(a.at, "`${a.name}` uses several states at once: ${states->Str.join_with(", ")}. One of them must be `of` the other, or the action must be split.")
        }
    }
    own = kinds.find_first(|k| Ok(k.name) == state)
    beside = kinds.find_first(|k| states.contains(k.name) and Ok(k.name) != state)
    own_fields = match base.source.states.find_first(|s| Ok(s.name) == state) {
        Ok(s) => state_fields(base.source, s)?.names
        Err(_) => []
    }
    # What it stores doesn't prove which state it belongs to.
    beside_reads = base_reads(beside).map(|r| match own.map_ok(|k| k.seal) {
        Ok(Ok(seal)) => {
            held = seals_in(seal, beside.map_ok(|k| Model.variable(k.name)) ?? "")
            if held.name == r.name { held } else { r }
        }
        _ => r
    })
    state_names = kinds.map(|k| (Model.variable(k.name), Model.Val.StateOf(k.name)))
    for (name, at) in locals(a) {
        if own_fields.any(|(f, _)| f == name) {
            return error(at, "`${name}` is already a field of `${state.map_ok(Model.variable) ?? ""}`. Choose another name.")
        }
    }
    param_name = |name| "${a.name}.${name}"
    # An `Int` is an amount that the script infers from what moves. Values of other types are read
    # where the transaction shows them.
    amounts = a.params.keep_if(|p| is_amount(p.type))
    given = a.params.drop_if(|p| is_amount(p.type)).map_try(|p| {
        d = decode(base.source, p.type, |k| Expr.Free("arg:${p.name}:${k.to_str()}"), param_name(p.name), p.at)?
        Ok({ name: p.name, val: d.val, reads: d.reads, facts: d.facts })
    })?
    params = amounts.map(|p| (p.name, Model.Val.Num(Ratio.named(param_name(p.name))))).concat(given.map(|g| (g.name, g.val)))
    shared = own_fields.concat(state_names).concat(base.names)
    outer = {
        ..base,
        kind: state.map_err(|_| NoState),
        names: params.concat(shared),
        shared,
        approver: match a.by.map(Syntax.Exp.show) {
            [one] if one != "anyone" => one
            _ => "anywhere"
        },
    }
    # Each can come from what an earlier one names.
    facts = a.body.fold_try([], |earlier, s| match s.what {
        Given(name, type, from) => {
            asset = match eval({ ..outer, names: earlier.map(|f| (f.name, f.val)).concat(outer.names) }, from)? {
                AssetOf(x) => {
                    claim_of(base.source, x, [], s.at)?
                    x
                }
                _ => return error(s.at, "`${Syntax.Exp.show(from)}` should be the asset that marks the source.")
            }
            output = Expr.Free("fact:${name}")
            slot = |k| Expr.Item(Expr.as_list(Expr.field(Expr.Item(output, 2), 0)), k)
            held = { name: "fact:${name}", expr: Expr.Call(Prim.lookup_coin, [asset.policy, asset.name, Expr.as_value(Expr.Item(output, 1))]) }
            stated = |d, val, least| earlier.append({ name, type, holder: asset, val, reads: d.reads.append(held), facts: d.facts.append(Model.Fact.AtLeastZero(Poly.minus(Poly.named(held.name), Poly.of(least)))) })
            match base.source.states.find_first(|x| type == Named(x.name)) {
                Ok(x) if !base.source.claims.any(|c| c.of == x.name) => error(s.at, "`${x.name}` has no claim, so nothing tells a real one from a fake.")
                # Whoever holds most of the claims is the state itself.
                Ok(x) => {
                    d = fields_of(base.source, x, slot, Expr.field(Expr.field(Expr.field(Expr.Item(output, 0), 1), 0), 0), "${name}.")?
                    Ok(stated(d, Model.Val.Group(d.names), Model.whole_supply - Model.whole_supply // 2))
                }
                Err(_) => {
                    d = decode(base.source, type, slot, name, s.at)?
                    Ok(stated(d, d.val, 1))
                }
            }
        }
        _ => Ok(earlier)
    })?
    informed = { ..outer, names: facts.map(|f| (f.name, f.val)).concat(outer.names) }
    chosen = a.choices.map_try(|c| match eval(informed, c.from)? {
        Items(list, type) => {
            d = element(base.source, type, Expr.at(list, Expr.Free("hint:${c.name}")), c.name, a.at)?
            Ok({ name: c.name, list, val: d.val, reads: d.reads, facts: d.facts })
        }
        _ => error(a.at, "`${Syntax.Exp.show(c.from)}` is not a list.")
    })?
    scope = { ..informed, names: chosen.map(|c| (c.name, c.val)).concat(informed.names) }
    approvals = a.by.drop_if(|e| Syntax.Exp.show(e) == "anyone").map_try(|e| approval(scope, e))?
    moment = |e, sign| {
        t = number(scope, e)?
        now = Ratio.named("now")
        Ok(Model.Fact.AtLeastZero(if sign { Ratio.excess(t, now) } else { Ratio.excess(now, t) }))
    }
    before = a.before.map_try(|e| moment(e, Bool.True))?
    after = a.after.map_try(|e| moment(e, Bool.False))?
    start = {
        action: a.name,
        at: a.at,
        alone: a.alone,
        state,
        inputs: a.params,
        params: amounts.map(|p| param_name(p.name)),
        choices: chosen.map(|c| { name: c.name, from: c.list }),
        given: facts.map(|f| { name: f.name, type: f.type, holder: f.holder }),
        facts: genuine(own).concat(genuine(beside)).concat(approvals.map(|p| Model.Fact.Approved(p))).concat(before).concat(after).concat(given.join_map(|g| g.facts)).concat(facts.join_map(|f| f.facts)),
        window: before.concat(after),
        needs_claims: Bool.False,
        names: data_in(param_name(""), given.map(|g| (g.name, g.val))).concat(data_in("", facts.map(|f| (f.name, f.val)).concat(chosen.map(|c| (c.name, c.val))))),
        moves: [],
        payments: [],
        next: Stay,
        creates: [],
        side: beside.map_ok(|k| k.name).map_err(|_| NoSide),
        reads: base_reads(own).concat(beside_reads).concat(chosen.join_map(|c| c.reads)).concat(given.join_map(|g| g.reads)).concat(facts.join_map(|f| f.reads)),
    }
    (told, _) = a.body.fold_try((start, scope), |(d, s), step| statement(s, kinds, d, step))?
    acted = match told.next {
        Become(c) => { ..told, next: Become(same_assets(told.facts, own.map_ok(|k| k.units) ?? [], c)) }
        _ => told
    }
    outside = given.map(|g| (g.name, g.val)).concat(facts.map(|f| (f.name, f.val)))
    finished = { ..acted, facts: acted.facts.concat(news(base.source, acted, own, outside, a.at)?) }
    read = finished.facts.join_map(Model.Fact.vars).concat(finished.moves.concat(finished.creates.join_map(|c| c.holds)).join_map(|m| Poly.vars(m.amount.num)))
    match beside {
        Ok(k) if !ended.any(|e| e.name == Model.variable(k.name)) => {
            name = Model.variable(k.name)
            return error(a.at, "`${a.name}` uses `${name}` beside another state, which only works if `${name}` ends. Write `${name} -> anywhere : rest`.")
        }
        _ => {}
    }
    match finished.creates {
        [c, ..] if finished.state.is_err() => {
            name = Model.variable(c.kind)
            if c.claim.is_err() {
                return error(a.at, "Nothing would check `${a.name}`, because `${c.kind}` has no claim. Whoever wants a `${name}` can create one without an action.")
            }
            if finished.creates.len() > 1 or !finished.payments.is_empty() {
                return error(a.at, "An action that creates a `${name}` can't also pay someone or create something else.")
            }
        }
        _ => {}
    }
    used = states.concat(finished.creates.map(|c| c.kind))
    turned = match finished.next {
        Become(c) => [c.kind]
        _ => []
    }
    named_by_state = |p| Expr.free(p.to).any(|v| v.starts_with("${Model.variable(state ?? "")}."))
    if finished.payments.any(|p| p.made.is_err() and !named_by_state(p)) and kinds.any(|k| k.claim.is_ok() and Ok(k.name) != state and turned.contains(k.name)) {
        return error(a.at, "`${a.name}` issues claims, but the script that issues them can't tell whether this payment was made. Only someone whom the old state names can be paid here.")
    }
    for moved in finished.moves.map(|m| m.asset).concat(finished.payments.map(|p| p.asset)) {
        claim_of(base.source, moved, used.concat(turned), a.at)?
    }
    of_kind = |k, v| v.starts_with("${Model.variable(k.name)}.") or k.claim.map_ok(|c| "${c}.supply") == Ok(v)
    match kinds.find_first(|k| !used.contains(k.name) and read.any(|v| of_kind(k, v))) {
        Ok(k) => return error(a.at, "`${a.name}` reads `${Model.variable(k.name)}`, but no flow or change of it says which one.")
        Err(_) => {}
    }
    ends = match finished.next {
        End(_) => Bool.True
        _ => Bool.False
    }
    one = Poly.of(1)
    match (own.map_ok(|k| k.of), own.map_ok(|k| k.seal)) {
        (Ok(Ok(whole)), _) if ends => error(a.at, "`${a.name}` can only end this state by an action that also uses its `${Model.variable(whole)}`.")
        (_, Ok(Ok(seal))) => {
            # A state that ends beside its whole returns its seal.
            returned = if beside.is_ok() { one } else { Poly.zero }
            back = if beside.is_ok() { [{ asset: seal, into: Bool.True, amount: Ratio.of(one), round: Exact }] } else { [] }
            # What belongs to a state can't outlive it.
            held = Poly.plus(Poly.named(seals_in(seal, Model.variable(state ?? "")).name), returned)
            all_back = if ends { [Model.Fact.IsZero(Poly.minus(held, Poly.of(Model.whole_supply)))] } else { [] }
            Ok({ ..finished, facts: finished.facts.concat(all_back), moves: finished.moves.concat(back) })
        }
        _ => Ok(finished)
    }
}

# A new state counts the same assets as the old one where the action requires them to be equal.
same_assets : List(Model.Fact), List(Model.Unit), Model.Creation -> Model.Creation
same_assets = |facts, old, c| {
    same = |p, q| p == q or facts.any(|f| match f {
        SameData(x, y) => (x == Expr.from_bytes(p) and y == Expr.from_bytes(q)) or (x == Expr.from_bytes(q) and y == Expr.from_bytes(p))
        _ => Bool.False
    })
    known = |all| all.map(|u| match old.find_first(|o| o.name == u.name) {
        Ok(o) if same(o.asset.policy, u.asset.policy) and same(o.asset.name, u.asset.name) => o
        _ => u
    })
    { ..c, assets: known(c.assets), units: known(c.units) }
}

# What an action must find out about the values it takes from outside: those it stores are real, and
# the assets it moves are not others that the source calls by another name. A state that takes the
# place of another one and has claims is checked when its claims are minted.
news : Syntax.Protocol, Model.Deal, Try(Model.Kind, _), List((Str, Model.Val)), Syntax.Pos -> Try(List(Model.Fact), Syntax.Error)
news = |source, d, own, outside, at| {
    next = match d.next {
        Become(c) if c.claim.is_err() or Ok(c.kind) == own.map_ok(|k| k.name) => [c]
        _ => []
    }
    beside = d.creates.concat(d.payments.join_map(|p| p.made.map_ok(|c| [c]) ?? []))
    from_outside = |e| Expr.free(e).any(|n| n.starts_with("arg:") or n.starts_with("fact:"))
    stored = next.concat(beside).join_map(|c| c.slots).join_map(|s| match s {
        Stored(e) if from_outside(e) => [e]
        _ => []
    })
    real = outside.map_try(|(name, v)| {
        shapes(source, v, at).map_err(|e| { ..e, message: "`${name}` ${e.message}" })
    })
    checks = if stored.is_empty() { [] } else { real?.join().keep_if(|f| match f {
        Real(e, _) => stored.contains(e) and !d.payments.any(|p| p.to == e)
        Every({ list, .. }) => stored.contains(Expr.Call(Prim.list_data, [list]))
        _ => Bool.False
    }).map(by_scripts) }
    # Those among them that involve an asset from outside. The maker of a state chose the others.
    new_pairs = |assets| pairs(assets, assets).keep_if(|f| match f {
        Different(a, b) => from_outside(a.policy) or from_outside(b.policy)
        _ => Bool.False
    })
    own_tokens = own.map_ok(tokens) ?? []
    created = beside.join_map(|c| new_pairs(c.assets.map(|a| a.asset).concat(own_tokens)))
    held = own.map_ok(|k| k.holds.map(|h| h.asset)).map_ok(|h| h.concat(own_tokens)) ?? []
    is_held = |a| held.any(|h| h.key == a.key)
    moving = d.moves.map(|m| m.asset)
    # What the state comes to hold differs from the rest, and from what moves under another name.
    replaced = next.join_map(|c| {
        after = c.assets.map(|a| a.asset)
        pairs(after.drop_if(is_held), after.concat(own_tokens).concat(moving))
    })
    ends = match d.next {
        End(_) => Bool.True
        _ => Bool.False
    }
    # Those of the state that takes the place of this one.
    unlisted = moving.drop_if(|a| ends or is_held(a))
    Ok(Unique.of(checks.concat(created).concat(replaced).concat(pairs(unlisted, held.concat(unlisted)))))
}

data_of : Model.Fact -> List(Expr)
data_of = |f| match f {
    SameData(a, b) | Before(a, b) => [a, b]
    _ => []
}

# What an action divides by is at least one. States are made so that they never break this. What
# depends on anything else, such as the time or a statement from outside, is checked by the action.
divided : Model.Deal, List(Model.Deal), List(Model.Kind), List(Model.Fact) -> Model.Deal
divided = |d, deals, kinds, known| {
    # The factors of a divisor when nobody acts, if it isn't zero or less then and acting only makes it larger.
    at_rest = |p| {
        least = Poly.replace(p, Poly.vars(p).keep_if(|v| d.params.contains(v) or v.starts_with("total ")).map(|name| { name, value: Poly.zero }))
        if Poly.all_positive(Poly.minus(p, least)) and !Poly.all_positive(Poly.negate(least)) { Ok(Poly.factors(least)) } else { Err(Unclear) }
    }
    of_state = |parts| kinds.any(|k| parts.join_map(Poly.vars).all(|v| k.reads.any(|r| r.name == v)))
    returns = claims_left(d, deals, kinds)
    needs_claims = |p| returns.any(|x| match at_rest(Poly.substitute(p, x.name, x.value)) {
        Ok(parts) => parts.contains(Poly.named(x.left)) and of_state(parts.drop_if(|f| f == Poly.named(x.left)))
        Err(_) => Bool.False
    })
    unsure = Rule.divisors(d).drop_if(|p| match at_rest(p) {
        Ok(parts) => of_state(parts)
        Err(_) => Bool.False
    })
    checks = unsure.drop_if(needs_claims).map(|p| Model.Fact.AtLeastZero(Poly.minus(p, Poly.of(1)))).drop_if(|f| known.contains(f))
    { ..d, facts: Unique.of(d.facts.concat(checks)), needs_claims: unsure.any(needs_claims) }
}

# How many claims return through each action, in terms of `left`, those that are out after the transaction. If some
# amounts are rounded, nobody can tell.
claims_left : Model.Deal, List(Model.Deal), List(Model.Kind) -> List({ name : Str, value : Poly, left : Str })
claims_left = |d, deals, kinds| match kinds.find_first(|k| Ok(k.name) == d.state).map_ok(|k| k.claim) {
    Ok(Ok(claim)) => {
        moves = deals.keep_if(|x| x.state == d.state).join_map(|x| x.moves.keep_if(|m| m.asset.key == claim).map(|m| {
            total = Poly.replace(m.amount.num, x.params.map(|n| { name: n, value: Poly.named("total ${n}") }))
            { round: m.round, returned: if m.into { total } else { Poly.negate(total) } }
        }))
        returned = moves.fold(Poly.zero, |sum, m| Poly.plus(sum, m.returned))
        left = "final ${claim}.supply"
        gone = Poly.minus(Poly.named("${claim}.supply"), Poly.named(left))
        if !moves.all(|m| m.round == Exact) { [] } else {
            Poly.vars(returned).keep_if(|name| Poly.linear_in(returned, name).factor == Poly.of(1)).map(|name| { name, left, value: Poly.minus(gone, Poly.linear_in(returned, name).rest) })
        }
    }
    _ => []
}

# A claim is only known by the state that it is a claim on.
claim_of : Syntax.Protocol, Model.Asset, List(Str), Syntax.Pos -> Try({}, Syntax.Error)
claim_of = |source, asset, states, at| match source.claims.find_first(|c| c.name == asset.key) {
    Ok(c) if !states.contains(c.of) => error(at, "`${c.name}` is a claim on a `${c.of}`, and nothing here says which one. Take the asset as a field or a parameter.")
    _ => Ok({})
}

genuine : Try(Model.Kind, err) -> List(Model.Fact)
genuine = |own| own.map_ok(|k| k.genuine) ?? []

base_reads : Try(Model.Kind, err) -> List(Model.Read)
base_reads = |own| own.map_ok(|k| k.reads) ?? []

# The names that an action gives.
locals : Syntax.Action -> List((Str, Syntax.Pos))
locals = |a| a.params.map(|p| (p.name, p.at)).concat(a.choices.map(|c| (c.name, a.at))).concat(a.body.join_map(|s| match s.what {
    Given(name, _, _) | Define(name, _) => [(name, s.at)]
    _ => []
}))

# A new state. If its staking is anyone's, it has `staking`.
creation : Scope, List(Model.Kind), Str, List(Syntax.Arg), Expr, Syntax.Pos -> Try(Model.Creation, Syntax.Error)
creation = |scope, kinds, name, args, staking, at| {
    fields = kinds.find_first(|k| k.name == name).map_ok(|k| k.fields) ?? []
    named = args.any(|x| x.name.is_ok())
    if !named and args.len() != fields.len() {
        return error(at, "`${name}` has ${fields.len().to_str()} fields, and ${args.len().to_str()} are given.")
    }
    for x in args.keep_if(|_| named) {
        match x.name {
            Err(_) => return error(at, "Name all fields of `${name}` or none.")
            Ok(n) if !fields.any(|f| f.name == n) => return error(at, "`${name}` has no field `${n}`.")
            Ok(n) if args.count_if(|y| y.name == Ok(n)) > 1 => return error(at, "`${n}` is given twice.")
            _ => {}
        }
    }
    s = scope.source.states.find_first(|x| x.name == name) ? |_| { at, message: "There is no state called `${name}`." }
    old = if scope.kind == Ok(name) { state_fields(scope.source, s)?.names } else { [] }
    slots = fields.map_with_index(|f, i| (f, i)).map_try(|(f, i)| {
        given = if named { args.find_first(|x| x.name == Ok(f.name)).map_err(|_| Missing) } else { args.get(i).map_err(|_| Missing) }
        match given {
            Ok(x) => eval(scope, x.value)
            # A field that is not given keeps its value.
            Err(_) => find(old, f.name).map_err(|_| { at, message: "`${f.name}` of the new `${name}` is missing." })
        }
    })?
    values = List.map2(fields, slots, |f, v| (f.name, v))
    stored = List.map2(fields, slots, |f, v| (f, v)).drop_if(|(f, _)| is_owner(s, f)).map_try(|(f, v)| {
        encode(scope.source, f.type, "${Model.variable(name)}.${f.name}", v, at)
    })?.join()
    for part in stored {
        match part {
            Computed(field, value) if Poly.mentions(value, "now") => return error(at, "`${field}` can't store the time, because a script only knows an interval. Take it as a parameter, and say `before` or `after` it.")
            _ => {}
        }
    }
    assets = held_assets({ ..scope, names: values.concat(scope.names) }, s)?.map(|h| { name: "${Model.variable(name)}.${h.label}", asset: h.asset })
    claim = scope.source.claims.find_first(|x| x.of == name).map_ok(|x| x.name).map_err(|_| NoClaim)
    Ok({ kind: name, slots: stored, assets, units: assets.concat(units(Model.variable(name), values)), holds: [], stake: stake(s, values, staking)?, claim, mark: mark(scope.source, s), head: head(scope.source, s) })
}

statement : Scope, List(Model.Kind), Model.Deal, Syntax.Statement -> Try((Model.Deal, Scope), Syntax.Error)
statement = |scope, kinds, d, s| match s.what {
    Require(e) => {
        facts = condition({ ..scope, transition: Bool.True }, e)?
        Ok(({ ..d, facts: d.facts.concat(facts) }, scope))
    }
    Define(name, e) => {
        v = eval(scope, e)?
        Ok((d, { ..scope, names: [(name, v)].concat(scope.names) }))
    }
    Becomes(from, to, args) => match kinds.find_first(|k| Model.variable(k.name) == to) {
        Ok(k) if d.state.map_ok(Model.variable) == Ok(from) => {
            old = kinds.find_first(|x| Ok(x.name) == d.state)
            tied = k.of.is_ok() or old.map_ok(|x| x.of.is_ok() or x.claim.is_ok()) == Ok(Bool.True)
            if Model.variable(k.name) != from and tied {
                return error(s.at, "`${from}` can't become `${to}`. States with claims, and those that belong to another one, stay of the same kind until they end.")
            }
            if Model.variable(k.name) != from and k.seal.is_ok() {
                return error(s.at, "Other states belong to a `${k.name}`, so only an action that starts with `new ${to}` can create one.")
            }
            c = creation(scope, kinds, k.name, args, Model.staking_of(from), s.at)?
            Ok((leads_to(d, Become(c), s.at)?, scope))
        }
        Ok(_) => error(s.at, "`${from}` is not the state this action changes.")
        Err(_) => error(s.at, "There is no state called `${to}`.")
    }
    # Read before the choices of an action, which may pick from it.
    Given(_, _, _) => Ok((d, scope))
    Flow(f) => match f.each {
        Ok(pick) => pay_each(scope, d, pick, f, s.at).map_ok(|next| (next, scope))
        Err(_) => flow(scope, kinds, d, f, s.at).map_ok(|next| (next, scope))
    }
}

# What everyone in a list gets. The amount only depends on them and on the state, so that nothing else
# has to be solved for it.
pay_each : Scope, Model.Deal, Syntax.Pick, { from : Syntax.End, to : Syntax.End, amount : Syntax.Amount, favors : Try(Str, [Exact]), .. }, Syntax.Pos -> Try(Model.Deal, Syntax.Error)
pay_each = |outer, d, pick, f, at| {
    { list, reads, scope } = each_in(outer, pick, at)?
    to = match (holder(scope, f.from, at)?, holder(scope, f.to, at)?) {
        (Anywhere, Someone(address)) => address
        _ => return error(at, "Only a flow from `anywhere` can pay each person in a list, and each has to be a Party.")
    }
    if d.facts.any(Model.is_paid) {
        return error(at, "An action can only pay everyone in one list.")
    }
    (asset, amount) = money(scope, f.amount, at)?
    own = d.state.map_ok(|k| "${Model.variable(k)}.") ?? "each."
    if [amount.num, amount.den].join_map(Poly.vars).any(|v| !["each.", own].any(|p| v.starts_with(p)) and !scope.source.params.any(|p| v == p.name or v.starts_with("${p.name}."))) {
        return error(at, "What each person gets can only depend on the state and on them.")
    }
    if f.favors.is_err() and !amount.is_whole() {
        return error(at, "This amount may not be a whole number. Say who gains the remainder, as in `rounding for ${pick.name}`.")
    }
    if f.favors.is_ok() and f.favors != Ok(pick.name) {
        return error(at, "Only whoever is paid can gain the remainder here: `rounding for ${pick.name}`.")
    }
    enough = Model.Fact.AtLeastZero(Poly.minus(Poly.times(Poly.named("each paid"), amount.den), amount.num))
    Ok({ ..d, facts: d.facts.append(Model.Fact.Every({ list, reads, facts: [enough], paid: Ok({ to, asset }) })) })
}

leads_to : Model.Deal, Model.Next, Syntax.Pos -> Try(Model.Deal, Syntax.Error)
leads_to = |d, next, at| match d.next {
    Stay => Ok({ ..d, next })
    _ => error(at, "`${d.action}` already says what becomes of `${d.state.map_ok(Model.variable) ?? "it"}`.")
}

money : Scope, Syntax.Amount, Syntax.Pos -> Try((Model.Asset, Ratio), Syntax.Error)
money = |scope, amount, at| match amount {
    Of(n, a) => {
        ratio = number(scope, n)?
        match eval(scope, a)? {
            AssetOf(x) => Ok((x, Ratio.simplify(ratio)))
            _ => error(at, "`${Syntax.Exp.show(a)}` is not an asset.")
        }
    }
    Whole(e) => match eval(scope, e)? {
        Money(x, ratio) => Ok((x, Ratio.simplify(ratio)))
        _ => error(at, "I expected an amount of some asset, such as `n asset`.")
    }
    Rest => error(at, "Say how much the payment must cover, as in `lot.money money`.")
}

flow : Scope, List(Model.Kind), Model.Deal, { from : Syntax.End, to : Syntax.End, amount : Syntax.Amount, favors : Try(Str, [Exact]), .. }, Syntax.Pos -> Try(Model.Deal, Syntax.Error)
flow = |scope, kinds, d, f, at| {
    from = holder(scope, f.from, at)?
    to = holder(scope, f.to, at)?
    (asset, amount) = match (f.amount, from, to) {
        (Rest, State(k), Anywhere) if d.side == Ok(k) => return Ok(d)
        (Rest, State(k), Anywhere) if d.state == Ok(k) => return leads_to(d, End(Err(Anywhere)), at)
        (Rest, State(k), Someone(address)) if d.state == Ok(k) => return leads_to(d, End(Ok(address)), at)
        (Rest, State(k), Someone(_)) => return error(at, "`${Model.variable(k)}` ends beside another state, so its rest can only go `anywhere`.")
        (Rest, _, _) => return error(at, "Only a state has a `rest` to give, `anywhere` or to a party.")
        _ => money(scope, f.amount, at)?
    }
    names : Syntax.End, Holder -> List(Str)
    names = |end, h| match (end, h) {
        (_, Anywhere) => ["anywhere", scope.approver]
        (New(name, _), _) => [name]
        (Party(e), _) => [Syntax.Exp.show(e)]
    }
    receiver = match f.favors {
        Ok(who) if names(f.to, to).contains(who) => Ok(Up)
        Ok(who) if names(f.from, from).contains(who) => Ok(Down)
        Ok(_) => error(at, "The remainder can only go to one end of the flow.")
        Err(_) => if amount.is_whole() { Ok(Exact) } else { error(at, "This amount may not be a whole number. Say who gains the remainder, as in `rounding for pool`.") }
    }
    round = receiver?
    if round == Exact and Poly.mentions(amount.num, "now") {
        return error(at, "This amount changes with time, and a script only knows an interval. Say who gains the difference, as in `rounding for pool`.")
    }
    listed = |kind_name, assets| if assets.any(|x| x.key == asset.key) {
        Ok({})
    } else {
        name = Model.variable(kind_name)
        error(at, "`${name}` doesn't say that it can hold this asset. Add it to the `holds` of `${kind_name}`.")
    }
    of_kind = |name, assets| kinds.find_first(|k| Ok(k.name) == name).map_ok(assets) ?? []
    lists = |k| k.holds.map(|h| h.asset).concat(tokens(k))
    move = |into| { asset, into, amount, round }
    # A state that has just changed still moves its own assets, but hands out its new claims.
    onto = |deal_so_far, kind_name, into| match deal_so_far.next {
        Become(c) if c.kind == kind_name and deal_so_far.state != Ok(kind_name) => {
            if c.claim != Ok(asset.key) {
                listed(kind_name, c.assets.map(|a| a.asset).concat(of_kind(d.state, lists)))?
                Ok({ ..deal_so_far, moves: deal_so_far.moves.append(move(into)) })
            } else if round == Exact {
                Ok({ ..deal_so_far, next: Become({ ..c, holds: c.holds.append(move(into)) }) })
            } else {
                error(at, "A new state can only issue a whole number of claims.")
            }
        }
        _ => match deal_so_far.creates.find_first_index(|c| c.kind == kind_name) {
            # All it holds is released, so nothing limits what leaves it.
            _ if deal_so_far.side == Ok(kind_name) and !into => Ok(deal_so_far)
            Ok(i) => {
                created = deal_so_far.creates.get(i).map_ok(|c| c.assets.map(|a| a.asset)) ?? []
                listed(kind_name, created.concat(of_kind(Ok(kind_name), tokens)))?
                Ok({ ..deal_so_far, creates: deal_so_far.creates.update(i, |c| { ..c, holds: c.holds.append(move(into)) }) ?? [] })
            }
            Err(_) => if deal_so_far.state == Ok(kind_name) {
                listed(kind_name, of_kind(d.state, lists))?
                Ok({ ..deal_so_far, moves: deal_so_far.moves.append(move(into)) })
            } else {
                error(at, "`${kind_name}` is not a state of this action.")
            }
        }
    }
    given = match from {
        State(k) => onto(d, k, Bool.False)?
        Anywhere => match to {
            Anywhere => return error(at, "No script checks either end of this flow. One of them has to be a state, or a person other than the one who approves.")
            _ => d
        }
        _ => return error(at, "Value can only come from `anywhere` or from a state.")
    }
    match to {
        Anywhere => Ok(given)
        State(k) => onto(given, k, Bool.True)
        Someone(address) => Ok({ ..given, payments: given.payments.append({ to: address, asset, amount, round, made: Err(Nothing) }) })
        Fresh(k, args) if kinds.any(|x| x.name == k and x.of.is_ok()) => {
            whole = kinds.find_first(|x| kinds.any(|y| y.name == k and y.of == Ok(x.name)) and d.state == Ok(x.name)) ? |_| {
                at,
                message: "Only an action on the state that `${k}` belongs to can create one.",
            }
            if given.payments.any(|p| p.made.is_ok()) {
                return error(at, "An action can only create one `${k}`, with one flow.")
            }
            seal = whole.seal ? |_| { at, message: "`${whole.name}` has no seal." }
            made = creation(scope, kinds, k, args, Model.picked_for(k), at)?
            listed(k, made.assets.map(|a| a.asset))?
            address = script_address(k, made)
            one = Ratio.of(Poly.of(1))
            Ok({
                ..given,
                moves: given.moves.append({ asset: seal, into: Bool.False, amount: one, round: Exact }),
                payments: [{ to: address, asset, amount, round, made: Ok(made) }, { to: address, asset: seal, amount: one, round: Exact, made: Ok(made) }].concat(given.payments),
            })
        }
        # Beside a state that is spent, a new one is paid for like a party, before any party.
        Fresh(k, args) if d.state.is_ok() => {
            c = creation(scope, kinds, k, args, Model.picked_for(k), at)?
            if c.claim.is_ok() {
                return error(at, "A `${k}` has claims, so only an action that starts with `new ${Model.variable(k)}` can create one.")
            }
            others = given.payments.join_map(|p| p.made.map_ok(|m| [m]) ?? [])
            if !others.is_empty() and others.append(c).any(|m| !m.slots.is_empty()) {
                return error(at, "An action can only create one `${k}` with fields, with one flow.")
            }
            listed(k, c.assets.map(|a| a.asset))?
            Ok({ ..given, payments: [{ to: script_address(k, c), asset, amount, round, made: Ok(c) }].concat(given.payments) })
        }
        Fresh(k, _) if given.creates.any(|c| c.kind == k) => {
            name = Model.variable(k)
            error(at, "`new ${name}` would create a second `${k}`. To put more in the first one, write `-> ${name}`.")
        }
        Fresh(k, args) => {
            c = creation(scope, kinds, k, args, Model.picked_for(k), at)?
            onto({ ..given, creates: given.creates.append(c) }, k, Bool.True)
        }
    }
}

script_address : Str, Model.Creation -> Expr
script_address = |kind_name, c| Expr.constr(0, [Expr.Free("script:${kind_name}"), c.stake])
