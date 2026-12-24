# Gives each declaration of a protocol its meaning.

import Data
import Expr
import Int
import Model
import Poly
import Prim
import Ratio
import Syntax

Elab :: [].{
    protocol : Syntax.Protocol -> Try(Model.Protocol, Syntax.Error)
    protocol = |source| {
        params = decode_all(source, source.params, |k| Expr.Free("param:${k.to_str()}"), "")?
        base = { source, names: params.names, kind: Err(NoState), caller: "caller" }
        kinds = source.states.map_try(|s| kind(base, s))?
        deals = source.actions.map_try(|a| deal(base, kinds, a))?
        Ok({ name: source.name, params: source.params, param_reads: params.reads, kinds, deals })
    }

    ## The kind of state that a promise talks about: the first one it names, by itself or by its
    ## claim.
    subject : Model.Protocol, Syntax.Exp -> Try(Model.Kind, [NoSubject])
    subject = |p, e| {
        named = Syntax.Exp.names(e)
        p.kinds.find_first(|k| named.any(|n| n == Model.variable(k.name) or Ok(n) == k.claim)).map_err(|_| NoSubject)
    }

    ## The meaning of an expression in a promise about a kind of state. `given` names the
    ## parameters of an action.
    in_promise : Syntax.Protocol, Model.Protocol, Str, List((Str, Str)), Syntax.Exp -> Try(Model.Val, Syntax.Error)
    in_promise = |source, p, kind_name, given, e| eval(promise_scope(source, p, kind_name, given)?, e)

    ## Who a promise says can act.
    approver : Syntax.Protocol, Model.Protocol, Str, Syntax.Exp -> Try(Model.Approval, Syntax.Error)
    approver = |source, p, kind_name, e| approval(promise_scope(source, p, kind_name, [])?, e)
}

Scope : {
    source : Syntax.Protocol,
    names : List((Str, Model.Val)),
    kind : Try(Str, [NoState]),
    # How the source calls the person who submits the transaction.
    caller : Str,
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
    Ok({ source, names: arguments.concat(own).concat(states).concat(params.names), kind: Ok(kind_name), caller: "caller" })
}

# ---- storage ----

Decoded : { names : List((Str, Model.Val)), reads : List(Model.Read), used : U64 }

decode_all : Syntax.Protocol, List(Syntax.Param), (U64 -> Expr), Str -> Try(Decoded, Syntax.Error)
decode_all = |source, fields, slot, prefix| {
    var $names = []
    var $reads = []
    var $used = 0
    for f in fields {
        start = $used
        d = decode(source, f.type, |k| slot(start + k), prefix.concat(f.name), f.at)?
        $names = $names.append((f.name, d.val))
        $reads = $reads.concat(d.reads)
        $used = $used + d.used
    }
    Ok({ names: $names, reads: $reads, used: $used })
}

decode : Syntax.Protocol, Syntax.Type, (U64 -> Expr), Str, Syntax.Pos -> Try({ val : Model.Val, reads : List(Model.Read), used : U64 }, Syntax.Error)
decode = |source, type, slot, path, at| {
    int = |k, name| { name, expr: Expr.as_int(slot(k)) }
    asset = { key: path, policy: Expr.as_bytes(slot(0)), name: Expr.as_bytes(slot(1)) }
    inner = |suffix| { ..asset, key: "${path}.${suffix}" }
    one = |val| Ok({ val, reads: [], used: 1 })
    match type {
        ListOf(item, _) => one(Model.Val.Items(Expr.as_list(slot(0)), item))
        Named("Int") | Named("Time") | Named("Duration") => Ok({ val: Model.Val.Num(Ratio.named(path)), reads: [int(0, path)], used: 1 })
        Named("Party") => one(Model.Val.Party(slot(0)))
        Named("Owner") => one(Model.Val.Owner(slot(0)))
        Named("Key") => one(Model.Val.Key(slot(0)))
        Named("Bytes") => one(Model.Val.Raw(slot(0)))
        Named("Asset") => Ok({ val: Model.Val.AssetOf(asset), reads: [], used: 2 })
        Named("Money") => {
            amount = "${path}.amount"
            Ok({ val: Model.Val.Money(inner("asset"), Ratio.named(amount)), reads: [int(2, amount)], used: 3 })
        }
        Named("Price") => {
            price = Ratio.over(Ratio.named("${path}.num"), Ratio.named("${path}.den"))
            Ok({ val: Model.Val.Price(inner("asset"), price), reads: [int(2, "${path}.num"), int(3, "${path}.den")], used: 4 })
        }
        Named("Fraction") => {
            part = Ratio.over(Ratio.named("${path}.num"), Ratio.named("${path}.den"))
            Ok({ val: Model.Val.Num(part), reads: [int(0, "${path}.num"), int(1, "${path}.den")], used: 2 })
        }
        Named(name) => match source.types.find_first(|t| t.name == name) {
            Ok(record) => {
                d = decode_all(source, record.fields, slot, "${path}.")?
                Ok({ val: Model.Val.Group(d.names), reads: d.reads, used: d.used })
            }
            Err(_) => error(at, "I don't know the type `${name}`.")
        }
    }
}

# The slots that store a value of a type. `path` names it the way `decode` does.
encode : Syntax.Protocol, Syntax.Type, Str, Model.Val, Syntax.Pos -> Try(List(Model.Slot), Syntax.Error)
encode = |source, type, path, v, at| {
    of_asset = |a| [Stored(Expr.from_bytes(a.policy)), Stored(Expr.from_bytes(a.name))]
    match (type, v) {
        (Named("Int"), Num(r)) | (Named("Time"), Num(r)) | (Named("Duration"), Num(r)) => {
            if r.is_whole() { Ok([Computed(path, r.num)]) } else { error(at, "`${path}` may not be a whole number. Take it as a parameter, and `require` how it is rounded.") }
        }
        (Named("Fraction"), Num(r)) => Ok([Computed("${path}.num", r.num), Computed("${path}.den", r.den)])
        (Named("Party"), Party(e)) | (Named("Owner"), Owner(e)) | (Named("Key"), Key(e)) | (Named("Bytes"), Raw(e)) => Ok([Stored(e)])
        (ListOf(_, _), Items(e, _)) => Ok([Stored(Expr.Call(Prim.list_data, [e]))])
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
    offset = if source.claims.any(|c| c.of == s.name) { 1 } else { 0 }
    stored = s.fields.drop_if(|f| is_owner(s, f))
    d = decode_all(source, stored, |i| Expr.Item(Expr.Free("${own}.slots"), i + offset), "${own}.")?
    owners = s.fields.keep_if(|f| is_owner(s, f)).map(|f| (f.name, Model.Val.Owner(Expr.Free("${own}.owner"))))
    Ok({ ..d, names: owners.concat(d.names) })
}

is_owner : Syntax.State, Syntax.Param -> Bool
is_owner = |s, f| s.staked == Ok(f.name) and match f.type {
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
    value = Expr.Free("${own}.value")
    amounts = holds.map(|h| {
        name: "${own}.${h.label}",
        expr: Expr.Call(Prim.lookup_coin, [h.asset.policy, h.asset.name, value]),
    })
    supply = match claim {
        Ok(c) => {
            held = Expr.Call(Prim.lookup_coin, [Expr.Free("hash:${s.name}"), Expr.Free("${own}.id"), value])
            [{ name: "${c}.supply", expr: Expr.Call(Prim.subtract, [Expr.int(Model.whole_supply), held]) }]
        }
        Err(_) => []
    }
    known = {
        name: s.name,
        fields: s.fields,
        holds,
        claim,
        stake: stake(s, d.names)?,
        owner: s.fields.find_first(|f| is_owner(s, f)).map_ok(|f| f.name).map_err(|_| InDatum),
        invariants: [],
        reads: d.reads.concat(amounts).concat(supply),
    }
    inside = { ..scope, kind: Ok(s.name), names: [(own, Model.Val.StateOf(s.name))].concat(scope.names) }
    invariants = s.invariants.map_try(|e| condition(inside, e))?.join()
    Ok({ ..known, invariants })
}

# The assets whose amounts matter in a state, given the values of its fields.
held_assets : Scope, Syntax.State -> Try(List({ label : Str, asset : Model.Asset }), Syntax.Error)
held_assets = |scope, s| s.holds.map_try(|e| {
    label = match e {
        Name(x, _) => x
        Dot(_, f, _) => f
        _ => ""
    }
    match eval(scope, e)? {
        AssetOf(a) => Ok({ label, asset: a })
        Money(a, _) => Ok({ label, asset: a })
        _ => error(Syntax.Exp.pos(e), "A state can only hold assets, and `${Syntax.Exp.show(e)}` is not one.")
    }
})

# The staking part of the address of a state, given the values of its fields.
stake : Syntax.State, List((Str, Model.Val)) -> Try(Expr, Syntax.Error)
stake = |s, values| match s.staked {
    Err(_) => Ok(Expr.data(Data.Constr(1, [])))
    Ok(name) => match find(values, name) {
        Ok(Party(address)) => Ok(Expr.field(address, 1))
        Ok(Owner(cred)) => Ok(Expr.constr(0, [Expr.constr(0, [cred])]))
        _ => error(s.at, "`${name}` should be a field of `${s.name}` of type Party or Owner.")
    }
}

claim_asset : Str, Str -> Model.Asset
claim_asset = |claim, state| {
    key: claim,
    policy: Expr.Free("hash:${state}"),
    name: Expr.Free("${Model.variable(state)}.id"),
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
    Name(name, at) => match find(scope.names, name) {
        Ok(v) => Ok(v)
        Err(_) => {
            if name == "ada" {
                return Ok(Model.Val.AssetOf({ key: "ada", policy: Expr.bytes([]), name: Expr.bytes([]) }))
            }
            match scope.source.claims.find_first(|c| c.name == name) {
                Ok(c) => return Ok(Model.Val.AssetOf(claim_asset(c.name, c.of)))
                Err(_) => {}
            }
            match scope.source.lets.find_first(|l| l.name == name and l.params.is_empty()) {
                Ok(l) => eval(scope, l.body)
                Err(_) => error(at, "I don't know what `${name}` is.")
            }
        }
    }
    Apply(name, args, at) => match scope.source.lets.find_first(|l| l.name == name) {
        Ok(l) if l.params.len() == args.len() => {
            values = args.map_try(|a| eval(scope, a))?
            eval({ ..scope, names: List.map2(l.params, values, |p, v| (p, v)).concat(scope.names) }, l.body)
        }
        Ok(l) => error(at, "`${name}` takes ${l.params.len().to_str()} arguments.")
        Err(_) => error(at, "I don't know the function `${name}`.")
    }
    Dot(Name(claim, _), "supply", _) if scope.source.claims.any(|c| c.name == claim) => {
        Ok(Model.Val.Num(Ratio.named("${claim}.supply")))
    }
    Dot(inner, f, at) => {
        v = eval(scope, inner)?
        missing = error(at, "`${Syntax.Exp.show(inner)}` has no `${f}`.")
        match v {
            StateOf(name) => {
                state = scope.source.states.find_first(|s| s.name == name)
                holds = state.map_ok(|s| s.holds) ?? []
                held = holds.any(|h| match h {
                    Name(x, _) => x == f
                    Dot(_, x, _) => x == f
                    _ => Bool.False
                })
                if held {
                    Ok(Model.Val.Num(Ratio.named("${Model.variable(name)}.${f}")))
                } else {
                    match find(scope.names, f) {
                        Ok(x) => Ok(x)
                        Err(_) => missing
                    }
                }
            }
            Money(a, amount) => match f {
                "asset" => Ok(Model.Val.AssetOf(a))
                "amount" => Ok(Model.Val.Num(amount))
                _ => missing
            }
            Price(a, _) if f == "asset" => Ok(Model.Val.AssetOf(a))
            Group(fields) => match find(fields, f) {
                Ok(x) => Ok(x)
                Err(_) => missing
            }
            _ => missing
        }
    }
    Total(Dot(Name(action, _), param, _), _) => Ok(Model.Val.Num(Ratio.named("total ${action}.${param}")))
    Total(_, at) => error(at, "`total` sums a parameter of an action, as in `total sell.n`.")
    Final(inner, at) => match eval(scope, inner)? {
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
        clash = error(at, "I can't compute `${Syntax.Exp.show(a)} ${op} ${Syntax.Exp.show(b)}`.")
        match (x, y) {
            (Num(p), Num(q)) => match op {
                "+" => Ok(Model.Val.Num(Ratio.plus(p, q)))
                "-" => Ok(Model.Val.Num(Ratio.minus(p, q)))
                "*" => Ok(Model.Val.Num(Ratio.times(p, q)))
                "/" => Ok(Model.Val.Num(Ratio.over(p, q)))
                "<=" => Ok(at_least(Ratio.excess(q, p)))
                ">=" => Ok(at_least(Ratio.excess(p, q)))
                "<" => Ok(at_least(Poly.minus(Ratio.excess(q, p), Poly.of(1))))
                ">" => Ok(at_least(Poly.minus(Ratio.excess(p, q), Poly.of(1))))
                "==" => Ok(Model.Val.Truth([Model.Fact.IsZero(Ratio.excess(p, q))]))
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
            _ => clash
        }
    }
}

at_least : Poly -> Model.Val
at_least = |p| Model.Val.Truth([Model.Fact.AtLeastZero(p)])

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
        parts = members.map_try(|m| approval(scope, m))?
        keys = parts.join_map(|p| match p {
            Signature(k) => [k]
            _ => []
        })
        credentials = parts.join_map(|p| match p {
            Signature(k) => [Expr.constr(0, [k])]
            Credential(c) => [c]
            OutOf(_, _, _) => []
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
        _ => error(Syntax.Exp.pos(e), "`${Syntax.Exp.show(e)}` can't approve anything. It should be a Party, an Owner or a Key.")
    }
}

# ---- actions ----

Holder : [Caller, State(Str), Fresh(Str, List(Syntax.Arg)), Someone(Expr)]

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
        if text == "caller" or text == scope.caller {
            return Ok(Caller)
        }
        match eval(scope, e)? {
            StateOf(kind_name) => Ok(State(kind_name))
            Party(address) => Ok(Someone(address))
            _ => error(at, "Value can only move between the caller, a party and a state of this protocol, and `${text}` is none of these.")
        }
    }
}

is_amount : Syntax.Type -> Bool
is_amount = |type| match type {
    Named("Int") => Bool.True
    _ => Bool.False
}

# The states an action finds, which are those it mentions before creating one of the same kind.
mentioned : List(Model.Kind), Syntax.Action -> List(Str)
mentioned = |kinds, a| {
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
            Ends(v, _) => ([v], [])
            _ => ([], [])
        }
        { used: acc.used.concat(uses.drop_if(|v| acc.made.contains(v))), made: acc.made.concat(makes) }
    })
    kinds.map(|k| k.name).keep_if(|k| found.used.contains(Model.variable(k)))
}

deal : Scope, List(Model.Kind), Syntax.Action -> Try(Model.Deal, Syntax.Error)
deal = |base, kinds, a| {
    states = mentioned(kinds, a)
    state : Try(Str, [Creates])
    state = match states {
        [] => Err(Creates)
        [one] => Ok(one)
        _ => return error(a.at, "`${a.name}` uses several states at once: ${states->Str.join_with(", ")}. Split it so that each action changes one state.")
    }
    own = kinds.find_first(|k| Ok(k.name) == state)
    own_fields = match base.source.states.find_first(|s| Ok(s.name) == state) {
        Ok(s) => state_fields(base.source, s)?.names
        Err(_) => []
    }
    state_names = kinds.map(|k| (Model.variable(k.name), Model.Val.StateOf(k.name)))
    param_name = |name| "${a.name}.${name}"
    # An `Int` is an amount that the script infers from what moves. Values of other types are read
    # where the transaction shows them.
    amounts = a.params.keep_if(|p| is_amount(p.type))
    given = a.params.drop_if(|p| is_amount(p.type)).map_try(|p| {
        d = decode(base.source, p.type, |k| Expr.Free("arg:${p.name}:${k.to_str()}"), param_name(p.name), p.at)?
        Ok({ name: p.name, val: d.val, reads: d.reads })
    })?
    params = amounts.map(|p| (p.name, Model.Val.Num(Ratio.named(param_name(p.name))))).concat(given.map(|g| (g.name, g.val)))
    outer = {
        ..base,
        kind: state.map_err(|_| NoState),
        names: params.concat(own_fields).concat(state_names).concat(base.names),
        caller: match a.by {
            [one] => Syntax.Exp.show(one)
            _ => "caller"
        },
    }
    facts = a.body.map_try(|s| match s.what {
        Given(name, type, from) => {
            asset = match eval(outer, from)? {
                AssetOf(x) => x
                _ => return error(s.at, "`${Syntax.Exp.show(from)}` should be the asset that marks the source.")
            }
            output = Expr.Free("fact:${name}")
            d = decode(base.source, type, |k| Expr.Item(Expr.as_list(Expr.field(Expr.Item(output, 2), 0)), k), name, s.at)?
            held = { name: "fact:${name}", expr: Expr.Call(Prim.lookup_coin, [asset.policy, asset.name, Expr.as_value(Expr.Item(output, 1))]) }
            Ok([{ name, type, holder: asset, val: d.val, reads: d.reads.append(held), genuine: Model.Fact.AtLeastZero(Poly.minus(Poly.named(held.name), Poly.of(1))) }])
        }
        _ => Ok([])
    })?.join()
    informed = { ..outer, names: facts.map(|f| (f.name, f.val)).concat(outer.names) }
    chosen = a.choices.map_try(|c| match eval(informed, c.from)? {
        Items(list, type) => {
            element = Expr.at(list, Expr.Free("hint:${c.name}"))
            slot = |k| if Syntax.Type.is_plain(type) { element } else { Expr.Item(Expr.as_list(element), k) }
            d = decode(base.source, type, slot, c.name, a.at)?
            Ok({ name: c.name, val: d.val, reads: d.reads })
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
        choices: a.choices.map(|c| c.name),
        given: facts.map(|f| { name: f.name, type: f.type, holder: f.holder }),
        facts: approvals.map(|p| Model.Fact.Approved(p)).concat(before).concat(after).concat(facts.map(|f| f.genuine)),
        moves: [],
        payments: [],
        next: Stay,
        creates: [],
        reads: base_reads(own).concat(chosen.concat(given).join_map(|c| c.reads)).concat(facts.join_map(|f| f.reads)),
    }
    (finished, _) = a.body.fold_try((start, scope), |(d, s), step| statement(s, kinds, d, step))?
    Ok(finished)
}

base_reads : Try(Model.Kind, err) -> List(Model.Read)
base_reads = |own| own.map_ok(|k| k.reads) ?? []

creation : Scope, List(Model.Kind), Str, List(Syntax.Arg), Syntax.Pos -> Try(Model.Creation, Syntax.Error)
creation = |scope, kinds, name, args, at| {
    fields = kinds.find_first(|k| k.name == name).map_ok(|k| k.fields) ?? []
    named = args.any(|x| x.name.is_ok())
    if !named and args.len() != fields.len() {
        return error(at, "`${name}` has ${fields.len().to_str()} fields, and ${args.len().to_str()} are given.")
    }
    slots = fields.map_with_index(|f, i| (f, i)).map_try(|(f, i)| {
        given = if named { args.find_first(|x| x.name == Ok(f.name)).map_err(|_| Missing) } else { args.get(i).map_err(|_| Missing) }
        match given {
            Ok(x) => eval(scope, x.value)
            # A field that is not given keeps its value.
            Err(_) => if scope.kind == Ok(name) { eval(scope, Syntax.Exp.Name(f.name, at)) } else { error(at, "`${f.name}` of the new `${name}` is missing.") }
        }
    })?
    values = List.map2(fields, slots, |f, v| (f.name, v))
    s = scope.source.states.find_first(|x| x.name == name) ? |_| { at, message: "There is no state called `${name}`." }
    staking = stake(s, values)?
    stored = List.map2(fields, slots, |f, v| (f, v)).drop_if(|(f, _)| is_owner(s, f)).map_try(|(f, v)| {
        encode(scope.source, f.type, "${Model.variable(name)}.${f.name}", v, at)
    })?.join()
    assets = held_assets({ ..scope, names: values.concat(scope.names) }, s)?.map(|h| { name: "${Model.variable(name)}.${h.label}", asset: h.asset })
    claim = scope.source.claims.find_first(|x| x.of == name).map_ok(|x| x.name).map_err(|_| NoClaim)
    Ok({ kind: name, slots: stored, assets, holds: [], stake: staking, claim })
}

statement : Scope, List(Model.Kind), Model.Deal, Syntax.Statement -> Try((Model.Deal, Scope), Syntax.Error)
statement = |scope, kinds, d, s| match s.what {
    Require(e) => {
        facts = condition(scope, e)?
        Ok(({ ..d, facts: d.facts.concat(facts) }, scope))
    }
    Define(name, e) => {
        v = eval(scope, e)?
        Ok((d, { ..scope, names: [(name, v)].concat(scope.names) }))
    }
    Becomes(from, to, args) => match kinds.find_first(|k| Model.variable(k.name) == to) {
        Ok(k) if d.state.map_ok(Model.variable) == Ok(from) => {
            c = creation(scope, kinds, k.name, args, s.at)?
            Ok(({ ..d, next: Become(c) }, scope))
        }
        Ok(_) => error(s.at, "`${from}` is not the state this action changes.")
        Err(_) => error(s.at, "There is no state called `${to}`.")
    }
    Ends(_, label) => {
        next = match d.next {
            End(_, whom) => End(label, whom)
            _ => End(label, Err(ToCaller))
        }
        Ok(({ ..d, next }, scope))
    }
    # Read before the choices of an action, which may pick from it.
    Given(_, _, _) => Ok((d, scope))
    Flow(f) => {
        from = holder(scope, f.from, s.at)?
        to = holder(scope, f.to, s.at)?
        flow(scope, kinds, d, from, to, f, s.at).map_ok(|next| (next, scope))
    }
}

flow : Scope, List(Model.Kind), Model.Deal, Holder, Holder, { amount : Syntax.Amount, favors : Try(Str, [Exact]), .. }, Syntax.Pos -> Try(Model.Deal, Syntax.Error)
flow = |scope, kinds, d, from, to, f, at| {
    (asset, amount) = match f.amount {
        Of(n, a) => {
            ratio = number(scope, n)?
            match eval(scope, a)? {
                AssetOf(x) => (x, ratio)
                _ => return error(at, "`${Syntax.Exp.show(a)}` is not an asset.")
            }
        }
        Whole(e) => match eval(scope, e)? {
            Money(x, ratio) => (x, ratio)
            _ => return error(at, "I expected an amount of some asset, such as `n asset`.")
        }
        Rest => return match (from, to) {
            (State(_), Caller) => Ok({ ..d, next: End("Ended", Err(ToCaller)) })
            (State(_), Someone(address)) => Ok({ ..d, next: End("Ended", Ok(address)) })
            _ => error(at, "Only a state has a `rest` to give, to the caller or to a party.")
        }
    }
    names = |h| match h {
        Caller => ["caller", scope.caller]
        State(k) => [Model.variable(k)]
        Fresh(k, _) => [Model.variable(k)]
        Someone(_) => []
    }
    receiver = match f.favors {
        Ok(who) if names(to).contains(who) => Ok(Up)
        Ok(who) if names(from).contains(who) => Ok(Down)
        # A party is not known by name here, so favoring neither end means favoring the party.
        Ok(_) => match (from, to) {
            (_, Someone(_)) => Ok(Up)
            _ => error(at, "The remainder can only go to one end of the flow.")
        }
        Err(_) => if amount.is_whole() { Ok(Exact) } else { error(at, "This amount may not be a whole number. Say who gains the remainder, as in `rounding for pool`.") }
    }
    round = receiver?
    move = |into| { asset, into, amount, round }
    # A state that has just changed still moves its own assets, but hands out its new claims.
    onto = |deal_so_far, kind_name, into| match deal_so_far.next {
        Become(c) if c.kind == kind_name and deal_so_far.state != Ok(kind_name) => {
            if c.claim != Ok(asset.key) {
                Ok({ ..deal_so_far, moves: deal_so_far.moves.append(move(into)) })
            } else if round == Exact {
                Ok({ ..deal_so_far, next: Become({ ..c, holds: c.holds.append(move(into)) }) })
            } else {
                error(at, "A new state can only issue a whole number of claims.")
            }
        }
        _ => match deal_so_far.creates.find_first_index(|c| c.kind == kind_name) {
            Ok(i) => Ok({ ..deal_so_far, creates: deal_so_far.creates.update(i, |c| { ..c, holds: c.holds.append(move(into)) }) ?? [] })
            Err(_) => if deal_so_far.state == Ok(kind_name) {
                Ok({ ..deal_so_far, moves: deal_so_far.moves.append(move(into)) })
            } else {
                error(at, "`${kind_name}` is not a state of this action.")
            }
        }
    }
    given = match from {
        State(k) => onto(d, k, Bool.False)?
        Caller => d
        _ => return error(at, "Value can only leave the caller or a state.")
    }
    match to {
        Caller => Ok(given)
        State(k) => onto(given, k, Bool.True)
        Someone(address) => Ok({ ..given, payments: given.payments.append({ to: address, asset, amount, round }) })
        # Beside a state that is spent, a new one is paid for like a party. The payment's mark takes
        # the place of its datum.
        Fresh(k, args) if d.state.is_ok() => {
            c = creation(scope, kinds, k, args, at)?
            if !c.slots.is_empty() or c.claim.is_ok() or d.state != Ok(k) {
                return error(at, "Only a `${Model.variable(k)}` without fields or claims can be created here.")
            }
            address = Expr.constr(0, [Expr.constr(1, [Expr.from_bytes(Expr.Free("hash:${k}"))]), c.stake])
            Ok({ ..given, payments: given.payments.append({ to: address, asset, amount, round }) })
        }
        Fresh(k, args) => {
            c = creation(scope, kinds, k, args, at)?
            onto({ ..given, creates: given.creates.append(c) }, k, Bool.True)
        }
    }
}
