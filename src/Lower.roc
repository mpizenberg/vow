# From rules to scripts: where each quantity is read in the transaction, and what is compared.

import Const
import Data
import Elab
import Expr
import Gen
import Int
import Model
import Poly
import Prim
import Ratio
import Rule
import Syntax
import Tighten
import Uplc

Lower :: [].{
    # A way through a script, with what its redeemer must supply, by name:
    # `own` is the position of the state's input, `sign:k` of an approval, `pay:k` of a payment's
    # output, `ref:q` of what publishes the fact `q`, `seed` of the input that names a new state, `new` of its output. Names that start with
    # `arg:` are parts of typed parameters.
    Case : { rule : Rule.Rule, hints : List(Str) }

    Script : { kind : Model.Kind, code : List(U8), hash : List(U8), spends : List(Lower.Case), mints : List(Lower.Case) }

    ## Compiles every kind of state. Parameters are given as the slots they would take in a datum.
    scripts : Model.Protocol, List(Data) -> Try(List(Lower.Script), Syntax.Error)
    scripts = |protocol, params| {
        var $done = []
        var $left = protocol.kinds
        while !$left.is_empty() {
            ready = $left.find_first(|k| needs(protocol, k).all(|n| $done.any(|s| s.kind.name == n)))
            match ready {
                Ok(k) => {
                    built = script(protocol, params, $done, k)?
                    $done = $done.append(built)
                    $left = $left.drop_if(|x| x.name == k.name)
                }
                Err(_) => return Err({ at: { line: 1, col: 1 }, message: "The states ${$left.map(|k| k.name)->Str.join_with(", ")} turn into each other, which is not supported yet." })
            }
        }
        Ok($done)
    }

    ## The redeemer that takes case `index` of `cases` with the given hints.
    redeemer : List(Lower.Case), U64, List(Data) -> Data
    redeemer = |cases, index, hints| match (cases.len(), hints) {
        (1, [one]) => one
        (1, _) => Data.Array(hints)
        _ => Data.Constr(index, hints)
    }

    ## A shorter way to compute a polynomial: common factors are multiplied once.
    arrange : Poly, (Str -> Expr) -> Expr
    arrange = |p, read| {
        match Poly.as_constant(p) {
            Ok(n) => return Expr.Lit(Const.CInt(n))
            Err(_) => {}
        }
        names = Poly.vars(p)
        match names.find_first(|v| p.terms.all(|t| t.vars.contains(v))) {
            Ok(v) => return times(read(v), Lower.arrange(Poly.divide(p, Poly.named(v)) ?? Poly.zero, read))
            Err(_) => {}
        }
        splits = names.keep_if(|v| Poly.degree(p, v) == 1).map(|v| {
            part = Poly.linear_in(p, v)
            { v, factor: part.factor, rest: part.rest }
        })
        exact = splits.find_first(|s| !is_unit(s.factor) and Poly.divide(s.rest, s.factor).is_ok())
        match exact {
            Ok(s) => {
                other = Poly.plus(Poly.named(s.v), Poly.divide(s.rest, s.factor) ?? Poly.zero)
                return times(Lower.arrange(s.factor, read), Lower.arrange(other, read))
            }
            Err(_) => {}
        }
        # Otherwise take out the variable that appears most often.
        best = splits.fold(Err(None), |found, s| match found {
            Ok(b) if b.factor.terms.len() >= s.factor.terms.len() => found
            _ => if s.factor.terms.len() > 1 { Ok(s) } else { found }
        })
        match best {
            Ok(s) => sum(times(read(s.v), Lower.arrange(s.factor, read)), s.rest, read)
            Err(_) => {
                positive = p.terms.keep_if(|t| !t.factor.is_negative())
                first = positive.last() ?? { vars: [], factor: Int.zero }
                start = if positive.is_empty() { Expr.int(0) } else { product(first, read) }
                p.terms.drop_if(|t| t.vars == first.vars and !positive.is_empty()).fold(start, |e, t| add_term(e, t, read))
            }
        }
    }
}

# ---- numbers ----

is_unit : Poly -> Bool
is_unit = |p| p == Poly.of(1) or p == Poly.of(-1)

times : Expr, Expr -> Expr
times = |a, b| match (a, b) {
    (Lit(CInt(n)), _) if n == Int.one => b
    (_, Lit(CInt(n))) if n == Int.one => a
    _ => Expr.Call(Prim.multiply, [a, b])
}

product : { vars : List(Str), factor : Int }, (Str -> Expr) -> Expr
product = |t, read| t.vars.fold(Expr.Lit(Const.CInt(t.factor)), |e, v| times(e, read(v)))

add_term : Expr, { vars : List(Str), factor : Int }, (Str -> Expr) -> Expr
add_term = |e, t, read| if t.factor.is_negative() {
    Expr.subtract(e, product({ ..t, factor: t.factor.negate() }, read))
} else {
    Expr.add(e, product(t, read))
}

sum : Expr, Poly, (Str -> Expr) -> Expr
sum = |e, p, read| if p.terms.len() < 3 {
    p.terms.fold(e, |acc, t| add_term(acc, t, read))
} else {
    Expr.add(e, Lower.arrange(p, read))
}

size : Expr -> U64
size = |e| match e {
    Free(_) | Lit(_) | Context => 0
    _ => Expr.children(e).fold(1, |n, x| n + size(x))
}

# ---- the parts of a transaction ----

script_info : Expr
script_info = Expr.Item(Expr.fields(Expr.Context), 2)

tx : U64 -> Expr
tx = |k| Expr.field(Expr.Item(Expr.fields(Expr.Context), 0), k)

inputs : Expr
inputs = Expr.as_list(tx(0))

outputs : Expr
outputs = Expr.as_list(tx(2))

# The reference of the state being spent.
own_ref : Expr
own_ref = Expr.field(script_info, 0)

hint : Str -> Expr
hint = |name| Expr.Free("hint:${name}")

own_output : Expr
own_output = Expr.fields(Expr.field(Expr.at(inputs, hint("own")), 1))

# The output that continues the state.
next_output : Expr
next_output = Expr.at(outputs, hint("own"))

next_slots : Expr
next_slots = Expr.as_list(Expr.field(Expr.field(next_output, 2), 0))

pay_output : U64 -> Expr
pay_output = |k| Expr.at(outputs, hint("pay:${k.to_str()}"))

lookup : Model.Asset, Expr -> Expr
lookup = |asset, value| Expr.Call(Prim.lookup_coin, [asset.policy, asset.name, value])

script_cred : Str -> Expr
script_cred = |kind| Expr.constr(1, [Expr.from_bytes(Expr.Free("hash:${kind}"))])

no_script : Expr
no_script = Expr.data(Data.Constr(1, []))

inline : Expr -> Expr
inline = |d| Expr.constr(2, [d])

# ---- scripts ----

needs : Model.Protocol, Model.Kind -> List(Str)
needs = |protocol, kind| protocol.deals.keep_if(|d| d.state == Ok(kind.name)).join_map(|d| {
    turned = match d.next {
        Become(c) => [c.kind]
        _ => []
    }
    turned.concat(d.creates.map(|c| c.kind))
}).drop_if(|k| k == kind.name)

script : Model.Protocol, List(Data), List(Lower.Script), Model.Kind -> Try(Lower.Script, Syntax.Error)
script = |protocol, params, done, kind| {
    spends = Tighten.spending(protocol, kind)?
    mints = if kind.claim.is_ok() { Tighten.creating(protocol, kind)? } else { [] }
    own = Model.variable(kind.name)
    # Constants, and the names this kind gives to parts of the transaction.
    known = |r, name, minting| {
        after = |prefix| name.drop_prefix(prefix)
        if name.starts_with("param:") {
            Expr.data(params.get(U64.from_str(after("param:")) ?? 0) ?? Data.I(Int.zero))
        } else if name == "hash:${kind.name}" {
            if minting { Expr.as_bytes(Expr.field(script_info, 0)) } else { Expr.as_bytes(Expr.field(Expr.field(Expr.Item(own_output, 0), 0), 0)) }
        } else if name.starts_with("hash:") {
            Expr.bytes(done.find_first(|s| s.kind.name == after("hash:")).map_ok(|s| s.hash) ?? [])
        } else if name == "${own}.slots" {
            Expr.as_list(if minting { Expr.field(Expr.Item(made, 2), 0) } else { Expr.field(Expr.field(script_info, 1), 0) })
        } else if name == "${own}.value" {
            Expr.as_value(Expr.Item(if minting { made } else { own_output }, 1))
        } else if name == "${own}.id" {
            Expr.as_bytes(Expr.Item(Expr.Free("${own}.slots"), 0))
        } else if name == "${own}.owner" {
            # The staking part of the address holds a credential.
            address = Expr.Item(if minting { made } else { own_output }, 0)
            Expr.field(Expr.field(Expr.field(address, 1), 0), 0)
        } else if name.ends_with(".id") {
            # A state that takes the place of this one.
            Expr.as_bytes(Expr.Item(next_slots, 0))
        } else if name.starts_with("fact:") {
            Expr.fields(Expr.field(Expr.at(Expr.as_list(tx(1)), hint("ref:${after("fact:")}")), 1))
        } else if name.starts_with("arg:") {
            match shown(r, name) {
                Ok(slot) => Expr.Item(if minting { Expr.Free("${own}.slots") } else { next_slots }, slot)
                Err(_) => hint(name)
            }
        } else {
            Expr.Free(name)
        }
    }
    expand = |r, minting| {
        go = |e| {
            next = Expr.fill(e, |name| known(r, name, minting))
            if next == e { e } else { go(next) }
        }
        go
    }
    param_reads = protocol.param_reads
    spend_parts = spends.map(|r| part(Expr.map(spending(kind, param_reads, r), expand(r, Bool.False)), r))
    mint_parts = mints.map(|r| part(Expr.map(creating(kind, param_reads, r), expand(r, Bool.True)), r))
    redeemer = Expr.Item(Expr.fields(Expr.Context), 1)
    spend = choose(spend_parts, redeemer)
    formula = if kind.claim.is_ok() {
        # A purpose is numbered 0 for minting and 1 for spending.
        Expr.Formula.Switch(Expr.tag(script_info), [minting_all(mint_parts), spend])
    } else {
        spend
    }
    program = Gen.script(formula)
    code = Uplc.to_script(program)
    cases = |parts| parts.map(|p| { rule: p.rule, hints: p.hints })
    Ok({ kind, code, hash: Uplc.script_hash(code), spends: cases(spend_parts), mints: cases(mint_parts) })
}

# The slot of a new state that shows a part of a parameter, if there is one.
shown : Rule.Rule, Str -> Try(U64, [Hidden])
shown = |r, name| {
    c = match r.next {
        Turns(made_here) | Appears(Ok(made_here)) => made_here
        _ => return Err(Hidden)
    }
    i = c.slots.find_first_index(|s| match s {
        Stored(e) => e == Expr.Free(name)
        Computed(_, p) => match r.reads.find_first(|x| Poly.named(x.name) == p) {
            Ok(x) => x.expr == Expr.as_int(Expr.Free(name))
            Err(_) => Bool.False
        }
    }) ? |_| Hidden
    Ok(i + first_slot(c))
}

# The identity of a state with claims comes before its fields.
first_slot : Model.Creation -> U64
first_slot = |c| if c.claim.is_ok() { 1 } else { 0 }

Part : { rule : Rule.Rule, hints : List(Str), formula : Expr.Formula }

part : Expr.Formula, Rule.Rule -> Part
part = |formula, rule| {
    found = Expr.exprs(formula).join_map(Expr.free).keep_if(|n| n.starts_with("hint:")).map(|n| n.drop_prefix("hint:"))
    unique = found.fold([], |acc, n| if acc.contains(n) { acc } else { acc.append(n) })
    # The own position comes first in every case, so that all cases read it the same way.
    own = unique.keep_if(|n| n == "own")
    hints = own.concat(unique.drop_if(|n| n == "own"))
    # An input proves to be the state being spent by its reference.
    identity = if own.is_empty() { [] } else { [Expr.same_data(Expr.field(Expr.at(inputs, hint("own")), 0), own_ref)] }
    { rule, hints, formula: Expr.Formula.All(identity.append(formula)) }
}

# Picks a case from a redeemer built by `Lower.redeemer`.
choose : List(Part), Expr -> Expr.Formula
choose = |parts, redeemer| {
    from = |list| |p| Expr.map(p.formula, |e| Expr.fill(e, |name| {
        match p.hints.find_first_index(|h| name == "hint:${h}") {
            Ok(i) => {
                value = match list {
                    Whole => redeemer
                    List(l) => Expr.Item(l, i)
                }
                if name.starts_with("hint:arg:") { value } else { Expr.as_int(value) }
            }
            Err(_) => Expr.Free(name)
        }
    }))
    match parts {
        [] => Expr.Formula.Reject
        [p] if p.hints.len() == 1 => from(Whole)(p)
        [p] => from(List(Expr.as_list(redeemer)))(p)
        _ => Expr.Formula.Switch(Expr.tag(redeemer), parts.map(from(List(Expr.fields(redeemer)))))
    }
}

# ---- facts ----

# Reads every quantity of a rule. A net change is the final amount minus the initial one.
# `through_finals` states a polynomial with final amounts instead of net changes.
Quantities : { read : Str -> Expr, through_finals : Poly -> Poly }

quantities : Model.Kind, List(Model.Read), Rule.Rule -> Quantities
quantities = |kind, param_reads, rule| {
    next_value = Expr.as_value(Expr.field(next_output, 1))
    finals = rule.changes.map(|c| {
        held = lookup(c.asset, next_value)
        { name: "final ${Rule.quantity(kind, c.asset)}", expr: if Ok(c.asset.key) == kind.claim { Expr.subtract(Expr.int(Model.whole_supply), held) } else { held } }
    })
    fields = match rule.next {
        Turns(c) => c.slots.map_with_index(|s, i| match s {
            Computed(name, _) => [{ name: "final ${name}", expr: Expr.as_int(Expr.Item(next_slots, i + first_slot(c))) }]
            Stored(_) => []
        }).join()
        _ => []
    }
    paid = rule.payments.map_with_index(|p, k| p.lines.map(|l| {
        name: Rule.paid(k, l.asset),
        expr: lookup(l.asset, Expr.as_value(Expr.field(pay_output(k), 1))),
    })).join()
    bound = |side| Expr.as_int(Expr.field(Expr.field(Expr.field(tx(7), side), 0), 0))
    times_read = [{ name: "now.from", expr: bound(0) }, { name: "now.until", expr: bound(1) }]
    amounts = rule.hints.map(|h| { name: h, expr: hint(h) })
    all = rule.reads.concat(param_reads).concat(finals).concat(fields).concat(paid).concat(times_read).concat(amounts)
    direct = |name| match all.find_first(|r| r.name == name) {
        Ok(r) => r.expr
        Err(_) => {
            crash "`${name}` is not in the transaction"
        }
    }
    through_finals = |p| Rule.through_finals(kind, rule, p)
    read = |name| if name.starts_with(Rule.net("")) { Lower.arrange(through_finals(Poly.named(name)), direct) } else { direct(name) }
    { read, through_finals }
}

fact : Quantities, Model.Fact, U64 -> Expr.Formula
fact = |q, f, i| {
    compare = |build, p| {
        a = build(p)
        b = build((q.through_finals)(p))
        cost = |x| Expr.exprs(x).fold(0, |n, e| n + size(e))
        if cost(a) < cost(b) { a } else { b }
    }
    sides = |p| {
        positive = { terms: p.terms.keep_if(|t| !t.factor.is_negative()) }
        negative = Poly.negate({ terms: p.terms.keep_if(|t| t.factor.is_negative()) })
        (Lower.arrange(positive, q.read), Lower.arrange(negative, q.read))
    }
    match f {
        AtLeastZero(p) => compare(|x| {
            (more, less) = sides(x)
            Expr.at_most(less, more)
        }, p)
        IsZero(p) => compare(|x| {
            (a, b) = sides(x)
            Expr.same_int(a, b)
        }, p)
        SameData(a, b) => Expr.same_data(a, b)
        Approved(a) => approved(a, "sign:${i.to_str()}")
    }
}

approved : Model.Approval, Str -> Expr.Formula
approved = |a, name| {
    signer = Expr.at(Expr.as_list(tx(8)), hint(name))
    match a {
        Signature(key) => Expr.same_data(signer, key)
        Credential(cred) => Expr.Formula.Switch(Expr.tag(cred), [
            Expr.same_data(signer, Expr.field(cred, 0)),
            # A script approves by running, which a withdrawal makes it do.
            Expr.same_data(Expr.Fst(Expr.at(Expr.as_map(tx(6)), hint(name))), cred),
        ])
        OutOf(n, list, group) => {
            who = |i| hint("${name}:who:${i.to_str()}")
            # Members in increasing order are different members, and all negative positions mean the
            # first one.
            member = |i| {
                rising = if i == 0.U64 { Expr.at_most(Expr.int(0), who(i)) } else { Expr.less(who(i - 1), who(i)) }
                Expr.Formula.All([rising, approved(Model.Approval.member(Expr.at(list, who(i)), group), "${name}:${i.to_str()}")])
            }
            var $members = []
            var $i = 0.U64
            while $i < n {
                $members = $members.append(member($i))
                $i = $i + 1
            }
            Expr.Formula.All($members)
        }
    }
}

# ---- spending ----

spending : Model.Kind, List(Model.Read), Rule.Rule -> Expr.Formula
spending = |kind, param_reads, rule| {
    own = Model.variable(kind.name)
    q = quantities(kind, param_reads, rule)
    own_value = Expr.Free("${own}.value")
    # What the state holds after the changes this rule makes.
    final_value = rule.changes.fold(own_value, |v, c| {
        amount = if c.amount == Poly.named(Rule.net(c.asset.key)) {
            lookup(c.asset, Expr.as_value(Expr.field(next_output, 1)))
        } else {
            Expr.add(lookup(c.asset, own_value), Lower.arrange(c.amount, q.read))
        }
        Expr.Call(Prim.insert_coin, [c.asset.policy, c.asset.name, amount, v])
    })
    tag = inline(own_ref)
    paid = rule.payments.map_with_index(|p, k| {
        out = pay_output(k)
        Expr.Formula.All([Expr.same_data(Expr.field(out, 0), p.to), Expr.same_data(Expr.field(out, 2), tag)])
    })
    everything_to = |address| {
        out = pay_output(rule.payments.len())
        Expr.same_data(out, Expr.constr(0, [address, Expr.Call(Prim.value_data, [final_value]), tag, no_script]))
    }
    claims_in = |value| Expr.Call(Prim.lookup_coin, [Expr.Free("hash:${kind.name}"), Expr.Free("${own}.id"), value])
    minted_claims = claims_in(Expr.as_value(tx(4)))
    # Claims that were never issued would let their owner forge a state, so they end with it.
    forgotten = match kind.claim {
        Ok(claim) => {
            returned = rule.changes.find_first(|c| c.asset.key == claim).map_ok(|c| c.amount) ?? Poly.zero
            held = if Poly.is_zero(returned) { claims_in(own_value) } else { Expr.add(claims_in(own_value), Lower.arrange(returned, q.read)) }
            Expr.same_int(minted_claims, Expr.subtract(Expr.int(0), held))
        }
        Err(_) => Expr.Formula.All([])
    }
    next = match rule.next {
        Stays => {
            # The address before the value, and the datum and script after it, stay the same.
            kept = Expr.Rest(own_output, 2)
            value = Expr.Call(Prim.value_data, [final_value])
            same = Expr.Call(Prim.mk_cons, [Expr.Item(own_output, 0), Expr.Call(Prim.mk_cons, [value, kept])])
            Expr.same_data(next_output, Expr.Call(Prim.constr_data, [Expr.int(0), same]))
        }
        Turns(c) => Expr.same_data(next_output, turned(kind, q, final_value, c))
        Ends(Ok(address)) => Expr.Formula.All([everything_to(address), forgotten])
        Ends(Err(_)) => forgotten
        # The whole supply disappears, so no claim remains.
        Closes(_) => Expr.same_int(minted_claims, Expr.int(0 - Model.whole_supply))
        Appears(_) => Expr.Formula.Reject
    }
    Expr.Formula.All(rule.facts.map_with_index(|f, i| fact(q, f, i)).concat(paid).append(next))
}

# The whole output of a state that takes the place of this one.
turned : Model.Kind, Quantities, Expr, Model.Creation -> Expr
turned = |kind, q, value, c| {
    slots = c.slots.map(|s| match s {
        Stored(e) => e
        Computed(_, p) => Expr.from_int(Lower.arrange(p, q.read))
    })
    same_kind = c.kind == kind.name
    identity = if c.claim.is_err() { [] } else if same_kind { [Expr.Item(Expr.Free("${Model.variable(kind.name)}.slots"), 0)] } else { [Expr.from_bytes(Expr.Free("${Model.variable(c.kind)}.id"))] }
    address = if same_kind and c.stake == kind.stake {
        Expr.Item(own_output, 0)
    } else if same_kind {
        Expr.constr(0, [Expr.field(Expr.Item(own_output, 0), 0), c.stake])
    } else { Expr.constr(0, [script_cred(c.kind), c.stake]) }
    # A new state starts with all the claims it does not hand out.
    held = if same_kind or c.claim.is_err() {
        value
    } else {
        kept = c.holds.fold(Poly.of(Model.whole_supply), |n, m| if m.into { Poly.plus(n, m.amount.num) } else { Poly.minus(n, m.amount.num) })
        Expr.Call(Prim.insert_coin, [Expr.Free("hash:${c.kind}"), Expr.Free("${Model.variable(c.kind)}.id"), Lower.arrange(kept, q.read), value])
    }
    datum = inline(Expr.Call(Prim.list_data, [Expr.list_of(identity.concat(slots))]))
    Expr.constr(0, [address, Expr.Call(Prim.value_data, [held]), datum, no_script])
}

# ---- creating ----

# The fields of the output that holds a new state.
made : Expr
made = Expr.fields(Expr.at(outputs, hint("new")))

creating : Model.Kind, List(Model.Read), Rule.Rule -> Expr.Formula
creating = |kind, param_reads, rule| {
    own = Model.variable(kind.name)
    q = quantities(kind, param_reads, rule)
    seed = Expr.field(Expr.at(inputs, hint("seed")), 0)
    # Consuming an output happens once, so its reference names the state uniquely.
    id = Expr.Call(Prim.blake2b_224, [Expr.Call(Prim.cons_bytes, [Expr.as_int(Expr.field(seed, 1)), Expr.as_bytes(Expr.field(seed, 0))])])
    slots = Expr.Free("${own}.slots")
    # Whoever creates the state chooses only what the action takes as a parameter.
    fixed = match rule.next {
        Appears(Ok(c)) => c.slots.map_with_index(|s, i| match s {
            Stored(Free(name)) if name.starts_with("arg:") and shown(rule, name) == Ok(i + first_slot(c)) => []
            Stored(e) => [Expr.same_data(Expr.Item(slots, i + first_slot(c)), e)]
            Computed(_, _) => []
        }).join()
        _ => []
    }
    Expr.Formula.All([
        Expr.same_bytes(Expr.as_bytes(Expr.Fst(Expr.Free("item"))), id),
        Expr.same_int(Expr.as_int(Expr.Snd(Expr.Free("item"))), Expr.int(Model.whole_supply)),
        Expr.same_data(Expr.Item(slots, 0), Expr.Fst(Expr.Free("item"))),
        Expr.same_data(Expr.field(Expr.Item(made, 0), 0), script_cred(kind.name)),
        Expr.same_data(Expr.field(Expr.Item(made, 0), 1), kind.stake),
        Expr.has_tag(Expr.Item(made, 3), 1),
    ].concat(rule.facts.map_with_index(|f, i| fact(q, f, i))).concat(fixed))
}

# The redeemer gives the position of the policy in the minted value, then one plan for each token.
minting_all : List(Part) -> Expr.Formula
minting_all = |parts| {
    plan = Expr.as_list(Expr.Item(Expr.fields(Expr.Context), 1))
    entry = Expr.at(Expr.as_map(tx(4)), Expr.as_int(Expr.Item(plan, 0)))
    creates = choose(parts, Expr.Free("plan"))
    burning = Expr.Call(Prim.lt_int, [Expr.as_int(Expr.Snd(Expr.Free("item"))), Expr.int(0)])
    Expr.Formula.All([
        Expr.same_data(Expr.Fst(entry), Expr.field(script_info, 0)),
        Expr.Formula.Each(Expr.as_map(Expr.Snd(entry)), Expr.Rest(plan, 1), Expr.Formula.Switch(burning, [creates, Expr.Formula.All([])])),
    ])
}
