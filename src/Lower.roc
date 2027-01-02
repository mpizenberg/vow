# From rules to scripts: where each quantity is read in the transaction, and what is compared.

import Const
import Data
import Expr
import Gen
import Int
import Layout
import Model
import Poly
import Prim
import Rule
import Syntax
import Tighten
import Unique
import Uplc
import Validate

Lower :: [].{
    Origin : [Action(Rule.Rule), Guided, Seals]

    label : Lower.Origin -> Str
    label = |origin| match origin {
        Action(rule) => rule.name
        Guided => "beside its whole"
        Seals => "minting seals"
    }

    # A way through a script, with what its redeemer must supply, by name:
    # `own` is the position of the state's input, `side` of the one that ends beside it, `next` of the
    # output that continues the state, `sign:k` of an approval, `pay:k` of a payment's output, counted from
    # the one before it, `ref:q` of what publishes the fact `q`, `seed` of the input that makes a new state
    # unique, `new` of its output.
    # Names that start with `arg:` are parts of typed parameters. A state that ends beside its whole
    # finds it at `whole`, and its redeemer at `turn`.
    Case : { origin : Lower.Origin, hints : List(Str) }

    ## Whether the payments of a rule are counted from the output that continues the state. A state that it
    ## creates has the same tag and could look just like that one.
    is_after_next : Rule.Rule -> Bool
    is_after_next = |r| r.payments.any(|p| p.made.map_ok(|c| c.head.contains(Tag)) ?? Bool.False) and match r.next {
        Stays | Turns(_) => Bool.True
        _ => Bool.False
    }

    # What a program takes before the context: the data in a slot of the parameters, by its position, the reference of the output
    # that makes a state unique, or the hash of another script.
    Argument : [Parameter(U64, Layout.Slot), SeedOf(Str), HashOf(Str)]

    # Flat bytes in CBOR, like all scripts of the ledger.
    Program : { arguments : List(Lower.Argument), code : List(U8) }

    Script : { kind : Model.Kind, program : Lower.Program, spends : List(Lower.Case), mints : List(Lower.Case), well_formed : Try(Lower.Program, [CannotTell]) }

    # What to compile: the script that some states share, what recognizes a well-formed state, or a condition on the
    # parameters, by its position.
    Source : { of : [Script(Str), WellFormed(Str), Condition(U64)], arguments : List(Lower.Argument), formula : Expr.Formula }

    ## The name that a formula gives to an argument.
    name_of : Lower.Argument -> Str
    name_of = |a| match a {
        Parameter(k, _) => "param:${k.to_str()}"
        SeedOf(kind) => "seed:${kind}"
        HashOf(script) => "other:${script}"
    }

    ## Everything that a program takes. A script and what recognizes a state are about something on chain, which
    ## comes last.
    taken : Lower.Source -> List(Expr)
    taken = |{ of, arguments, .. }| arguments.map(|a| Expr.Free(Lower.name_of(a))).concat(match of {
        Condition(_) => []
        _ => [Expr.Context]
    })

    # The programs of a protocol. A condition on the parameters accepts their values if it returns.
    Compiled : { scripts : List(Lower.Script), conditions : List({ says : Str, program : Lower.Program }) }

    ## Compiles a protocol without looking for the cheapest scripts.
    draft : Tighten.Checked -> Try(Lower.Compiled, Syntax.Error)
    draft = |checked| {
        { sources, finish } = Lower.programs(checked)?
        finish(sources.map(|s| Uplc.to_script(Gen.draft(Lower.taken(s), s.formula))))
    }

    ## What to compile, and what makes programs of the results, in the same order. States that belong to another
    ## one share its script.
    programs : Tighten.Checked -> Try({ sources : List(Lower.Source), finish : List(List(U8)) -> Try(Lower.Compiled, Syntax.Error) }, Syntax.Error)
    programs = |checked| {
        protocol = checked.protocol
        plans = protocol.kinds.keep_if(|k| k.script == k.name).map(|k| script(checked, k))
        source = |of, formula| {
            free = Expr.exprs(formula).join_map(Expr.free)
            { of, formula, arguments: all_arguments(protocol).keep_if(|a| free.contains(Lower.name_of(a))) }
        }
        scripts = plans.map(|p| source(Script(p.name), p.formula))
        names = circular(scripts)
        if !names.is_empty() {
            at = protocol.deals.find_first(|d| names.contains(d.state ?? "")).map_ok(|d| d.at) ?? { line: 1, col: 1 }
            return Err({ at, message: "${names->Str.join_with(" and ")} create each other, but a script can't contain the hash of one that contains its own." })
        }
        conditions = protocol.param_types.concat(protocol.param_rules)
        sources = scripts
            .concat(protocol.kinds.join_map(|k| well_formed(protocol, k).map_ok(|f| [source(WellFormed(k.name), f)]) ?? []))
            .concat(conditions.map_with_index(|c, i| source(Condition(i), Expr.settled(Expr.Formula.All(stated(c.facts, data_only(protocol.param_reads)))))))
        finish = |codes| {
            compiled = List.map2(sources, codes, |s, code| { of: s.of, right: Validate.same(Lower.taken(s), s.formula, code), program: { arguments: s.arguments, code } })
            bug = { at: { line: 1, col: 1 }, message: "A program for `${protocol.name}` doesn't do what the source says. This is a bug in the compiler." }
            program = |of| compiled.find_first(|c| c.of == of).map_ok(|c| c.program).map_err(|_| CannotTell)
            if codes.len() != sources.len() or !compiled.all(|c| c.right) {
                return Err(bug)
            }
            Ok({
                scripts: plans.map_try(|p| {
                    own = program(Script(p.name)) ? |_| bug
                    Ok(p.group.map(|kind| {
                        kind,
                        program: own,
                        spends: p.spends,
                        mints: if kind.name == p.name { p.mints } else { [] },
                        well_formed: program(WellFormed(kind.name)),
                    }))
                })?.join(),
                conditions: conditions.map_with_index(|c, i| (c, i)).map_try(|(c, i)| Ok({ says: c.says, program: program(Condition(i)) ? |_| bug }))?,
            })
        }
        Ok({ sources, finish })
    }

    ## The redeemer that takes case `index` of `count` with the given hints.
    redeemer : U64, U64, List(Data) -> Data
    redeemer = |count, index, hints| match (count, hints) {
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
        exact = splits.find_first(|s| !Poly.is_unit(s.factor) and Poly.divide(s.rest, s.factor).is_ok())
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

# The datum of the state being spent.
spent_datum : Expr
spent_datum = Expr.field(Expr.field(script_info, 1), 0)

# The state that ends beside this one.
side_output : Expr
side_output = Expr.fields(Expr.field(Expr.at(inputs, hint("side")), 1))

# The output that continues the state. What its datum starts with keeps it from continuing another one.
next_output : Expr
next_output = Expr.at(outputs, hint("next"))

# The tag of what the state being spent makes.
own_tag : Expr
own_tag = Expr.from_int(hint("own"))

# The slots before the fields of a state that the one being spent makes.
head_slots : List(Model.Head), Expr -> List(Expr)
head_slots = |head, id| head.map(|h| match h {
    Identity => id
    Tag => own_tag
})

next_slots : Try(U64, [NoMark]) -> Expr
next_slots = |mark| slots_in(datum_of(Expr.fields(next_output)), mark)

# Each payment is counted from the one before it, so no output serves for two.
pay_output : Rule.Rule, U64 -> Expr
pay_output = |r, k| Expr.at(pay_from(r, k), hint("pay:${k.to_str()}"))

pay_from : Rule.Rule, U64 -> Expr
pay_from = |r, k| {
    after = |name, list| Expr.Rest(Expr.Call(Prim.drop_list, [hint(name), list]), 1)
    if k > 0 {
        after("pay:${(k - 1).to_str()}", pay_from(r, k - 1))
    } else if Lower.is_after_next(r) {
        after("next", outputs)
    } else {
        outputs
    }
}

lookup : Model.Asset, Expr -> Expr
lookup = |asset, value| Expr.Call(Prim.lookup_coin, [asset.policy, asset.name, value])

no_script : Expr
no_script = Expr.data(Data.Constr(1, []))

inline : Expr -> Expr
inline = |d| Expr.constr(2, [d])

# ---- scripts ----

# In the order in which programs take them.
all_arguments : Model.Protocol -> List(Lower.Argument)
all_arguments = |protocol| protocol.param_slots.map_with_index(|slot, k| Parameter(k, slot))
    .concat(protocol.kinds.keep_if(|k| k.seed.is_ok()).map(|k| SeedOf(k.name)))
    .concat(protocol.kinds.keep_if(|k| k.script == k.name).map(|k| HashOf(k.name)))

# The scripts that can't be finished, because each needs the hash of another one first.
circular : List(Lower.Source) -> List(Str)
circular = |sources| {
    waits = |s| s.arguments.any(|a| match a {
        HashOf(name) => sources.any(|x| x.of == Script(name))
        _ => Bool.False
    })
    left = sources.keep_if(waits)
    if left.len() == sources.len() {
        left.join_map(|s| match s.of {
            Script(name) => [name]
            _ => []
        })
    } else {
        circular(left)
    }
}

Plan : { name : Str, group : List(Model.Kind), formula : Expr.Formula, spends : List(Lower.Case), mints : List(Lower.Case) }

# A script for a kind of state and those that belong to it.
script : Tighten.Checked, Model.Kind -> Plan
script = |checked, whole| {
    group = [whole].concat(checked.protocol.kinds.keep_if(|k| k.script == whole.name and k.name != whole.name))
    of_state = |all, k| all.keep_if(|r| r.kind == k.name).map(|r| { ..r, reads: r.reads.concat(checked.protocol.param_reads) })
    rules = group.join_map(|k| of_state(checked.spends, k).map(|r| (k, r)))
    mints = if whole.claim.is_ok() { of_state(checked.creates, whole) } else { [] }
    of_kind = |formula, k, r| Expr.Formula.All([
        recognized(group, formula, k.name, k.mark, spent_datum),
        match r.side {
            Ok(member) => recognized(group, formula, member, mark_of(group, r.side), datum_of(side_output))
            Err(_) => Expr.Formula.All([])
        },
        formula,
    ])
    lowered = |list| list.map(|(k, r)| part(Expr.map(of_kind(spending(k, r), k, r), expand(checked.protocol, group, k, r, Spent)), Action(r)))
    (joint, single) = (rules.keep_if(|(_, r)| r.side.is_ok()), rules.drop_if(|(_, r)| r.side.is_ok()))
    # What ends beside its whole only checks that the script of the whole looks after it.
    guided = if joint.is_empty() { [] } else { [part(following(single.len()), Guided)] }
    spend_parts = lowered(single).concat(guided).concat(lowered(joint))
    creating_parts = mints.map(|r| part(Expr.map(creating(whole, r), expand(checked.protocol, group, whole, r, New)), Action(r)))
    mint_parts = if whole.seal.is_ok() and !mints.is_empty() {
        creating_parts.append(part(sealing(whole), Seals))
    } else { creating_parts }
    spend = choose(spend_parts, Expr.Item(Expr.fields(Expr.Context), 1))
    formula = Expr.settled(if whole.claim.is_ok() {
        # A purpose is numbered 0 for minting and 1 for spending.
        Expr.Formula.Switch(Expr.tag(script_info), [minting_all(mint_parts), spend])
    } else {
        spend
    })
    { name: whole.name, group, formula, spends: spend_parts.map(|p| p.case), mints: mint_parts.map(|p| p.case) }
}

# Whether the output of a state that no script made is well-formed, so that proofs hold for it.
well_formed : Model.Protocol, Model.Kind -> Try(Expr.Formula, [CannotTell])
well_formed = |protocol, kind| match Tighten.well_formed(protocol, kind) {
    Err(CannotTell) => Err(CannotTell)
    Ok(facts) => {
        rule = { ..bare_rule(kind.name), reads: kind.reads.concat(protocol.param_reads) }
        q = quantities(kind, rule)
        output = Expr.fields(Expr.Context)
        formula = Expr.Formula.All([
            Expr.has_tag(Expr.Item(output, 2), 2),
            Expr.same_data(Expr.Item(output, 3), no_script),
            if kind.owner.is_ok() { someone(staking_part(output)) } else { staked(rule, output, kind.stake) },
            match kind.mark {
                Ok(k) => Expr.has_tag(datum_of(output), k.to_i128())
                Err(_) => Expr.Formula.All([])
            },
            # A state that is much larger may not fit in the transactions that use it.
            Expr.at_most(Expr.Call(Prim.len_bytes, [Expr.Call(Prim.serialise, [Expr.Context])]), Expr.int(4000)),
        ].concat(stated(facts, q)))
        Ok(Expr.settled(Expr.map(formula, expand(protocol, [kind], kind, rule, Alone))))
    }
}

# Facts about data that no transaction shows to be real.
stated : List(Model.Fact), Quantities -> List(Expr.Formula)
stated = |facts, q| facts.map(|f| match f {
    Real(e, Address) => real_address(e)
    _ => fact(q, f, 0, [])
})

# Numbers that don't depend on a transaction.
data_only : List(Model.Read) -> Quantities
data_only = |reads| {
    read: |name| reads.find_first(|r| r.name == name).map_ok(|r| r.expr) ?? Expr.Free(name),
    through_finals: |p| p,
    everyone: { outputs: Expr.Context, datum: Expr.Context },
}

bare_rule : Str -> Rule.Rule
bare_rule = |kind| { name: "", kind, actions: [], hints: [], facts: [], changes: [], payments: [], side: Err(NoSide), next: Ends(Err(Anywhere)), reads: [] }

# Replaces the names of constants and of parts of the transaction, until none is left. The state is
# an input, a new output, or all that there is.
expand : Model.Protocol, List(Model.Kind), Model.Kind, Rule.Rule, [Spent, New, Alone] -> (Expr -> Expr)
expand = |protocol, group, kind, r, place| {
    minting = place == New
    own = Model.variable(kind.name)
    beside = r.side.map_ok(Model.variable) ?? ""
    (own_part, own_datum) = match place {
        Spent => (own_output, spent_datum)
        New => (made, datum_of(made))
        Alone => (Expr.fields(Expr.Context), datum_of(Expr.fields(Expr.Context)))
    }
    known = |name| {
        after = |prefix| name.drop_prefix(prefix)
        if group.any(|k| name == "hash:${k.name}") {
            if minting { Expr.as_bytes(Expr.field(script_info, 0)) } else { Expr.as_bytes(Expr.field(Expr.field(Expr.Item(own_output, 0), 0), 0)) }
        } else if name.starts_with("script:") {
            if !minting and group.any(|k| k.name == after("script:")) {
                Expr.field(Expr.Item(own_output, 0), 0)
            } else {
                Expr.constr(1, [Expr.from_bytes(Expr.Free("hash:${after("script:")}"))])
            }
        } else if name.starts_with("hash:") {
            other = protocol.kinds.find_first(|k| k.name == after("hash:")).map_ok(|k| k.script) ?? ""
            Expr.as_bytes(Expr.Free(Lower.name_of(HashOf(other))))
        } else if name == "${own}.slots" {
            slots_in(own_datum, kind.mark)
        } else if name == "${own}.value" {
            Expr.as_value(Expr.Item(own_part, 1))
        } else if name == "${own}.staking" {
            staking_part(own_part)
        } else if name == "${beside}.slots" {
            slots_in(datum_of(side_output), mark_of(group, r.side))
        } else if name == "${beside}.value" {
            Expr.as_value(Expr.Item(side_output, 1))
        } else if name == "${beside}.staking" {
            staking_part(side_output)
        } else if name == "${own}.id" or name == "${beside}.id" {
            Expr.as_bytes(Expr.Item(Expr.Free("${name.drop_suffix(".id")}.slots"), 0))
        } else if name.ends_with(".id") {
            # A state that takes the place of this one.
            Expr.as_bytes(Expr.Item(next_slots(Err(NoMark)), 0))
        } else if name.starts_with("fact:") {
            Expr.fields(Expr.field(Expr.at(Expr.as_list(tx(1)), hint("ref:${after("fact:")}")), 1))
        } else if name.starts_with("arg:") {
            shown(r, name) ?? hint(name)
        } else {
            Expr.Free(name)
        }
    }
    go = |e| {
        next = Expr.fill(e, known)
        if next == e { e } else { go(next) }
    }
    go
}

# Where a new state shows a part of a parameter, if one does.
shown : Rule.Rule, Str -> Try(Expr, [Hidden])
shown = |r, name| {
    next = match r.next {
        Turns(c) => [{ c, output: Expr.fields(next_output) }]
        Appears(Ok(c)) => [{ c, output: made }]
        _ => []
    }
    beside = r.payments.map_with_index(|p, k| match p.made {
        Ok(c) => [{ c, output: Expr.fields(pay_output(r, k)) }]
        Err(_) => []
    }).join()
    next.concat(beside).fold(Err(Hidden), |found, { c, output }| {
        if found.is_ok() {
            return found
        }
        if c.stake == Model.staked_by(Expr.Free(name)) {
            return Ok(Model.staker(staking_part(output)))
        }
        i = c.slots.find_first_index(|s| match s {
            Stored(e) => e == Expr.Free(name)
            Computed(_, p) => match r.reads.find_first(|x| Poly.named(x.name) == p) {
                Ok(x) => x.expr == Expr.as_int(Expr.Free(name))
                Err(_) => Bool.False
            }
        }) ? |_| Hidden
        Ok(Expr.Item(slots_in(datum_of(output), c.mark), i + c.head.len()))
    })
}

datum_of : Expr -> Expr
datum_of = |output| Expr.field(Expr.Item(output, 2), 0)

# The datum of a state is a list, or a constructor if another state of the same script has one.
slots_in : Expr, Try(U64, [NoMark]) -> Expr
slots_in = |datum, mark| if mark.is_ok() { Expr.fields(datum) } else { Expr.as_list(datum) }

datum_with : List(Expr), Try(U64, [NoMark]) -> Expr
datum_with = |slots, mark| datum_of_slots(Expr.list_of(slots), mark)

datum_of_slots : Expr, Try(U64, [NoMark]) -> Expr
datum_of_slots = |slots, mark| inline(match mark {
    Ok(k) => Expr.Call(Prim.constr_data, [Expr.int(k.to_i128()), slots])
    Err(_) => Expr.Call(Prim.list_data, [slots])
})

mark_of : List(Model.Kind), Try(Str, _) -> Try(U64, [NoMark])
mark_of = |group, name| match group.find_first(|k| Ok(k.name) == name.map_err(|_| NoMark)) {
    Ok(k) => k.mark
    Err(_) => Err(NoMark)
}

# Whether a state is of the kind that a case is about. Reading its fields shows the shape of its
# datum, which is enough unless several kinds have that shape.
recognized : List(Model.Kind), Expr.Formula, Str, Try(U64, [NoMark]), Expr -> Expr.Formula
recognized = |group, formula, kind, mark, datum| {
    name = Model.variable(kind)
    shown_fields = Expr.always(formula).join_map(Expr.free).any(|n| n == "${name}.slots" or n == "${name}.id")
    alike = group.keep_if(|k| k.mark.is_ok() == mark.is_ok()).len()
    match mark {
        _ if group.len() == 1 or (shown_fields and alike == 1) => Expr.Formula.All([])
        Ok(k) => Expr.has_tag(datum, k.to_i128())
        # What others belong to has a list as its datum, which starts with its identity.
        Err(_) => Expr.Formula.Switch(Expr.Call(Prim.null_list, [Expr.as_list(datum)]), [Expr.Formula.All([]), Expr.Formula.Reject])
    }
}

# The staking part of an output's address.
staking_part : Expr -> Expr
staking_part = |output| Expr.field(Expr.Item(output, 0), 1)

# The staking part of a new state's address. One that shows whom the builder chose can only be wrong
# by being absent, unless that is a choice too, or a pointer.
staked : Rule.Rule, Expr, Expr -> Expr.Formula
staked = |rule, output, stake| {
    staking = staking_part(output)
    match stake {
        Free(_) => Expr.Formula.Switch(Expr.tag(staking), [someone(staking), Expr.Formula.All([])])
        _ => {
            is_shown = Expr.free(stake).any(|n| stake == Model.staked_by(Expr.Free(n)) and shown(rule, n) == Ok(Model.staker(staking)))
            if is_shown { someone(staking) } else { Expr.same_data(staking, stake) }
        }
    }
}

# The staking part of an address that names a key or a script.
someone : Expr -> Expr.Formula
someone = |staking| Expr.Formula.All([Expr.has_tag(staking, 0), Expr.has_tag(Expr.field(staking, 0), 0)])

# Data that is an address. Anything else would never be the address of an output.
real_address : Expr -> Expr.Formula
real_address = |e| {
    parts = Expr.fields(e)
    staking = Expr.Item(parts, 1)
    whole = |d, n| Expr.empty_list(Expr.Rest(Expr.fields(d), n))
    Expr.Formula.All([
        Expr.has_tag(e, 0),
        whole(e, 2),
        real(Expr.Item(parts, 0), Credential, ""),
        Expr.Formula.Switch(Expr.tag(staking), [
            Expr.Formula.All([whole(staking, 1), Expr.has_tag(Expr.field(staking, 0), 0), whole(Expr.field(staking, 0), 1), real(Expr.field(Expr.field(staking, 0), 0), Credential, "")]),
            whole(staking, 0),
        ]),
    ])
}

slot_exprs : Model.Creation, Quantities -> List(Expr)
slot_exprs = |c, q| c.slots.map(|s| match s {
    Stored(e) => e
    Computed(_, p) => Expr.from_int(Lower.arrange(p, q.read))
})

Part : { case : Lower.Case, formula : Expr.Formula }

part : Expr.Formula, Lower.Origin -> Part
part = |formula, origin| {
    found = Expr.exprs(formula).join_map(Expr.free).keep_if(|n| n.starts_with("hint:")).map(|n| n.drop_prefix("hint:"))
    unique = Unique.of(found)
    # The own position comes first in every case, so that all cases read it the same way.
    # A state that ends beside this one finds its own position next.
    leading = ["own", "side", "next"].keep_if(|n| unique.contains(n))
    hints = leading.concat(unique.drop_if(|n| leading.contains(n)))
    # An input proves to be the state being spent by its reference.
    itself = if !unique.contains("own") { [] } else { [Expr.same_data(Expr.field(Expr.at(inputs, hint("own")), 0), own_ref)] }
    { case: { origin, hints }, formula: Expr.Formula.All(itself.append(formula)) }
}

# Picks a case from a redeemer built by `Lower.redeemer`.
choose : List(Part), Expr -> Expr.Formula
choose = |parts, redeemer| {
    from = |list| |p| Expr.map(p.formula, |e| Expr.fill(e, |name| {
        match p.case.hints.find_first_index(|h| name == "hint:${h}") {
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
        [p] if p.case.hints.len() == 1 => from(Whole)(p)
        [p] => from(List(Expr.as_list(redeemer)))(p)
        _ => Expr.Formula.Switch(Expr.tag(redeemer), parts.map(from(List(Expr.fields(redeemer)))))
    }
}

# ---- facts ----

# Reads every quantity of a rule. A net change is the final amount minus the initial one.
# `through_finals` states a polynomial with final amounts instead of net changes.
# `everyone` has the outputs for a list of people, and the datum of each. Those that directly follow a
# marked payment need no mark: two lists can't share one unless they share the marked payment too.
Quantities : { read : Str -> Expr, through_finals : Poly -> Poly, everyone : { outputs : Expr, datum : Expr } }

quantities : Model.Kind, Rule.Rule -> Quantities
quantities = |kind, rule| {
    next_value = Expr.as_value(Expr.field(next_output, 1))
    finals = rule.changes.map(|c| {
        held = lookup(c.asset, next_value)
        { name: "final ${Rule.quantity(kind, c.asset)}", expr: if Ok(c.asset.key) == kind.claim { Expr.subtract(Expr.int(Model.whole_supply), held) } else { held } }
    })
    numbers = |c, slots, prefix| c.slots.map_with_index(|s, i| match s {
        Computed(name, _) => [{ name: "${prefix} ${name}", expr: Expr.as_int(Expr.Item(slots, i + c.head.len())) }]
        Stored(_) => []
    }).join()
    next_numbers = match rule.next {
        Turns(c) => numbers(c, next_slots(c.mark), "final")
        _ => []
    }
    fields = rule.payments.map_with_index(|p, k| match p.made {
        Ok(c) => numbers(c, slots_in(datum_of(Expr.fields(pay_output(rule, k))), c.mark), "new")
        Err(_) => []
    }).join().concat(next_numbers)
    paid = rule.payments.map_with_index(|p, k| p.lines.map(|l| {
        name: Rule.paid(k, l.asset),
        expr: lookup(l.asset, Expr.as_value(Expr.field(pay_output(rule, k), 1))),
    })).join()
    bound = |side| Expr.as_int(Expr.field(Expr.field(Expr.field(tx(7), side), 0), 0))
    times_read = [{ name: "now.from", expr: bound(0) }, { name: "now.until", expr: bound(1) }]
    amounts = rule.hints.map(|h| { name: h, expr: hint(h) })
    all = rule.reads.concat(finals).concat(fields).concat(paid).concat(times_read).concat(amounts)
    direct = |name| match all.find_first(|r| r.name == name) {
        Ok(r) => r.expr
        Err(_) => {
            crash "`${name}` is not in the transaction"
        }
    }
    through_finals = |p| Rule.through_finals(kind, rule, p)
    read = |name| if name.starts_with(Rule.net("")) { Lower.arrange(through_finals(Poly.named(name)), direct) } else { direct(name) }
    rest = match rule.next {
        Ends(Ok(_)) => 1
        _ => 0
    }
    last = rule.payments.len() + rest
    everyone = if last == 0 {
        { outputs: Expr.Call(Prim.drop_list, [hint("pay:0"), outputs]), datum: inline(own_ref) }
    } else {
        { outputs: pay_from(rule, last), datum: Expr.data(Data.Constr(0, [])) }
    }
    { read, through_finals, everyone }
}

# Checks facts in the ways that add the least to what the script computes for them and for `others`.
facts_beside : Quantities, List(Model.Fact), List(Expr.Formula) -> List(Expr.Formula)
facts_beside = |q, facts, others| {
    start = { checks: [], seen: others.join_map(Expr.exprs).fold([], Expr.below) }
    facts.fold(start, |{ checks, seen }, f| {
        check = fact(q, f, checks.len(), seen)
        { checks: checks.append(check), seen: Expr.exprs(check).fold(seen, Expr.below) }
    }).checks
}

fact : Quantities, Model.Fact, U64, List(Expr) -> Expr.Formula
fact = |q, f, i, seen| {
    # Ways to compare the parts of `p`: those of opposite signs, or those with and without one of its variables.
    sides = |p| [(q.through_finals)(p), p].join_map(|x| {
        positive = { terms: x.terms.keep_if(|t| !t.factor.is_negative()) }
        moved = Poly.vars(x).map(|v| {
            without = { terms: x.terms.drop_if(|t| t.vars.contains(v)) }
            (without, Poly.minus(without, x))
        })
        [(positive, Poly.minus(positive, x))].concat(moved)
    })
    shortest = |options| {
        cost = |x| Expr.exprs(x).fold(seen, Expr.below).len()
        options.fold(Expr.Formula.Reject, |best, x| match best {
            Reject => x
            _ => if cost(x) < cost(best) { x } else { best }
        })
    }
    arranged = |p| Lower.arrange(p, q.read)
    # At most half of the claims are out when no more are out than the state holds. This needs no
    # constant for the half.
    halves = |p| [p, (q.through_finals)(p)].join_map(|x| Poly.vars(x).keep_if(|v| Model.minority(Poly.named(v)) == Model.Fact.AtLeastZero(x))).join_map(|v| match (q.read)(v) {
        Call(g, [Lit(_), held]) if g == Prim.subtract => [Expr.at_most((q.read)(v), held)]
        _ => []
    })
    match f {
        AtLeastZero(p) if !halves(p).is_empty() => halves(p).first() ?? Expr.Formula.Reject
        AtLeastZero(p) => shortest(sides(p).join_map(|(more, less)| {
            strict = Poly.minus(less, Poly.of(1))
            [Expr.at_most(arranged(less), arranged(more))].concat(if strict.terms.len() < less.terms.len() { [Expr.less(arranged(strict), arranged(more))] } else { [] })
        }))
        IsZero(p) => shortest(sides(p).map(|(a, b)| Expr.same_int(arranged(a), arranged(b))))
        SameData(a, b) => Expr.same_data(a, b)
        Before(a, b) => Expr.Formula.Check(Expr.Call(Prim.lt_bytes, [Expr.as_bytes(a), Expr.as_bytes(b)]))
        Approved(a) => approved(a, "sign:${i.to_str()}")
        Real(e, shape) => real(e, shape, "paid:${i.to_str()}")
        Every({ list, reads, facts, paid }) => {
            output = Expr.Free("plan")
            (plans, checks) = match paid {
                Ok(p) => (q.everyone.outputs, [Expr.same_data(Expr.field(output, 0), p.to), Expr.same_data(Expr.field(output, 2), q.everyone.datum)])
                Err(_) => (list, [])
            }
            read = |name| match (reads.find_first(|r| r.name == name), paid) {
                (Ok(r), _) => r.expr
                (_, Ok(p)) if name == "each paid" => lookup(p.asset, Expr.as_value(Expr.field(output, 1)))
                _ => (q.read)(name)
            }
            inside = { ..q, read, through_finals: |p| p }
            Expr.Formula.Each(list, plans, Expr.Formula.All(checks.concat(facts.map(|x| match x {
                # Nobody else in the transaction shows that this address is real.
                Real(e, Address) => real_address(e)
                _ => fact(inside, x, i, seen)
            }))))
        }
        Possible(a) => possible(a)
        Different(a, b) => {
            nothing = Expr.Formula.All([])
            same_name = Expr.Call(Prim.eq_bytes, [a.name, b.name])
            other_name = Expr.Formula.Switch(same_name, [nothing, Expr.Formula.Reject])
            # Claims and seals are named by a hash that nothing else has.
            is_token = [a, b].any(|x| Expr.free(x.name).any(|n| n.ends_with(".id")))
            if is_token { other_name } else { Expr.Formula.Switch(Expr.Call(Prim.eq_bytes, [a.policy, b.policy]), [nothing, other_name]) }
        }
    }
}

# Someone can approve for such a credential. Nothing else can ever approve, which locks whatever
# depends on it.
real : Expr, Model.Shape, Str -> Expr.Formula
real = |e, shape, name| {
    length = Expr.Call(Prim.len_bytes, [Expr.as_bytes(e)])
    parts = Expr.fields(e)
    only = |n| Expr.empty_list(Expr.Rest(parts, n))
    match shape {
        # The ledger only accepts outputs for real addresses, so whoever is paid here can be paid later.
        Address => Expr.same_data(Expr.field(Expr.at(outputs, hint(name)), 0), e)
        Length(least, most) if least == most => Expr.same_int(length, Expr.int(most.to_i128()))
        Length(least, most) => Expr.Formula.All([
            if least == 0 { Expr.Formula.All([]) } else { Expr.at_most(Expr.int(least.to_i128()), length) },
            Expr.at_most(length, Expr.int(most.to_i128())),
        ])
        # Any point but the identity, whose first byte is the highest.
        Point => Expr.Formula.Check(Expr.Call(Prim.lt_bytes, [Expr.Call(Prim.g1_compress, [point(e)]), Expr.bytes([0xc0])]))
        # A key or a script.
        Credential => Expr.Formula.All([Expr.less(Expr.tag(e), Expr.int(2)), only(1), real(Expr.Item(parts, 0), Length(28, 28), name)])
        AtLeast(n) => Expr.Formula.Switch(Expr.Call(Prim.null_list, [Expr.Rest(Expr.as_list(e), n - 1)]), [Expr.Formula.All([]), Expr.Formula.Reject])
    }
}

# The policy of an asset is a hash. Ada has no policy, and no name.
possible : Model.Asset -> Expr.Formula
possible = |{ policy, name, .. }| {
    length = |bytes| Expr.Call(Prim.len_bytes, [bytes])
    empty = |bytes| Expr.same_int(length(bytes), Expr.int(0))
    Expr.Formula.Switch(Expr.call(Prim.eq_int, [length(policy), Expr.int(28)]), [Expr.Formula.All([empty(policy), empty(name)]), Expr.at_most(length(name), Expr.int(32))])
}

point : Expr -> Expr
point = |e| Expr.Call(Prim.g1_uncompress, [Expr.as_bytes(e)])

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
        # A Schnorr proof with a challenge and an answer. The challenge depends on someone who signs the
        # transaction, so the proof is worth nothing in another one.
        Secret(g, u) => {
            multiple = |e, times_by| Expr.Call(Prim.g1_times, [hint("${name}:${times_by}"), point(e)])
            nonce = Expr.Call(Prim.g1_compress, [Expr.Call(Prim.g1_plus, [multiple(g, "answer"), multiple(u, "challenge")])])
            told = [nonce, Expr.as_bytes(u), Expr.as_bytes(signer)].fold(Expr.as_bytes(g), |all, b| Expr.Call(Prim.append_bytes, [all, b]))
            Expr.same_int(Expr.Call(Prim.bytes_to_int, [Expr.Lit(Const.CBool(Bool.True)), Expr.Call(Prim.blake2b_224, [told])]), hint("${name}:challenge"))
        }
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

spending : Model.Kind, Rule.Rule -> Expr.Formula
spending = |kind, rule| {
    own = Model.variable(kind.name)
    q = quantities(kind, rule)
    own_value = Expr.Free("${own}.value")
    # What the state holds after the changes this rule makes.
    final_value = rule.changes.fold(own_value, |v, c| {
        amount = if c.amount == Poly.named(Rule.net(c.asset.key)) {
            lookup(c.asset, Expr.as_value(Expr.field(next_output, 1)))
        } else {
            Lower.arrange(Poly.plus(Poly.named("held"), c.amount), |name| if name == "held" { lookup(c.asset, own_value) } else { (q.read)(name) })
        }
        Expr.Call(Prim.insert_coin, [c.asset.policy, c.asset.name, amount, v])
    })
    tag = inline(own_ref)
    paid = rule.payments.map_with_index(|p, k| {
        out = pay_output(rule, k)
        checks = match p.made {
            # What its datum starts with, or else the mark of the payment, tells apart what two states create
            # in one transaction.
            Ok(c) => [
                Expr.same_data(Expr.field(out, 2), if !c.head.is_empty() {
                    datum_with(head_slots(c.head, Expr.from_bytes(Expr.Free("${own}.id"))).concat(slot_exprs(c, q)), c.mark)
                } else if c.slots.is_empty() and c.mark.is_err() {
                    tag
                } else {
                    datum_with(slot_exprs(c, q).append(own_ref), c.mark)
                }),
                Expr.has_tag(Expr.field(out, 3), 1),
            ]
            Err(_) => [Expr.same_data(Expr.field(out, 2), tag)]
        }
        address = match p.made {
            Ok(c) => [Expr.same_data(Expr.field(Expr.field(out, 0), 0), Expr.Free("script:${c.kind}")), staked(rule, Expr.fields(out), c.stake)]
            Err(_) => [Expr.same_data(Expr.field(out, 0), p.to)]
        }
        Expr.Formula.All(address.concat(checks))
    })
    # Like any payment, this one can hold more, such as the lovelace that the ledger asks for.
    everything_to = |address| {
        out = pay_output(rule, rule.payments.len())
        # Claims and seals end with the state.
        without = |v, policy, name| Expr.Call(Prim.insert_coin, [policy, name, Expr.int(0), v])
        unclaimed = if kind.claim.is_ok() { without(final_value, Expr.Free("hash:${kind.name}"), kind.id) } else { final_value }
        left = kind.seal.map_ok(|s| without(unclaimed, s.policy, s.name)) ?? unclaimed
        Expr.Formula.All([
            Expr.same_data(Expr.field(out, 0), address),
            Expr.same_data(Expr.field(out, 2), tag),
            Expr.Formula.Check(Expr.Call(Prim.value_contains, [Expr.as_value(Expr.field(out, 1)), left])),
        ])
    }
    claims_in = |value| Expr.Call(Prim.lookup_coin, [Expr.Free("hash:${kind.name}"), kind.id, value])
    minted_claims = claims_in(Expr.as_value(tx(4)))
    # Claims that were never issued would let their owner forge a state, so they end with it.
    forgotten = match kind.claim {
        Ok(claim) => {
            returned = rule.changes.find_first(|c| c.asset.key == claim).map_ok(|c| c.amount) ?? Poly.zero
            held = if Poly.is_zero(returned) { claims_in(own_value) } else { Expr.add(claims_in(own_value), Lower.arrange(returned, q.read)) }
            burnt(minted_claims, held)
        }
        Err(_) => Expr.Formula.All([])
    }
    # So would seals.
    unsealed = match kind.seal {
        Ok(seal) => [burnt(lookup(seal, Expr.as_value(tx(4))), Expr.int(Model.whole_supply))]
        Err(_) => []
    }
    next = match rule.next {
        Stays => {
            # The address before the value, and the datum and script after it, stay the same. Only a tag
            # changes.
            kept = if kind.head.contains(Tag) {
                old = Expr.Free("${own}.slots")
                same_fields = Expr.Rest(old, kind.head.len())
                Expr.Call(Prim.mk_cons, [datum_of_slots(Expr.starting(head_slots(kind.head, Expr.Item(old, 0)), same_fields), kind.mark), Expr.Rest(own_output, 3)])
            } else {
                Expr.Rest(own_output, 2)
            }
            value = Expr.Call(Prim.value_data, [final_value])
            Expr.same_data(next_output, Expr.Call(Prim.constr_data, [Expr.int(0), Expr.starting([Expr.Item(own_output, 0), value], kept)]))
        }
        Turns(c) => {
            # Claims prove that the new state is real, and their name that it comes from this one.
            named = if c.claim.is_ok() and c.kind != kind.name { [Expr.same_bytes(Expr.Free("${Model.variable(c.kind)}.id"), identity(own_ref))] } else { [] }
            Expr.Formula.All(named.append(Expr.same_data(next_output, turned(kind, q, final_value, c))))
        }
        Ends(Ok(address)) => Expr.Formula.All([everything_to(address), forgotten].concat(unsealed))
        Ends(Err(_)) => Expr.Formula.All([forgotten].concat(unsealed))
        # The whole supply disappears, so no claim remains.
        Closes => Expr.Formula.All([burnt(minted_claims, Expr.int(Model.whole_supply))].concat(unsealed))
        Appears(_) => Expr.Formula.Reject
    }
    # A state that ends burns the whole supply of its seals, so they must all be back.
    burns = |f| match (rule.next, kind.seal, f) {
        (Ends(_), Ok(seal), IsZero(p)) | (Closes, Ok(seal), IsZero(p)) => Poly.vars(p) == [Rule.quantity(kind, seal)]
        _ => Bool.False
    }
    others = paid.append(next)
    facts = List.map2(rule.facts, facts_beside(q, rule.facts, others), |f, check| if burns(f) { Expr.Formula.All([]) } else { check })
    Expr.Formula.All(facts.concat(others))
}

burnt : Expr, Expr -> Expr.Formula
burnt = |minted, amount| Expr.same_int(Expr.add(minted, amount), Expr.int(0))

# The whole output of a state that takes the place of this one.
turned : Model.Kind, Quantities, Expr, Model.Creation -> Expr
turned = |kind, q, value, c| {
    same_kind = c.kind == kind.name
    id = if same_kind { Expr.Item(Expr.Free("${Model.variable(kind.name)}.slots"), 0) } else { Expr.from_bytes(Expr.Free("${Model.variable(c.kind)}.id")) }
    address = if same_kind and c.stake == kind.stake {
        Expr.Item(own_output, 0)
    } else if same_kind {
        Expr.constr(0, [Expr.field(Expr.Item(own_output, 0), 0), c.stake])
    } else { Expr.constr(0, [Expr.Free("script:${c.kind}"), c.stake]) }
    # A new state starts with all the claims it does not hand out.
    held = if same_kind or c.claim.is_err() {
        value
    } else {
        kept = Poly.minus(Poly.of(Model.whole_supply), Rule.issued(c))
        Expr.Call(Prim.insert_coin, [Expr.Free("hash:${c.kind}"), Expr.Free("${Model.variable(c.kind)}.id"), Lower.arrange(kept, q.read), value])
    }
    Expr.constr(0, [address, Expr.Call(Prim.value_data, [held]), datum_with(head_slots(c.head, id).concat(slot_exprs(c, q)), c.mark), no_script])
}

# ---- creating ----

# Consuming an output happens once, so its reference names a state uniquely.
identity : Expr -> Expr
identity = |ref| Expr.Call(Prim.blake2b_224, [Expr.Call(Prim.cons_bytes, [Expr.as_int(Expr.field(ref, 1)), Expr.as_bytes(Expr.field(ref, 0))])])

# The fields of the output that holds a new state.
made : Expr
made = Expr.fields(Expr.at(outputs, hint("new")))

creating : Model.Kind, Rule.Rule -> Expr.Formula
creating = |kind, rule| {
    own = Model.variable(kind.name)
    q = quantities(kind, rule)
    seed = Expr.field(Expr.at(inputs, hint("seed")), 0)
    slots = Expr.Free("${own}.slots")
    # Whoever creates the state chooses only what the action takes as a parameter.
    fixed = match rule.next {
        Appears(Ok(c)) => c.slots.map_with_index(|s, i| match s {
            Stored(Free(name)) if name.starts_with("arg:") and shown(rule, name) == Ok(Expr.Item(slots_in(datum_of(made), c.mark), i + c.head.len())) => []
            Stored(e) => [Expr.same_data(Expr.Item(slots, i + c.head.len()), e)]
            Computed(_, _) => []
        }).join()
        _ => []
    }
    stake = match rule.next {
        Appears(Ok(c)) => c.stake
        _ => kind.stake
    }
    sealed = match kind.seal {
        Ok(seal) => [Expr.same_int(lookup(seal, Expr.Free("${own}.value")), Expr.int(Model.whole_supply))]
        Err(_) => []
    }
    name = Expr.Fst(Expr.Free("item"))
    (id, unique) = match kind.seed {
        Ok(only) => (kind.id, Expr.same_data(seed, only))
        Err(_) => (identity(seed), Expr.same_data(Expr.Item(slots, 0), name))
    }
    genuine = [
        Expr.same_bytes(Expr.as_bytes(name), id),
        Expr.same_int(Expr.as_int(Expr.Snd(Expr.Free("item"))), Expr.int(Model.whole_supply)),
        unique,
        Expr.same_data(Expr.field(Expr.Item(made, 0), 0), Expr.Free("script:${kind.name}")),
        staked(rule, made, stake),
        Expr.has_tag(Expr.Item(made, 3), 1),
    ]
    Expr.Formula.All(genuine.concat(facts_beside(q, rule.facts, genuine.concat(fixed))).concat(fixed).concat(sealed))
}

# Seals are minted with claims, whose own check finds all of them in the new state. The names of
# seals start with a zero, so a token whose name is empty can't vouch for itself, nor for others.
sealing : Model.Kind -> Expr.Formula
sealing = |kind| {
    name = Expr.as_bytes(Expr.Fst(Expr.Free("item")))
    (id, named) = match kind.seed {
        Ok(_) => (kind.id, Expr.same_bytes(name, Expr.call(Prim.cons_bytes, [Expr.int(0), kind.id])))
        Err(_) => (Expr.Call(Prim.slice_bytes, [Expr.int(1), Expr.int(28), name]), Expr.same_int(Expr.Call(Prim.index_bytes, [name, Expr.int(0)]), Expr.int(0)))
    }
    claims = Expr.Call(Prim.lookup_coin, [Expr.as_bytes(Expr.field(script_info, 0)), id, Expr.as_value(tx(4))])
    Expr.Formula.All([
        named,
        Expr.same_int(claims, Expr.int(Model.whole_supply)),
        Expr.same_int(Expr.as_int(Expr.Snd(Expr.Free("item"))), Expr.int(Model.whole_supply)),
    ])
}

# What a state that ends beside its whole checks: the script of the whole runs, in one of the
# cases that come after this one and look after the state at the position `side`.
following : U64 -> Expr.Formula
following = |own_case| {
    whole = Expr.fields(Expr.at(inputs, hint("whole")))
    turn = Expr.at(Expr.as_map(tx(9)), hint("turn"))
    credential = |output| Expr.field(Expr.Item(output, 0), 0)
    Expr.Formula.All([
        Expr.same_data(credential(Expr.fields(Expr.Item(whole, 1))), credential(own_output)),
        Expr.same_data(Expr.Fst(turn), Expr.constr(1, [Expr.Item(whole, 0)])),
        Expr.less(Expr.int(own_case.to_i128()), Expr.tag(Expr.Snd(turn))),
        Expr.same_int(Expr.as_int(Expr.field(Expr.Snd(turn), 1)), hint("own")),
    ])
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

# Only what can approve is a credential.
expect {
    accepts = |d| Expr.holds(real(Expr.Free("x"), Credential, ""), |_| Ok(Const.CData(d)))
    hash = Data.B(List.repeat(1, 28))
    short = Data.B(List.repeat(1, 27))
    good = [Data.Constr(0, [hash]), Data.Constr(1, [hash])]
    bad = [Data.I(Int.zero), Data.Constr(2, [hash]), Data.Constr(0, []), Data.Constr(0, [short]), Data.Constr(0, [hash, hash]), Data.Constr(0, [Data.I(Int.one)])]
    good.all(accepts) and !bad.any(accepts)
}

# Only ada has no policy.
expect {
    accepts = |(policy, name)| {
        bytes = |n| Expr.bytes(List.repeat(1, n))
        Expr.holds(possible({ key: "", policy: bytes(policy), name: bytes(name) }), |_| Err(Absent))
    }
    [(0, 0), (28, 0), (28, 32)].all(accepts) and ![(0, 1), (0, 32), (27, 0), (29, 0), (28, 33)].any(accepts)
}

# Where anyone can be picked, so can nobody. A pointer could keep the state from being continued.
expect {
    hash = Data.B(List.repeat(1, 28))
    accepts = |staking| {
        output = Data.Constr(0, [Data.Constr(0, [Data.Constr(0, [hash]), staking])])
        Expr.holds(staked(bare_rule("S"), Expr.fields(Expr.Free("x")), Model.staking_of("s")), |_| Ok(Const.CData(output)))
    }
    pointer = Data.Constr(1, [Data.I(Int.one), Data.I(Int.one), Data.I(Int.one)])
    good = [Data.Constr(1, []), Data.Constr(0, [Data.Constr(0, [Data.Constr(0, [hash])])]), Data.Constr(0, [Data.Constr(0, [Data.Constr(1, [hash])])])]
    good.all(accepts) and !accepts(Data.Constr(0, [pointer]))
}
