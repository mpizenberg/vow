# What people can do with a protocol, precise enough for a program that knows nothing else to build their
# transactions. The types here are the format: its JSON has the same names.

import Expr
import Hex
import Layout
import Lower
import Model
import Poly
import Ratio
import Rule
import Syntax

Interface :: [].{
    # Names say where a value comes from, as the source writes it: `order.seller` is a field of the state,
    # `buy.amount` what an action asks for, and `each.to` a part of an element of a list.
    File : {
        format : Str,
        protocol : Str,
        parameters : List(Interface.Field),
        # What the values of the parameters have to be. Such a program only has its arguments, and accepts them if it
        # returns.
        conditions : List({ says : Str, about : List(Str), program : Interface.Program }),
        types : Interface.Types,
        scripts : List(Interface.Script),
        states : List(Interface.State),
        actions : List(Interface.Action),
    }

    Types : List({ name : Str, fields : List(Interface.Field) })
    Field : { name : Str, type : Str }
    Value : [Ref(Str), Bytes(Str)]
    Output : [Next, Payment(U64)]

    # The bytes of a script or another program, which first takes these arguments as data, in this order: the
    # value of a slot of the parameters, the reference of the output to spend to create the only state of a kind, or
    # the hash of a script that has its own arguments.
    Program : { arguments : List([Ref(Str), SeedOf(Str), HashOf(Str)]), code : Str }

    Script : { name : Str, program : Interface.Program, spend : List(Interface.Case), mint : List(Interface.Case) }

    # A redeemer has the parts of one case, inside a constructor with its position if there are several.
    # `reads` tells which ends of the interval of validity the script looks at.
    Case : { actions : List(Str), way : [Acts, Closes, Guided, Seals], reads : { from : Bool, until : Bool }, redeemer : List(Interface.Part) }

    # Positions of inputs, outputs, signers and so on, and values. `After` counts the outputs between two others.
    # `Signer` and `Member` are about the first, second... of those who approve.
    Part : [
        OwnInput,
        OtherInput,
        WholeInput,
        WholeRedeemer,
        SeedInput,
        Output(Interface.Output),
        After(Interface.Output, Interface.Output),
        Someone(Str),
        Signer(Interface.Approver, U64),
        Member(Interface.Approver, U64),
        Challenge(Str),
        Answer(Str),
        Reference(Str),
        Argument(Str, U64),
        Staking(Str),
        Choice(Str),
        Number(Str),
        Moved(Str, U64),
        Paid(U64),
    ]

    # `Of` needs some of these people, `Among` some of a list that a value stores.
    Approver : [One(Str), Secret(Str), Of(U64, List(Str)), Among(U64, Str)]

    # `staking` names a field: `Owner` one that the datum leaves out, whose credential is only in the address,
    # `Key` a key, and `Like` someone whose staking the state takes.
    # A real one holds most of its claims, or a seal of the state it belongs `of`. Others are recognized by the
    # program `well_formed`, if anything can tell.
    State : {
        name : Str,
        script : Str,
        fields : List(Interface.Field),
        staking : [Nobody, Anyone, Owner(Str), Key(Str), Like(Str)],
        head : List([Id, Tag]),
        constructor : Try(U64, [Missing]),
        holds : List({ name : Str, asset : Str }),
        always : List(Interface.Condition),
        well_formed : Try(Interface.Program, [Missing]),
        claim : Try(Str, [Missing]),
        # The value that names its tokens, instead of a hash. If it has a claim, there is only one such state.
        called : Try(Interface.Value, [Missing]),
        of : Try(Str, [Missing]),
        sealed : Bool,
    }

    # Coefficients are signed decimal integers of arbitrary size.
    Sum : List({ coefficient : Str, factors : List(Interface.Factor) })
    Factor : [Ref(Str), Final(Str), Total(Str), Now]

    Amount : { num : Interface.Sum, den : Interface.Sum, round : Model.Rounding }

    Move : { asset : Str, into : Bool, amount : Interface.Amount }

    Created : {
        state : Str,
        slots : List([Value(Interface.Value), Sum(Interface.Sum)]),
        holds : List(Interface.Move),
        assets : List(Str),
        stake : [Default, Credential(Str), Inherit, Pick],
    }

    Condition : [AtLeastZero(Interface.Sum), Zero(Interface.Sum), Same(Interface.Value, Interface.Value), Before(Interface.Value, Interface.Value), Different(Str, Str), Counts(U64, Str)]

    Action : {
        name : Str,
        on : Try(Str, [Missing]),
        beside : Try(Str, [Missing]),
        asks : List(Interface.Field),
        # A fact is in the datum of an output that holds an asset, or most of the claims of a state.
        given : List({ name : Str, type : Str, asset : Str }),
        choose : List({ name : Str, from : Str }),
        by : List(Interface.Approver),
        needs : List(Interface.Condition),
        moves : List(Interface.Move),
        pays : List({ to : [Someone(Str), New(Interface.Created)], asset : Str, amount : Interface.Amount }),
        pays_each : List({ each : Str, to : Str, asset : Str, amount : Interface.Amount }),
        creates : List(Interface.Created),
        then : [Stays, Becomes(Interface.Created), Ends(Str), EndsAnywhere],
    }

    format : Str
    format = "vow/1"

    of : Syntax.Protocol, Model.Protocol, Lower.Compiled -> Try(Str, Syntax.Error)
    of = |syntax, protocol, { scripts, conditions }| {
        file : Interface.File
        file = {
            format: Interface.format,
            protocol: syntax.name,
            parameters: syntax.params.map(field),
            conditions: conditions.map(|c| { says: c.says, about: c.about, program: program(c.program) }),
            types: syntax.types.map(|t| { name: t.name, fields: t.fields.map(field) }),
            scripts: scripts.keep_if(|s| s.kind.script == s.kind.name).map_try(|s| Ok({
                name: s.kind.name,
                program: program(s.program),
                spend: s.spends.map_try(|c| case(protocol, c))?,
                mint: s.mints.map_try(|c| case(protocol, c))?,
            }))?,
            states: scripts.map_try(|s| state(syntax, protocol, s))?,
            actions: protocol.deals.map_try(|d| action(protocol, d))?,
        }
        Ok(Json.to_str(file))
    }

    read : Str -> Try(Interface.File, Syntax.Error)
    read = |text| {
        at = { line: 1, col: 1 }
        file : Interface.File
        file = Json.parse(text) ? |_| { at, message: "I can't read the transaction interface." }
        if file.format == Interface.format { Ok(file) } else { Err({ at, message: "Expected `${Interface.format}`, got `${file.format}`." }) }
    }

    ## The slots that store a value of a type.
    slots : Interface.Types, Syntax.Type, Str -> List(Layout.Slot)
    slots = |types, type, path| Layout.of(|name| types.keep_if(|t| t.name == name).join_map(|t| t.fields).map(|f| { name: f.name, type: Syntax.Type.from_str(f.type) }), type, path)

    created : Model.Protocol, Scope, Model.Creation -> Try(Interface.Created, Syntax.Error)
    created = |protocol, scope, c| {
        kind = protocol.kinds.find_first(|k| k.name == c.kind) ? |_| failure(scope, "state `${c.kind}`")
        stake = if kind.owner.is_ok() {
            Credential(Interface.reference(scope, c.stake)?)
        } else if c.stake == Model.picked_for(c.kind) {
            Pick
        } else if protocol.kinds.any(|k| c.stake == Model.staking_of(Model.variable(k.name))) {
            Inherit
        } else {
            Default
        }
        Ok({
            state: c.kind,
            slots: c.slots.map_try(|s| match s {
                Stored(e) => Ok(Value(value(scope, e)?))
                Computed(_, p) => Ok(Sum(sum(p)))
            })?,
            holds: c.holds.map(move),
            assets: c.assets.map(|a| a.asset.key),
            stake,
        })
    }

    scope_for : Model.Protocol, List(Str) -> Scope
    scope_for = |protocol, actions| {
        deals = protocol.deals.keep_if(|d| actions.contains(d.action))
        { names: protocol.names.concat(deals.join_map(|d| d.names)), subject: actions->Str.join_with(" + "), at: deals.first().map_ok(|d| d.at) ?? { line: 1, col: 1 } }
    }

    reference : Scope, Expr -> Try(Str, Syntax.Error)
    reference = |scope, e| scope.names.find_first(|n| n.expr == e).map_ok(|n| n.name).map_err(|_| failure(scope, "a reference to data"))
}

Scope : { names : List(Model.Read), subject : Str, at : Syntax.Pos }

failure : Scope, Str -> Syntax.Error
failure = |scope, what| { at: scope.at, message: "I can't describe ${what} in the interface for `${scope.subject}`." }

value : Scope, Expr -> Try(Interface.Value, Syntax.Error)
value = |scope, e| match e {
    Lit(CBytes(b)) | Lit(CData(B(b))) => Ok(Bytes(Hex.encode(b)))
    _ => Ok(Ref(Interface.reference(scope, e)?))
}

program : Lower.Program -> Interface.Program
program = |{ arguments, code }| {
    arguments: arguments.map(|a| match a {
        Parameter(_, slot) => Ref(slot.name)
        SeedOf(kind) => SeedOf(kind)
        HashOf(script) => HashOf(script)
    }),
    code: Hex.encode(code),
}

field : Syntax.Param -> Interface.Field
field = |p| { name: p.name, type: Syntax.Type.to_str(p.type) }

sum : Poly -> Interface.Sum
sum = |p| p.terms.map(|t| {
    coefficient: t.factor.to_str(),
    factors: t.vars.map(|v| {
        match v.split_first(" ") {
            Ok({ before: "total", after }) => Total(after)
            Ok({ before: "final", after }) => Final(after)
            _ if v == "now" => Now
            _ => Ref(v)
        }
    }),
})

amount : Ratio, Model.Rounding -> Interface.Amount
amount = |r, round| { num: sum(r.num), den: sum(r.den), round }

move : Model.Move -> Interface.Move
move = |m| { asset: m.asset.key, into: m.into, amount: amount(m.amount, m.round) }

approver : Scope, Model.Approval -> Try(Interface.Approver, Syntax.Error)
approver = |scope, a| {
    ref = |e| Interface.reference(scope, e)
    match a {
        Signature(e) | Credential(e) => Ok(One(ref(e)?))
        Secret(_, u) => Ok(Secret(ref(u)?.drop_suffix(".u")))
        OutOf(n, list, _) => match Model.elements(list) {
            [] => Ok(Among(n, ref(list)?))
            people => Ok(Of(n, people.map_try(ref)?))
        }
    }
}

case : Model.Protocol, Lower.Case -> Try(Interface.Case, Syntax.Error)
case = |protocol, { origin, hints }| {
    (way, actions, facts, after_next) = match origin {
        Action(r) => (if Rule.is_closing(r) { Closes } else { Acts }, r.actions, r.facts, Lower.is_after_next(r))
        Guided => (Guided, [], [], Bool.False)
        Seals => (Seals, [], [], Bool.False)
    }
    mentions = |name| facts.any(|f| Model.Fact.vars(f).contains(name))
    scope = Interface.scope_for(protocol, actions)
    choices = protocol.deals.keep_if(|d| actions.contains(d.action)).join_map(|d| d.choices.map(|c| c.name))
    Ok({
        actions,
        way,
        reads: { from: mentions("now.from"), until: mentions("now.until") },
        redeemer: hints.map_try(|h| part(scope, choices, facts, after_next, h))?,
    })
}

# What a hint of `Lower.Case` stands for.
part : Scope, List(Str), List(Model.Fact), Bool, Str -> Try(Interface.Part, Syntax.Error)
part = |scope, choices, facts, after_next, hint| {
    problem = failure(scope, "redeemer part `${hint}`")
    index = |k| U64.from_str(k).map_err(|_| problem)
    fact = |i| facts.get(index(i)?).map_err(|_| problem)
    approved = |i| match fact(i)? {
        Approved(a) => approver(scope, a)
        _ => Err(problem)
    }
    secret = |i| match approved(i)? {
        Secret(name) => Ok(name)
        _ => Err(problem)
    }
    Ok(match hint.split_on(":") {
        ["own"] => OwnInput
        ["side"] => OtherInput
        ["whole"] => WholeInput
        ["turn"] => WholeRedeemer
        ["seed"] => SeedInput
        ["next"] | ["new"] => Output(Next)
        ["pay", k] => match index(k)? {
            0 if after_next => After(Payment(0), Next)
            0 => Output(Payment(0))
            i => After(Payment(i), Payment(i - 1))
        }
        ["sign", i] => Signer(approved(i)?, 0)
        ["sign", i, "who", k] => Member(approved(i)?, index(k)?)
        ["sign", i, "challenge"] => Challenge(secret(i)?)
        ["sign", i, "answer"] => Answer(secret(i)?)
        ["sign", i, k] => Signer(approved(i)?, index(k)?)
        ["paid", i] => Someone(match fact(i)? {
            Real(e, _) => Interface.reference(scope, e)?
            _ => return Err(problem)
        })
        ["ref", name] => Reference(name)
        ["arg", name, k] => Argument(name, index(k)?)
        ["arg", name] if name.starts_with("staking of ") => Staking(name.drop_prefix("staking of "))
        [name] => match name.split_on("#") {
            ["pay", k] => Paid(index(k)?)
            [action_name, k] => Moved(action_name, index(k)?)
            [_] => if choices.contains(name) { Choice(name) } else { Number(name) }
            _ => return Err(problem)
        }
        _ => return Err(problem)
    })
}

conditions : Scope, List(Model.Fact) -> Try(List(Interface.Condition), Syntax.Error)
conditions = |scope, facts| facts.map_try(|f| Ok(match f {
    AtLeastZero(p) => [AtLeastZero(sum(p))]
    IsZero(p) => [Zero(sum(p))]
    SameData(a, b) => [Same(value(scope, a)?, value(scope, b)?)]
    Before(a, b) => [Before(value(scope, a)?, value(scope, b)?)]
    Different(a, b) => [Different(a.key, b.key)]
    Real(e, AtLeast(n)) => [Counts(n, Interface.reference(scope, e)?)]
    Real(_, _) | Approved(_) | Every(_) => []
})).map_ok(List.join)

state : Syntax.Protocol, Model.Protocol, Lower.Script -> Try(Interface.State, Syntax.Error)
state = |syntax, protocol, { kind, well_formed, .. }| {
    seals = protocol.kinds.keep_if(|k| k.name == kind.of ?? kind.name).join_map(|k| k.seal.map_ok(|a| [a]) ?? [])
    declaration = syntax.states.find_first(|s| s.name == kind.name) ? |_| { at: { line: 1, col: 1 }, message: "Missing state `${kind.name}`." }
    scope = { names: protocol.names, subject: kind.name, at: declaration.at }
    Ok({
        name: kind.name,
        script: kind.script,
        fields: kind.fields.map(field),
        staking: match declaration.staked {
            Anyone => Anyone
            By(f) => if Ok(f) == kind.owner { Owner(f) } else if kind.fields.any(|x| x.name == f and x.type == Named("Key")) { Key(f) } else { Like(f) }
            _ => Nobody
        },
        head: kind.head.map(|h| match h {
            Identity => Id
            Tag => Tag
        }),
        constructor: kind.mark.map_err(|_| Missing),
        holds: kind.holds.map(|h| h.asset).concat(seals).map(|a| { name: Rule.quantity(kind, a), asset: a.key }),
        always: conditions(scope, kind.invariants)?,
        well_formed: well_formed.map_ok(program).map_err(|_| Missing),
        claim: kind.claim.map_err(|_| Missing),
        called: if (kind.claim.is_ok() or kind.of.is_ok()) and !kind.head.contains(Identity) { Ok(value(scope, Expr.from_bytes(kind.id))?) } else { Err(Missing) },
        of: kind.of.map_err(|_| Missing),
        sealed: kind.seal.is_ok(),
    })
}

action : Model.Protocol, Model.Deal -> Try(Interface.Action, Syntax.Error)
action = |protocol, d| {
    scope = Interface.scope_for(protocol, [d.action])
    ref = |e| Interface.reference(scope, e)
    new = |c| Interface.created(protocol, scope, c)
    # Facts from outside are real because of who states them.
    stated = |f| Model.Fact.vars(f).any(|v| v.starts_with("fact:"))
    Ok({
        name: d.action,
        on: d.state.map_err(|_| Missing),
        beside: d.side.map_err(|_| Missing),
        asks: d.inputs.map(field),
        given: d.given.map(|g| { name: g.name, type: Syntax.Type.to_str(g.type), asset: g.holder.key }),
        choose: d.choices.map_try(|p| Ok({ name: p.name, from: ref(p.from)? }))?,
        by: d.facts.map_try(|f| match f {
            Approved(a) => Ok([approver(scope, a)?])
            _ => Ok([])
        })?.join(),
        needs: conditions(scope, d.facts.drop_if(stated))?,
        moves: d.moves.map(move),
        pays: d.payments.map_try(|p| Ok({
            to: match p.made {
                Ok(c) => New(new(c)?)
                Err(_) => Someone(ref(p.to)?)
            },
            asset: p.asset.key,
            amount: amount(p.amount, p.round),
        }))?,
        pays_each: d.facts.map_try(|f| Ok(match f {
            Every({ list, reads, facts: [AtLeastZero(enough)], paid: Ok({ to, asset }) }) => {
                share = Poly.linear_in(enough, "each paid")
                due = Ratio.over(Ratio.of(Poly.negate(share.rest)), Ratio.of(share.factor))
                [{ each: ref(list)?, to: Interface.reference({ ..scope, names: scope.names.concat(reads) }, to)?, asset: asset.key, amount: amount(due, Up) }]
            }
            _ => []
        }))?.join(),
        creates: d.creates.map_try(new)?,
        then: match d.next {
            Stay => Stays
            Become(c) => Becomes(new(c)?)
            End(Ok(to)) => Ends(ref(to)?)
            End(Err(_)) => EndsAnywhere
        },
    })
}
