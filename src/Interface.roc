# What people can do with a protocol, precise enough for a program that knows nothing else to build their
# transactions. The types here are the format: its JSON has the same names.

import Data
import Hex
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
        # The slots of all parameters in CBOR, then the references that states can require to be spent `once`.
        given : List(Str),
        types : List({ name : Str, fields : List(Interface.Field) }),
        scripts : List(Interface.Script),
        states : List(Interface.State),
        actions : List(Interface.Action),
    }

    Field : { name : Str, type : Str }

    Script : { name : Str, hash : Str, code : Str, spend : List(Interface.Case), mint : List(Interface.Case) }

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
        Output(Str),
        After(Str, Str),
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
        well_formed : Try(Str, [Missing]),
        claim : Try(Str, [Missing]),
        # The parameter that names its tokens, instead of a hash.
        called : Try(Str, [Missing]),
        once : Try(U64, [Missing]),
        of : Try(Str, [Missing]),
        sealed : Bool,
    }

    # A sum of products, whose factors are numbers and names.
    Sum : List(List(Str))

    Amount : { num : Interface.Sum, den : Interface.Sum, round : Model.Rounding }

    Move : { asset : Str, into : Bool, amount : Interface.Amount }

    # `owner` is for a state whose datum leaves it out.
    Created : { state : Str, slots : List([Value(Str), Sum(Interface.Sum)]), holds : List(Interface.Move), assets : List(Str), owner : Try(Str, [Missing]) }

    Condition : [AtLeastZero(Interface.Sum), Zero(Interface.Sum), Same(Str, Str), Before(Str, Str), Different(Str, Str), Counts(U64, Str)]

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

    ## Read back from its text, so that nobody uses more than what it says.
    of : Syntax.Protocol, Model.Protocol, List(Data), List(Lower.Script) -> Try(Interface.File, Syntax.Error)
    of = |syntax, protocol, given, scripts| {
        file = {
            format: "vow/1",
            protocol: syntax.name,
            parameters: syntax.params.map(field),
            given: given.map(|d| Hex.encode(d.to_cbor())),
            types: syntax.types.map(|t| { name: t.name, fields: t.fields.map(field) }),
            scripts: scripts.keep_if(|s| s.kind.script == s.kind.name).map(|s| {
                name: s.kind.name,
                hash: Hex.encode(s.hash),
                code: Hex.encode(s.code),
                spend: s.spends.map(|c| case(protocol, c)),
                mint: s.mints.map(|c| case(protocol, c)),
            }),
            states: scripts.map(|s| state(syntax, protocol, s)),
            actions: protocol.deals.map(|d| action(syntax, protocol, d)),
        }
        text = Json.to_str(file)
        unclear = { at: { line: 1, col: 1 }, message: "I can't describe how to use this protocol." }
        if text.contains("a computed value") { Err(unclear) } else { Json.parse(text).map_err(|_| unclear) }
    }

    created : Model.Protocol, List(Model.Read), Model.Creation -> Interface.Created
    created = |protocol, names, c| {
        state: c.kind,
        slots: c.slots.map(|s| match s {
            Stored(e) => Value(Model.called(names, e))
            Computed(_, p) => Sum(sum(p))
        }),
        holds: c.holds.map(move),
        assets: c.assets.map(|a| a.asset.key),
        owner: match protocol.kinds.find_first(|k| k.name == c.kind).map_ok(|k| k.owner.is_ok()) {
            Ok(Bool.True) => Ok(Model.called(names, c.stake))
            _ => Err(Missing)
        },
    }

    ## The data that some actions can name.
    names_for : Model.Protocol, List(Str) -> List(Model.Read)
    names_for = |protocol, actions| protocol.names.concat(protocol.deals.keep_if(|d| actions.contains(d.action)).join_map(|d| d.names))
}

field : Syntax.Param -> Interface.Field
field = |p| { name: p.name, type: Syntax.Type.to_str(p.type) }

sum : Poly -> Interface.Sum
sum = |p| p.terms.map(|t| [t.factor.to_str()].concat(t.vars))

amount : Ratio, Model.Rounding -> Interface.Amount
amount = |r, round| { num: sum(r.num), den: sum(r.den), round }

move : Model.Move -> Interface.Move
move = |m| { asset: m.asset.key, into: m.into, amount: amount(m.amount, m.round) }

approver : List(Model.Read), Model.Approval -> Interface.Approver
approver = |names, a| match a {
    Signature(e) | Credential(e) => One(Model.called(names, e))
    Secret(_, u) => Secret(Model.called(names, u).drop_suffix(".u"))
    OutOf(n, list, _) => match Model.elements(list) {
        [] => Among(n, Model.called(names, list))
        people => Of(n, people.map(|e| Model.called(names, e)))
    }
}

case : Model.Protocol, Lower.Case -> Interface.Case
case = |protocol, { rule, hints }| {
    mentions = |name| rule.facts.any(|f| Model.Fact.bounds(f).any(|p| Poly.mentions(p, name)))
    {
        actions: rule.actions,
        way: if Rule.is_closing(rule) { Closes } else if rule.name == Lower.guided { Guided } else if rule.name == Lower.sealed { Seals } else { Acts },
        reads: { from: mentions("now.from"), until: mentions("now.until") },
        redeemer: hints.map(|h| part(protocol, rule, h)),
    }
}

# What a hint of `Lower.Case` stands for.
part : Model.Protocol, Rule.Rule, Str -> Interface.Part
part = |protocol, rule, hint| {
    names = Interface.names_for(protocol, rule.actions)
    index = |k| U64.from_str(k) ?? 0
    fact = |i| rule.facts.get(index(i)) ?? Model.Fact.IsZero(Poly.zero)
    approved = |i| match fact(i) {
        Approved(a) => approver(names, a)
        _ => One("a computed value")
    }
    secret = |i| match approved(i) {
        Secret(name) => name
        _ => "a computed value"
    }
    match hint.split_on(":") {
        ["own"] => OwnInput
        ["side"] => OtherInput
        ["whole"] => WholeInput
        ["turn"] => WholeRedeemer
        ["seed"] => SeedInput
        ["next"] | ["new"] => Output("next")
        ["pay", "0"] => if Lower.is_after_next(rule) { After("payment 0", "next") } else { Output("payment 0") }
        ["pay", k] => After("payment ${k}", "payment ${(index(k) - 1).to_str()}")
        ["sign", i] => Signer(approved(i), 0)
        ["sign", i, "who", k] => Member(approved(i), index(k))
        ["sign", i, "challenge"] => Challenge(secret(i))
        ["sign", i, "answer"] => Answer(secret(i))
        ["sign", i, k] => Signer(approved(i), index(k))
        ["paid", i] => Someone(match fact(i) {
            Real(e, _) => Model.called(names, e)
            _ => "a computed value"
        })
        ["ref", name] => Reference(name)
        ["arg", name, k] => Argument(name, index(k))
        ["arg", name] => Staking(name.drop_prefix("staking of "))
        _ => match hint.split_on("#") {
            ["pay", k] => Paid(index(k))
            [name, k] => Moved(name, index(k))
            _ => if protocol.deals.any(|d| d.choices.contains(hint)) { Choice(hint) } else { Number(hint) }
        }
    }
}

condition : List(Model.Read), Model.Fact -> List(Interface.Condition)
condition = |names, f| {
    called = |e| Model.called(names, e)
    match f {
        AtLeastZero(p) => [AtLeastZero(sum(p))]
        IsZero(p) => [Zero(sum(p))]
        SameData(a, b) => [Same(called(a), called(b))]
        Before(a, b) => [Before(called(a), called(b))]
        Different(a, b) => [Different(a.key, b.key)]
        Real(e, AtLeast(n)) => [Counts(n, called(e))]
        # The type of a value says what is real, and other parts of an action who approves or is paid.
        Real(_, _) | Approved(_) | Every(_) => []
    }
}

state : Syntax.Protocol, Model.Protocol, Lower.Script -> Interface.State
state = |syntax, protocol, { kind, well_formed, .. }| {
    seals = protocol.kinds.keep_if(|k| k.name == kind.of ?? kind.name).join_map(|k| k.seal.map_ok(|a| [a]) ?? [])
    {
        name: kind.name,
        script: kind.script,
        fields: kind.fields.map(field),
        staking: match syntax.states.find_first(|s| s.name == kind.name).map_ok(|s| s.staked) {
            Ok(Anyone) => Anyone
            Ok(By(f)) => if Ok(f) == kind.owner { Owner(f) } else if kind.fields.any(|x| x.name == f and x.type == Named("Key")) { Key(f) } else { Like(f) }
            _ => Nobody
        },
        head: kind.head.map(|h| match h {
            Identity => Id
            Tag => Tag
        }),
        constructor: kind.mark.map_err(|_| Missing),
        holds: kind.holds.map(|h| h.asset).concat(seals).map(|a| { name: Rule.quantity(kind, a), asset: a.key }),
        always: kind.invariants.join_map(|f| condition(protocol.names, f)),
        well_formed: well_formed.map_ok(Hex.encode).map_err(|_| Missing),
        claim: kind.claim.map_err(|_| Missing),
        called: if (kind.claim.is_ok() or kind.of.is_ok()) and !kind.head.contains(Identity) { Ok(Model.called(protocol.names, kind.id)) } else { Err(Missing) },
        once: match kind.seed {
            Ok(Free(name)) => U64.from_str(name.drop_prefix("param:")).map_err(|_| Missing)
            _ => Err(Missing)
        },
        of: kind.of.map_err(|_| Missing),
        sealed: kind.seal.is_ok(),
    }
}

action : Syntax.Protocol, Model.Protocol, Model.Deal -> Interface.Action
action = |syntax, protocol, d| {
    names = Interface.names_for(protocol, [d.action])
    called = |e| Model.called(names, e)
    new = |c| Interface.created(protocol, names, c)
    kind = protocol.kinds.find_first(|k| Ok(k.name) == d.state)
    # A field of the state can go without the name of the state.
    full = |name| if kind.map_ok(|k| k.fields.any(|f| f.name == name)) ?? Bool.False { "${Model.variable(d.state ?? "")}.${name}" } else { name }
    # Facts from outside are real because of who states them.
    stated = |f| Model.Fact.bounds(f).any(|p| Poly.vars(p).any(|v| v.starts_with("fact:")))
    {
        name: d.action,
        on: d.state.map_err(|_| Missing),
        beside: d.side.map_err(|_| Missing),
        asks: d.inputs.map(field),
        given: d.given.map(|g| { name: g.name, type: Syntax.Type.to_str(g.type), asset: g.holder.key }),
        choose: syntax.actions.keep_if(|a| a.name == d.action).join_map(|a| a.choices).map(|p| { name: p.name, from: full(p.from.show()) }),
        by: d.facts.join_map(|f| match f {
            Approved(a) => [approver(names, a)]
            _ => []
        }),
        needs: d.facts.drop_if(stated).join_map(|f| condition(names, f)),
        moves: d.moves.map(move),
        pays: d.payments.map(|p| {
            to: match p.made {
                Ok(c) => New(new(c))
                Err(_) => Someone(called(p.to))
            },
            asset: p.asset.key,
            amount: amount(p.amount, p.round),
        }),
        pays_each: d.facts.join_map(|f| match f {
            Every({ list, reads, facts: [AtLeastZero(enough)], paid: Ok({ to, asset }) }) => {
                share = Poly.linear_in(enough, "each paid")
                due = Ratio.over(Ratio.of(Poly.negate(share.rest)), Ratio.of(share.factor))
                [{ each: called(list), to: Model.called(names.concat(reads), to), asset: asset.key, amount: amount(due, Up) }]
            }
            _ => []
        }),
        creates: d.creates.map(new),
        then: match d.next {
            Stay => Stays
            Become(c) => Becomes(new(c))
            End(Ok(to)) => Ends(called(to))
            End(Err(_)) => EndsAnywhere
        },
    }
}
