# What a protocol means, independent of its syntax and of how scripts check it.

import Const
import Expr
import Hex
import Layout
import Poly
import Prim
import Ratio
import Syntax

Model :: [].{
    Asset : { key : Str, policy : Expr, name : Expr }

    # Where what the source calls `name` can be read on chain.
    Read : { name : Str, expr : Expr }

    Val := [
        Num(Ratio),
        Truth(List(Model.Fact)),
        AssetOf(Model.Asset),
        Money(Model.Asset, Ratio),
        Price(Model.Asset, Ratio),
        # An address, a credential, a key hash or raw bytes, as data.
        Party(Expr),
        Owner(Expr),
        Key(Expr),
        Raw(Expr),
        # A generator and the public value of a secret, as compressed points.
        Stealth(Expr, Expr),
        Items(Expr, Syntax.Type),
        Group(List((Str, Model.Val))),
        StateOf(Str),
    ]

    # A condition on the transaction. `now` in a polynomial stands for every moment at which the
    # transaction can be valid.
    Fact := [
        AtLeastZero(Poly),
        IsZero(Poly),
        SameData(Expr, Expr),
        # The first bytes come before the others in the order of the ledger.
        Before(Expr, Expr),
        Approved(Model.Approval),
        # Data has the shape that the ledger gives to such a value.
        Real(Expr, Model.Shape),
        # The ledger can have such an asset.
        Possible(Model.Asset),
        # Facts that hold for every element of a list, whose numbers `reads` names. If each is also `paid`,
        # `each paid` is what one gets, in an output of its own.
        Every({ list : Expr, reads : List(Model.Read), facts : List(Model.Fact), paid : Try({ to : Expr, asset : Model.Asset }, [Unpaid]) }),
        Different(Model.Asset, Model.Asset),
    ].{
        is_eq : Model.Fact, Model.Fact -> Bool
        is_eq = |a, b| match (a, b) {
            (AtLeastZero(p), AtLeastZero(q)) | (IsZero(p), IsZero(q)) => p == q
            (SameData(p, q), SameData(r, s)) | (Before(p, q), Before(r, s)) => p == r and q == s
            (Approved(p), Approved(q)) => p == q
            (Real(p, s), Real(q, t)) => p == q and s == t
            (Every(x), Every(y)) => x.list == y.list and x.facts == y.facts and x.paid == y.paid
            (Possible(p), Possible(q)) => p.policy == q.policy and p.name == q.name
            (Different(p, q), Different(r, s)) => p.key == r.key and q.key == s.key
            _ => Bool.False
        }

        ## Polynomials this fact bounds below by zero. Equality bounds both directions.
        bounds : Model.Fact -> List(Poly)
        bounds = |fact| match fact {
            AtLeastZero(p) => [p]
            IsZero(p) => [p, Poly.negate(p)]
            _ => []
        }

        ## The numbers it is about.
        vars : Model.Fact -> List(Str)
        vars = |fact| match fact {
            AtLeastZero(p) | IsZero(p) => Poly.vars(p)
            _ => []
        }

        map : Model.Fact, (Poly -> Poly) -> Model.Fact
        map = |fact, f| match fact {
            AtLeastZero(p) => Model.Fact.AtLeastZero(f(p))
            IsZero(p) => Model.Fact.IsZero(f(p))
            _ => fact
        }

        ## The same condition on other data.
        renamed : Model.Fact, List({ old : Expr, new : Expr }) -> Model.Fact
        renamed = |fact, data| match fact {
            SameData(a, b) => Model.Fact.SameData(Expr.renamed(a, data), Expr.renamed(b, data))
            Before(a, b) => Model.Fact.Before(Expr.renamed(a, data), Expr.renamed(b, data))
            _ => fact
        }

        ## What a group of approvers in a list has to be, or not even everyone together can act.
        large_enough : Model.Fact -> List(Model.Fact)
        large_enough = |fact| match fact {
            Approved(OutOf(n, list, _)) if Model.elements(list).is_empty() => [Model.Fact.Real(Expr.Call(Prim.list_data, [list]), AtLeast(n))]
            _ => []
        }

        ## `names` says what the source calls the data in it.
        to_str : Model.Fact, List(Model.Read) -> Str
        to_str = |fact, names| match fact {
            AtLeastZero(p) => "${p.to_str()} >= 0"
            IsZero(p) => "${p.to_str()} == 0"
            SameData(a, b) => "${Model.called(names, a)} == ${Model.called(names, b)}"
            Before(a, b) => "${Model.called(names, a)} < ${Model.called(names, b)}"
            Approved(a) => "approved by ${Model.Approval.to_str(a, names)}"
            Real(e, shape) => "${Model.called(names, e)} is ${match shape {
                Address => "an address"
                Credential => "a key or a script"
                Length(28, 28) => "a key"
                Length(0, most) => "at most ${most.to_str()} bytes"
                Length(least, most) => "${least.to_str()} to ${most.to_str()} bytes"
                Point => "a point of the curve"
                AtLeast(n) => "a list of at least ${n.to_str()}"
            }}"
            Possible(a) => "${a.key} is an asset"
            Every({ list, paid, .. }) => if paid.is_ok() { "a payment to each of ${Model.called(names, list)}" } else { "real values in ${Model.called(names, list)}" }
            Different(a, b) => "${a.key} is not ${b.key}"
        }
    }

    # A script knows that an address is real by an output for it, and the others by what they contain.
    # `Length` is bytes, from one length to another, and `AtLeast` a list with that many elements.
    Shape := [Address, Credential, Length(U64, U64), Point, AtLeast(U64)].{
        is_eq : Model.Shape, Model.Shape -> Bool
        is_eq = |a, b| match (a, b) {
            (Address, Address) | (Credential, Credential) | (Point, Point) => Bool.True
            (Length(a_least, a_most), Length(b_least, b_most)) => a_least == b_least and a_most == b_most
            (AtLeast(n), AtLeast(m)) => n == m
            _ => Bool.False
        }
    }

    # `Secret` needs a proof that someone knows how many times the first point makes the second one.
    # `OutOf` needs that many different elements of a list to approve. Its last part turns an element
    # into an approval.
    Approval := [Signature(Expr), Credential(Expr), Secret(Expr, Expr), OutOf(U64, Expr, [Keys, Credentials, Addresses])].{
        is_eq : Model.Approval, Model.Approval -> Bool
        is_eq = |a, b| match (a, b) {
            (Signature(x), Signature(y)) | (Credential(x), Credential(y)) => x == y
            (Secret(g, u), Secret(h, v)) => g == h and u == v
            (OutOf(n, xs, a_kind), OutOf(m, ys, b_kind)) => n == m and xs == ys and a_kind == b_kind
            _ => Bool.False
        }

        ## Who approves, where `names` says what the source calls the data in it.
        to_str : Model.Approval, List(Model.Read) -> Str
        to_str = |approval, names| match approval {
            Signature(e) | Credential(e) => Model.called(names, e)
            Secret(_, u) => "whoever knows the secret of ${Model.called(names, u)}"
            OutOf(n, list, _) => "${n.to_str()} of ${Model.called(names, list)}"
        }

        ## The approval of one member of a group.
        member : Expr, [Keys, Credentials, Addresses] -> Model.Approval
        member = |e, group| match group {
            Keys => Signature(e)
            Credentials => Credential(e)
            Addresses => Credential(Expr.field(e, 0))
        }
    }

    # Which way a division is rounded: against the receiver (`Down`) or for it (`Up`).
    Rounding : [Exact, Up, Down]

    Move : { asset : Model.Asset, into : Bool, amount : Ratio, round : Model.Rounding }

    # `made` is the state that the payment creates, if any.
    Payment : { to : Expr, asset : Model.Asset, amount : Ratio, round : Model.Rounding, made : Try(Model.Creation, [Nothing]) }

    # The asset that a number of a state is an amount of.
    Unit : { name : Str, asset : Model.Asset }

    # What comes before the fields in the datum of a state. An identity is unique, and whoever makes a state
    # without one can't be trusted to choose a unique value. So where a script makes such a state, a tag says
    # which input it comes from, and no output passes for what two inputs make.
    Head : [Identity, Tag]

    # One piece of the datum of a new state. Numbers go by the name the new state gives them.
    Slot : [Stored(Expr), Computed(Str, Poly)]

    # `stake` is the staking part of the address, `claim` the claim on the state. `assets` are what
    # the new state calls the assets it holds, and `units` also has the numbers in its fields that count
    # an asset. When another state becomes this one, `holds` only
    # has the claims, and other assets move into or out of the state it was.
    Creation : {
        kind : Str,
        slots : List(Model.Slot),
        assets : List(Model.Unit),
        units : List(Model.Unit),
        holds : List(Model.Move),
        stake : Expr,
        claim : Try(Str, [NoClaim]),
        mark : Try(U64, [NoMark]),
        head : List(Model.Head),
    }

    Next : [
        Stay,
        Become(Model.Creation),
        # `Ok` names who receives what is left, if the script checks it.
        End(Try(Expr, [Anywhere])),
    ]

    ## What one use of an action does.
    Deal : {
        action : Str,
        at : Syntax.Pos,
        alone : Bool,
        state : Try(Str, [Creates]),
        # Everything the source declares, and the names of the amounts among them.
        inputs : List(Syntax.Param),
        params : List(Str),
        choices : List({ name : Str, from : Expr }),
        # Statements from outside, published next to the asset `holder`.
        given : List({ name : Str, type : Syntax.Type, holder : Model.Asset }),
        facts : List(Model.Fact),
        # Those among them that say when the action is possible.
        window : List(Model.Fact),
        # Whether it divides by something that is zero once no claims are left.
        needs_claims : Bool,
        # The data that only this action names.
        names : List(Model.Read),
        moves : List(Model.Move),
        payments : List(Model.Payment),
        next : Model.Next,
        creates : List(Model.Creation),
        # The kind of the state that ends here beside the one the action is about.
        side : Try(Str, [NoSide]),
        reads : List(Model.Read),
    }

    Kind : {
        name : Str,
        fields : List(Syntax.Param),
        # Assets whose amounts matter, by label.
        holds : List({ label : Str, asset : Model.Asset }),
        # What it holds, and the numbers in its fields that count an asset.
        units : List(Model.Unit),
        claim : Try(Str, [NoClaim]),
        # What tells its claims, or its seal, from those of others: the identity in its datum, or the name that the
        # source gives them.
        id : Expr,
        # With such a name there can be only one state. The output with this reference has to be spent to create it.
        seed : Try(Expr, [Any]),
        # The kind whose actions create and end this one. Both share a script.
        of : Try(Str, [Free]),
        # The kind that names the script, which several can share: the one this belongs to, or the
        # first of those that turn into each other.
        script : Str,
        # What tells its datum from those of others that share the script and have the same shape.
        mark : Try(U64, [NoMark]),
        head : List(Model.Head),
        # The token that proves which states belong to one of this kind. It holds those it has not
        # given out.
        seal : Try(Model.Asset, [NoSeal]),
        # The staking part of the state's address, as read from its fields.
        stake : Expr,
        # The field that the address stores instead of the datum.
        owner : Try(Str, [InDatum]),
        invariants : List(Model.Fact),
        # What proves that a state is one that this protocol's actions made.
        genuine : List(Model.Fact),
        # What must also be found out about a new state whose fields nobody computed.
        shape : List(Model.Fact),
        # What makes its values real, if no script makes it and the state alone can tell.
        well_formed : Try(List(Model.Fact), [CannotTell]),
        reads : List(Model.Read),
    }

    Protocol : {
        name : Str,
        params : List(Syntax.Param),
        param_slots : List(Layout.Slot),
        param_reads : List(Model.Read),
        # What values are of the types that the parameters have, and what else proofs take for granted about them.
        # Whoever chooses the values checks it, and no script does.
        param_types : List(Model.Condition),
        param_rules : List(Model.Condition),
        # The data in parameters and in the fields of states.
        names : List(Model.Read),
        kinds : List(Model.Kind),
        deals : List(Model.Deal),
    }

    # A condition on the parameters, in the words of the source.
    Condition : { says : Str, facts : List(Model.Fact) }

    ## Whether a fact is about payments to everyone in a list.
    is_paid : Model.Fact -> Bool
    is_paid = |fact| match fact {
        Every({ paid, .. }) => paid.is_ok()
        _ => Bool.False
    }

    ## The staking part of an address, for the credential of an owner.
    staked_by : Expr -> Expr
    staked_by = |credential| Expr.constr(0, [Expr.constr(0, [credential])])

    ## The credential in the staking part of an address.
    staker : Expr -> Expr
    staker = |staking| Expr.field(Expr.field(staking, 0), 0)

    ## The staking part of the address of a state, by the name of its variable.
    staking_of : Str -> Expr
    staking_of = |own| Expr.Free("${own}.staking")

    ## The staking part that the creator of a state picks, where its kind leaves the choice.
    picked_for : Str -> Expr
    picked_for = |kind_name| Expr.Free("arg:staking of ${kind_name}")

    ## The name by which actions refer to a state: its kind with a small first letter.
    variable : Str -> Str
    variable = |kind| {
        bytes = kind.to_utf8()
        first = bytes.first() ?? 'x'
        Str.from_utf8_lossy([if first >= 'A' and first <= 'Z' { first + 32 } else { first }].concat(bytes.drop_first(1)))
    }

    ## Nobody can fake a state as long as every real one keeps most of its claims.
    minority : Poly -> Model.Fact
    minority = |claims| Model.Fact.AtLeastZero(Poly.minus(Poly.of(Model.whole_supply // 2), claims))

    ## The whole supply of a claim. What its state does not hold is in circulation.
    whole_supply : I128
    whole_supply = 9223372036854775807

    ## How the source would write some data.
    called : List(Model.Read), Expr -> Str
    called = |names, e| match names.find_first(|n| n.expr == e) {
        Ok(n) => n.name
        Err(_) => match e {
            Lit(CBytes(b)) | Lit(CData(B(b))) => if b.is_empty() { "empty" } else { "#${Hex.encode(b)}" }
            # The credential of a key.
            Call(f, [_, Call(_, [key, _])]) if f == Prim.constr_data => Model.called(names, key)
            Call(f, _) if f == Prim.mk_cons => "[${Model.elements(e).map(|x| Model.called(names, x))->Str.join_with(", ")}]"
            Call(_, [x]) => Model.called(names, x)
            _ => "a computed value"
        }
    }

    ## The items of a list that an expression makes.
    elements : Expr -> List(Expr)
    elements = |list| match list {
        Call(f, [x, more]) if f == Prim.mk_cons => [x].concat(Model.elements(more))
        _ => []
    }
}
