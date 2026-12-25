# What a protocol means, independent of its syntax and of how scripts check it.

import Expr
import Poly
import Ratio
import Syntax

Model :: [].{
    Asset : { key : Str, policy : Expr, name : Expr }

    # Where the number called `name` can be read on chain.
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

        map : Model.Fact, (Poly -> Poly) -> Model.Fact
        map = |fact, f| match fact {
            AtLeastZero(p) => Model.Fact.AtLeastZero(f(p))
            IsZero(p) => Model.Fact.IsZero(f(p))
            _ => fact
        }

        to_str : Model.Fact -> Str
        to_str = |fact| match fact {
            AtLeastZero(p) => "${p.to_str()} >= 0"
            IsZero(p) => "${p.to_str()} == 0"
            SameData(_, _) => "equal data"
            Before(_, _) => "bytes in order"
            Approved(_) => "approved"
            Real(_, _) => "a real value"
            Every({ paid, .. }) => if paid.is_ok() { "a payment to each" } else { "a list of real values" }
            Different(a, b) => "${a.key} is not ${b.key}"
        }
    }

    # A script knows that an address is real by an output for it, and the others by what they contain.
    # `AtLeast` is a list with that many elements.
    Shape := [Address, Credential, Hash, Bytes, Point, AtLeast(U64)].{
        is_eq : Model.Shape, Model.Shape -> Bool
        is_eq = |a, b| match (a, b) {
            (Address, Address) | (Credential, Credential) | (Hash, Hash) | (Bytes, Bytes) | (Point, Point) => Bool.True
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
        # The number of slots before those of its fields, for its identity if it has one.
        first : U64,
    }

    Next : [
        Stay,
        Become(Model.Creation),
        # `Ok` names who receives what is left, if it is not the caller.
        End(Try(Expr, [ToCaller])),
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
        choices : List(Str),
        # Statements from outside, published next to the asset `holder`.
        given : List({ name : Str, type : Syntax.Type, holder : Model.Asset }),
        facts : List(Model.Fact),
        # Those among them that say when the action is possible.
        window : List(Model.Fact),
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
        # The kind whose actions create and end this one. Both share a script.
        of : Try(Str, [Free]),
        # The kind that names the script, which several can share: the one this belongs to, or the
        # first of those that turn into each other.
        script : Str,
        # What tells its datum from those of others that share the script and have the same shape.
        mark : Try(U64, [NoMark]),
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
        # Whether its values are real, if no script makes it and a test can tell.
        test : Try(List(Model.Fact), [NoTest]),
        reads : List(Model.Read),
    }

    Protocol : {
        name : Str,
        params : List(Syntax.Param),
        param_reads : List(Model.Read),
        param_facts : List(Model.Fact),
        kinds : List(Model.Kind),
        deals : List(Model.Deal),
    }

    ## Whether a fact is about payments to everyone in a list.
    is_paid : Model.Fact -> Bool
    is_paid = |fact| match fact {
        Every({ paid, .. }) => paid.is_ok()
        _ => Bool.False
    }

    ## Whether a transaction can leave a state of this kind where there was one before.
    goes_on : Protocol, Str -> Bool
    goes_on = |protocol, kind| protocol.deals.any(|d| match d.next {
        Stay => d.state == Ok(kind)
        Become(c) => c.kind == kind
        End(_) => Bool.False
    })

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
}
