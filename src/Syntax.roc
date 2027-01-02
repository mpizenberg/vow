# The syntax tree of a Vow source file.

import Int

Syntax :: [].{
    Pos : { line : U64, col : U64 }

    Error : { at : Syntax.Pos, message : Str }

    Protocol : {
        name : Str,
        params : List(Syntax.Param),
        # Conditions on the parameters.
        rules : List(Syntax.Exp),
        types : List(Syntax.Record),
        states : List(Syntax.State),
        claims : List(Syntax.Claim),
        lets : List(Syntax.Let),
        actions : List(Syntax.Action),
        promises : List(Syntax.Promise),
    }

    Type := [Named(Str), ListOf(Syntax.Type)].{
        is_eq : Syntax.Type, Syntax.Type -> Bool
        is_eq = |a, b| match (a, b) {
            (Named(x), Named(y)) => x == y
            (ListOf(x), ListOf(y)) => Syntax.Type.is_eq(x, y)
            _ => Bool.False
        }

        ## Whether values take one slot. A list stores them as they are, and others as lists of slots.
        is_plain : Syntax.Type -> Bool
        is_plain = |t| match t {
            Named(x) => ["Int", "Time", "Duration", "Party", "Owner", "Key", "Bytes"].contains(x)
            ListOf(_) => Bool.True
        }

        ## The type that it is, or that it is a list of.
        base : Syntax.Type -> Str
        base = |t| match t {
            Named(x) => x
            ListOf(x) => Syntax.Type.base(x)
        }

        to_str : Syntax.Type -> Str
        to_str = |t| match t {
            Named(x) => x
            ListOf(x) => "List<${Syntax.Type.to_str(x)}>"
        }

        from_str : Str -> Syntax.Type
        from_str = |text| if text.starts_with("List<") { ListOf(Syntax.Type.from_str(text.drop_prefix("List<").drop_suffix(">"))) } else { Named(text) }
    }

    Param : { name : Str, type : Syntax.Type, at : Syntax.Pos }

    # `type Terms(premium: Money, ...)`
    Record : { name : Str, fields : List(Syntax.Param), at : Syntax.Pos }

    State : {
        name : Str,
        fields : List(Syntax.Param),
        holds : List(Syntax.Exp),
        # Who decides on the staking of its ada. `Anyone` is whom its creator picks, if anybody.
        staked : [Nobody, Anyone, By(Str)],
        # The state whose actions create and end states of this kind.
        of : Try(Str, [Free]),
        invariants : List(Syntax.Exp),
        at : Syntax.Pos,
    }

    # `called` is the name of its tokens, which otherwise is a hash.
    Claim : { name : Str, of : Str, called : Try(Syntax.Exp, [Hashed]), at : Syntax.Pos }

    # A named expression, possibly with arguments.
    Let : { name : Str, params : List(Str), body : Syntax.Exp, at : Syntax.Pos }

    Action : {
        name : Str,
        params : List(Syntax.Param),
        # `t in menu`: whoever acts picks one element of a list.
        choices : List(Syntax.Pick),
        by : List(Syntax.Exp),
        before : List(Syntax.Exp),
        after : List(Syntax.Exp),
        alone : Bool,
        body : List(Syntax.Statement),
        at : Syntax.Pos,
    }

    # `t in menu`
    Pick : { name : Str, from : Syntax.Exp }

    Statement : { what : Syntax.Step, at : Syntax.Pos }

    Step : [
        Flow({ from : Syntax.End, to : Syntax.End, amount : Syntax.Amount, each : Try(Syntax.Pick, [Once]), favors : Try(Str, [Exact]) }),
        Becomes(Str, Str, List(Syntax.Arg)),
        Require(Syntax.Exp),
        Define(Str, Syntax.Exp),
        # `given q: Quote from oracle`: what the holder of the token `oracle` publishes.
        Given(Str, Syntax.Type, Syntax.Exp),
    ]

    End : [Party(Syntax.Exp), New(Str, List(Syntax.Arg))]

    Arg : { name : Try(Str, [Positional]), value : Syntax.Exp }

    Amount : [Rest, Of(Syntax.Exp, Syntax.Exp), Whole(Syntax.Exp)]

    Promise : { name : Str, claim : Syntax.Vow, at : Syntax.Pos }

    # The forms a promise can take.
    Vow : [
        # `keeps E`: E holds in every state.
        Keeps(Syntax.Exp),
        # `never lowers E` and `only a, b lower E`: every other action leaves the ratio E at least
        # as high. A state that ends lowers it to nothing.
        OnlyLower(List(Str), Syntax.Exp),
        # `W can action(args) when E`: the action needs nothing but W's approval and E.
        Can(Syntax.Exp, Str, List(Syntax.Exp), List(Syntax.Exp)),
        # `a -> who : amount`: the marked outputs cover at least this much, for each element of a list if
        # there is one.
        Pays(Str, Syntax.Exp, Syntax.Amount, Try(Syntax.Pick, [Once])),
        # `never a with b`: no transaction, and no moment, allows both.
        NeverBoth(Str, Str),
        # `only a, b move E`: no other action changes E.
        OnlyMove(List(Str), Syntax.Exp),
        # `assumes "..."`: stated for readers, not checked.
        Assumes(Str),
    ]

    # A story of transactions, for tests and measurements.
    Journey : { givens : List({ name : Str, value : Syntax.Literal, at : Syntax.Pos }), events : List(Syntax.Event) }

    Event : {
        at : Syntax.Pos,
        # The interval of time in which the transaction is valid.
        window : Try({ from : U64, until : U64 }, [Anytime]),
        # The scripts must refuse this transaction.
        rejected : Bool,
        uses : List(Syntax.Use),
    }

    Use : {
        # Gives and gets what moves.
        who : Str,
        # Those who also sign.
        others : List(Str),
        what : [Does(Str), Creates(Str, List(Syntax.Literal))],
        args : List(Syntax.Literal),
        # What outside sources publish, for each `given` of the action.
        facts : List(Syntax.Literal),
        # Whom the creator of a state picks for its staking.
        staked : Try(Str, [NoLabel]),
        on : Try(Str, [NoLabel]),
        beside : Try(Str, [NoLabel]),
        label : Try(Str, [NoLabel]),
    }

    Literal := [
        Count(Int),
        Part(Int, Int),
        # `3/2 Gold`, or `5 Gold` with a denominator of one.
        Worth(Int, Int, Str),
        Called(Str, List(Syntax.Literal)),
        Text(Str),
        Many(List(Syntax.Literal)),
    ]

    Exp := [
        Number(Int),
        # Its bytes in UTF-8.
        Text(Str),
        Name(Str, Syntax.Pos),
        Dot(Syntax.Exp, Str, Syntax.Pos),
        Binary(Str, Syntax.Exp, Syntax.Exp, Syntax.Pos),
        Not(Syntax.Exp),
        Total(Syntax.Exp, Syntax.Pos),
        Final(Syntax.Exp, Syntax.Pos),
        # Time since a past moment, always counted against whoever submits.
        Since(Syntax.Exp, Syntax.Pos),
        Apply(Str, List(Syntax.Exp), Syntax.Pos),
        # `2 of [a, b, c]`, or `2 of owners` for a list.
        Quorum(U64, List(Syntax.Exp), Syntax.Pos),
        Listed(U64, Syntax.Exp, Syntax.Pos),
    ].{
        pos : Syntax.Exp -> Syntax.Pos
        pos = |e| match e {
            Number(_) | Text(_) => { line: 0, col: 0 }
            Name(_, p) | Dot(_, _, p) | Binary(_, _, _, p) | Total(_, p) | Final(_, p) | Since(_, p) | Apply(_, _, p) | Quorum(_, _, p) | Listed(_, _, p) => p
            Not(x) => Syntax.Exp.pos(x)
        }

        ## The names an expression starts from.
        names : Syntax.Exp -> List(Str)
        names = |e| match e {
            Number(_) | Text(_) => []
            Name(x, _) => [x]
            Dot(x, _, _) | Not(x) | Total(x, _) | Final(x, _) | Since(x, _) => Syntax.Exp.names(x)
            Binary(_, a, b, _) => Syntax.Exp.names(a).concat(Syntax.Exp.names(b))
            Listed(_, x, _) => Syntax.Exp.names(x)
            Apply(_, args, _) | Quorum(_, args, _) => args.join_map(Syntax.Exp.names)
        }

        show : Syntax.Exp -> Str
        show = |e| match e {
            Number(n) => n.to_str()
            Text(t) => "\"${t}\""
            Name(x, _) => x
            Dot(x, f, _) => "${Syntax.Exp.show(x)}.${f}"
            Binary(op, a, b, _) => {
                # The parser groups operators of the same strength from the left.
                side = |x, weakest| match x {
                    Binary(o, _, _, _) if strength(o) < weakest => "(${Syntax.Exp.show(x)})"
                    _ => Syntax.Exp.show(x)
                }
                "${side(a, strength(op))} ${op} ${side(b, strength(op) + 1)}"
            }
            Not(x) => "not ${Syntax.Exp.show(x)}"
            Total(x, _) => "total ${Syntax.Exp.show(x)}"
            Final(x, _) => "final ${Syntax.Exp.show(x)}"
            Since(x, _) => "time since ${Syntax.Exp.show(x)}"
            Apply(f, args, _) => "${f}(${args.map(Syntax.Exp.show)->Str.join_with(", ")})"
            Listed(n, x, _) => "${n.to_str()} of ${Syntax.Exp.show(x)}"
            Quorum(n, xs, _) => "${n.to_str()} of [${xs.map(Syntax.Exp.show)->Str.join_with(", ")}]"
        }
    }
}

strength : Str -> U64
strength = |op| match op {
    "or" => 0
    "and" => 1
    "+" | "-" => 3
    "*" | "/" => 4
    _ => 2
}
