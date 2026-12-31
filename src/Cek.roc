# Runs scripts and prices them, following the Plutus specification at protocol version 11.
#
# This evaluator makes tests and the optimizer fast. It is not the judge of its own results:
# benchmarks are measured with an independent evaluator, and tests compare the two.

import Const
import Data
import G1
import Int
import Kind
import Prim
import Uplc
import Blake2b

Cek :: [].{
    Cost : { cpu : U64, mem : U64 }

    Outcome : { cost : Cek.Cost, result : Try(Cek.Value, Cek.Failure) }

    Failure : [
        ScriptError,
        TypeMismatch(Str),
        BuiltinFailed(Str),
        Unsupported(Str),
        BudgetExceeded,
    ]

    Value := [
        VConst(Const),
        VLam(U64, Uplc, Cek.Env),
        VDelay(Uplc, Cek.Env),
        VBuiltin(U64, U64, List(Cek.Value)),
        VConstr(U64, List(Cek.Value)),
        # No script can contain one, so it is not a constant.
        VPoint(G1),
    ]

    Env := [Nil, Bind(U64, Cek.Value, Cek.Env)]

    max_cost : Cek.Cost
    max_cost = { cpu: 10000000000, mem: 16500000 }

    ## Applies a script to its script context, as the ledger does.
    run_script : Uplc, Data -> Cek.Outcome
    run_script = |script, context| Cek.run(Uplc.App(script, Uplc.Const(Const.CData(context))))

    ## A program that has all its arguments.
    run : Uplc -> Cek.Outcome
    run = |program| {
        out = Cek.eval(program)
        accepted = match out.result {
            Ok(VConst(CUnit)) => out.result
            Ok(_) => Err(TypeMismatch("a script must return unit"))
            Err(e) => Err(e)
        }
        { ..out, result: accepted }
    }

    eval : Uplc -> Cek.Outcome
    eval = |term| {
        var $cpu = 100.U64
        var $mem = 100.U64
        var $focus = Focus.Eval(term, Cek.Env.Nil)
        var $stack = Stack.Done
        while Bool.True {
            match $focus {
                Eval(t, env) => {
                    if t != Uplc.Error {
                        $cpu = $cpu + 16000
                        $mem = $mem + 100
                        if $cpu > Cek.max_cost.cpu or $mem > Cek.max_cost.mem {
                            return { cost: { cpu: $cpu, mem: $mem }, result: Err(BudgetExceeded) }
                        }
                    }
                    match t {
                        Var(x) => match lookup(env, x) {
                            Ok(v) => {
                                $focus = Focus.Return(v)
                            }
                            Err(_) => return { cost: { cpu: $cpu, mem: $mem }, result: Err(TypeMismatch("unbound variable")) }
                        }
                        Lam(x, body) => {
                            $focus = Focus.Return(Cek.Value.VLam(x, body, env))
                        }
                        Delay(body) => {
                            $focus = Focus.Return(Cek.Value.VDelay(body, env))
                        }
                        Const(c) => {
                            $focus = Focus.Return(Cek.Value.VConst(c))
                        }
                        Builtin(f) => {
                            $focus = Focus.Return(Cek.Value.VBuiltin(f, 0, []))
                        }
                        App(f, a) => {
                            $stack = Stack.Push(Frame.Argument(a, env), $stack)
                            $focus = Focus.Eval(f, env)
                        }
                        Force(body) => {
                            $stack = Stack.Push(Frame.Forced, $stack)
                            $focus = Focus.Eval(body, env)
                        }
                        Constr(tag, args) => match args {
                            [] => {
                                $focus = Focus.Return(Cek.Value.VConstr(tag, []))
                            }
                            [first, .. as rest] => {
                                $stack = Stack.Push(Frame.Fields(tag, [], rest, env), $stack)
                                $focus = Focus.Eval(first, env)
                            }
                        }
                        Case(scrutinee, branches) => {
                            $stack = Stack.Push(Frame.Branches(branches, env), $stack)
                            $focus = Focus.Eval(scrutinee, env)
                        }
                        Error => return { cost: { cpu: $cpu, mem: $mem }, result: Err(ScriptError) }
                    }
                }
                Return(v) => match $stack {
                    Done => return { cost: { cpu: $cpu, mem: $mem }, result: Ok(v) }
                    Push(frame, below) => {
                        $stack = below
                        match step(frame, v) {
                            Err(e) => return { cost: { cpu: $cpu, mem: $mem }, result: Err(e) }
                            Ok(Continue(next)) => {
                                $focus = next
                            }
                            Ok(Then(next, above)) => {
                                $focus = next
                                $stack = Stack.Push(above, $stack)
                            }
                            Ok(Pass(next, args)) => {
                                $focus = next
                                for arg in args.iter_rev() {
                                    $stack = Stack.Push(Frame.Supplied(arg), $stack)
                                }
                            }
                            Ok(Call(f, args)) => match Prim.price(f, sizes(f, args)) {
                                Err(Unpriced(name)) => return { cost: { cpu: $cpu, mem: $mem }, result: Err(Unsupported(name)) }
                                Ok(price) => {
                                    $cpu = $cpu + price.cpu
                                    $mem = $mem + price.mem
                                    match call(f, args) {
                                        Ok(result) => {
                                            $focus = Focus.Return(result)
                                        }
                                        Err(e) => return { cost: { cpu: $cpu, mem: $mem }, result: Err(e) }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    ## Result of applying a builtin to constants, for use at compile time.
    fold_builtin : U64, List(Const) -> Try(Const, [NotConstant])
    fold_builtin = |f, args| match call(f, args.map(|c| Cek.Value.VConst(c))) {
        Ok(VConst(c)) => Ok(c)
        _ => Err(NotConstant)
    }
}

Focus := [Eval(Uplc, Cek.Env), Return(Cek.Value)]

Frame := [
    Argument(Uplc, Cek.Env),
    Supplied(Cek.Value),
    Function(Cek.Value),
    Forced,
    Fields(U64, List(Cek.Value), List(Uplc), Cek.Env),
    Branches(List(Uplc), Cek.Env),
]

Stack := [Done, Push(Frame, Stack)]

lookup : Cek.Env, U64 -> Try(Cek.Value, [Unbound])
lookup = |env, x| match env {
    Nil => Err(Unbound)
    Bind(y, v, rest) => if x == y { Ok(v) } else { lookup(rest, x) }
}

Step : [
    Continue(Focus),
    Then(Focus, Frame),
    Pass(Focus, List(Cek.Value)),
    Call(U64, List(Cek.Value)),
]

step : Frame, Cek.Value -> Try(Step, Cek.Failure)
step = |frame, v| match frame {
    Argument(a, env) => Ok(Then(Focus.Eval(a, env), Frame.Function(v)))
    Function(f) => apply(f, v)
    Supplied(arg) => apply(v, arg)
    Forced => match v {
        VDelay(body, env) => Ok(Continue(Focus.Eval(body, env)))
        VBuiltin(f, forced, args) if args.is_empty() and forced < Prim.forces(f) => {
            Ok(Continue(Focus.Return(Cek.Value.VBuiltin(f, forced + 1, args))))
        }
        _ => Err(TypeMismatch("force"))
    }
    Fields(tag, done, rest, env) => {
        fields = done.append(v)
        match rest {
            [] => Ok(Continue(Focus.Return(Cek.Value.VConstr(tag, fields))))
            [next, .. as after] => Ok(Then(Focus.Eval(next, env), Frame.Fields(tag, fields, after, env)))
        }
    }
    Branches(branches, env) => {
        (index, args) = select(v, branches.len())?
        match branches.get(index) {
            Ok(branch) => Ok(Pass(Focus.Eval(branch, env), args))
            Err(_) => Err(TypeMismatch("case: no branch"))
        }
    }
}

apply : Cek.Value, Cek.Value -> Try(Step, Cek.Failure)
apply = |f, a| match f {
    VLam(x, body, env) => Ok(Continue(Focus.Eval(body, Cek.Env.Bind(x, a, env))))
    VBuiltin(b, forced, args) => {
        if forced < Prim.forces(b) {
            return Err(TypeMismatch("builtin needs force"))
        }
        all = args.append(a)
        if all.len() < Prim.arity(b) {
            Ok(Continue(Focus.Return(Cek.Value.VBuiltin(b, forced, all))))
        } else {
            Ok(Call(b, all))
        }
    }
    _ => Err(TypeMismatch("apply"))
}

# Which branch a `case` takes, and what that branch is applied to.
select : Cek.Value, U64 -> Try((U64, List(Cek.Value)), Cek.Failure)
select = |v, branches| match v {
    VConstr(tag, args) => Ok((tag, args))
    VConst(CBool(b)) if branches <= 2 => Ok((if b { 1 } else { 0 }, []))
    VConst(CUnit) if branches == 1 => Ok((0, []))
    VConst(CInt(n)) => match n.to_u64() {
        Ok(i) => Ok((i, []))
        Err(_) => Err(TypeMismatch("case: integer out of range"))
    }
    VConst(CPair(x, y)) if branches == 1 => Ok((0, [Cek.Value.VConst(x), Cek.Value.VConst(y)]))
    VConst(CList(k, items)) if branches <= 2 => match items.first() {
        Ok(x) => Ok((0, [Cek.Value.VConst(x), Cek.Value.VConst(Const.CList(k, items.drop_first(1)))]))
        Err(_) => Ok((1, []))
    }
    _ => Err(TypeMismatch("case"))
}

# ---- builtins ----

size : Cek.Value -> U64
size = |v| match v {
    VConst(CInt(n)) => n.words()
    VConst(CBytes(b)) => Data.bytes_words(b)
    VConst(CStr(s)) => s.count_utf8_bytes()
    VConst(CData(d)) => d.words()
    VConst(CList(_, items)) => items.len()
    VConst(CValue(value)) => value.fold(0, |n, (_, tokens)| n + tokens.len())
    _ => 1
}

# Most builtins are priced by the size of each argument. A few use the number itself.
sizes : U64, List(Cek.Value) -> List(U64)
sizes = |f, args| {
    if f == Prim.drop_list {
        match args.first() {
            Ok(VConst(CInt(n))) => [n.abs().to_u64() ?? 18446744073709551615]
            _ => [1]
        }
    } else if f == Prim.int_to_bytes {
        match args {
            [_, VConst(CInt(width)), n] => [1, width.to_u64() ?? 0, size(n)]
            _ => [1, 1, 1]
        }
    } else if f == Prim.lookup_coin or f == Prim.insert_coin {
        args.map(|a| match a {
            VConst(CValue(value)) => value_depth(value)
            _ => size(a)
        })
    } else if f == Prim.un_value {
        match args.first() {
            Ok(VConst(CData(d))) => [d.nodes()]
            _ => [1]
        }
    } else {
        args.map(size)
    }
}

value_depth : Tokens -> U64
value_depth = |value| {
    widest = value.fold(0, |n, (_, tokens)| n.max(tokens.len()))
    digits2(value.len()) + digits2(widest)
}

# Number of binary digits.
digits2 : U64 -> U64
digits2 = |n| if n == 0 { 0 } else { 1 + digits2(n // 2) }

Tokens : List((List(U8), List((List(U8), Int))))

ok : Const -> Try(Cek.Value, Cek.Failure)
ok = |c| Ok(Cek.Value.VConst(c))

call : U64, List(Cek.Value) -> Try(Cek.Value, Cek.Failure)
call = |f, args| {
    consts = args.map(|a| match a {
        VConst(c) => c
        _ => Const.CUnit
    })
    fail = Err(BuiltinFailed(Prim.name(f)))
    match consts {
        [CInt(a), CInt(b)] => on_ints(f, a, b)
        [CBytes(a), CBytes(b)] => on_bytes(f, a, b)
        [CInt(n), CBytes(b)] if f == Prim.cons_bytes => match n.to_u64() {
            Ok(byte) if byte < 256 => ok(Const.CBytes([byte.to_u8_wrap()].concat(b)))
            _ => fail
        }
        [CInt(from), CInt(len), CBytes(b)] if f == Prim.slice_bytes => {
            clamp = |n| if n.is_negative() { 0 } else { n.to_u64() ?? b.len() }
            ok(Const.CBytes(b.drop_first(clamp(from).min(b.len())).take_first(clamp(len))))
        }
        [CBytes(b)] if f == Prim.len_bytes => ok(Const.CInt(Int.of_u64(b.len())))
        [CBytes(b), CInt(i)] if f == Prim.index_bytes => match b.get(i.to_u64() ?? b.len()) {
            Ok(byte) => ok(Const.CInt(Int.of(byte.to_i128())))
            Err(_) => fail
        }
        [CBytes(b)] if f == Prim.blake2b_256 => ok(Const.CBytes(Blake2b.hash256(b)))
        [CBytes(b)] if f == Prim.blake2b_224 => ok(Const.CBytes(Blake2b.hash224(b)))
        [CBytes(b)] if f == Prim.b_data => ok(Const.CData(Data.B(b)))
        [CBool(b), _, _] if f == Prim.if_then_else => match args.get(if b { 1 } else { 2 }) {
            Ok(v) => Ok(v)
            Err(_) => fail
        }
        [CPair(a, _)] if f == Prim.fst_pair => ok(a)
        [CPair(_, b)] if f == Prim.snd_pair => ok(b)
        [CList(_, items), _, _] if f == Prim.choose_list => match args.get(if items.is_empty() { 1 } else { 2 }) {
            Ok(v) => Ok(v)
            Err(_) => fail
        }
        [x, CList(k, items)] if f == Prim.mk_cons and Const.kind(x) == k => ok(Const.CList(k, items.prepend(x)))
        [CList(k, items)] if f == Prim.head_list or f == Prim.tail_list or f == Prim.null_list => {
            if f == Prim.null_list {
                ok(Const.CBool(items.is_empty()))
            } else {
                match items.first() {
                    Ok(x) => ok(if f == Prim.head_list { x } else { Const.CList(k, items.drop_first(1)) })
                    Err(_) => fail
                }
            }
        }
        [CInt(n), CList(k, items)] if f == Prim.drop_list => {
            count = if n.is_negative() { 0 } else { n.to_u64() ?? items.len() }
            ok(Const.CList(k, items.drop_first(count)))
        }
        [CInt(tag), CList(KData, items)] if f == Prim.constr_data => match tag.to_u64() {
            Ok(i) => ok(Const.CData(Data.Constr(i, items.map(as_data))))
            Err(_) => fail
        }
        [CList(KPair(KData, KData), items)] if f == Prim.map_data => {
            ok(Const.CData(Data.Map(items.map(|p| match p {
                CPair(k, v) => (as_data(k), as_data(v))
                _ => (Data.B([]), Data.B([]))
            }))))
        }
        [CList(KData, items)] if f == Prim.list_data => ok(Const.CData(Data.Array(items.map(as_data))))
        [CInt(n)] if f == Prim.i_data => ok(Const.CData(Data.I(n)))
        [CData(d)] => on_data(f, d)
        [CData(a), CData(b)] if f == Prim.eq_data => ok(Const.CBool(a == b))
        [CData(a), CData(b)] if f == Prim.mk_pair => ok(Const.CPair(Const.CData(a), Const.CData(b)))
        [CUnit] if f == Prim.mk_nil => ok(Const.CList(Kind.KData, []))
        [CUnit] if f == Prim.mk_nil_pair => ok(Const.CList(Kind.KPair(Kind.KData, Kind.KData), []))
        [CData(_), _, _, _, _, _] if f == Prim.choose_data => {
            branch = match consts.first() {
                Ok(CData(Constr(_, _))) => 1
                Ok(CData(Map(_))) => 2
                Ok(CData(Array(_))) => 3
                Ok(CData(I(_))) => 4
                _ => 5
            }
            match args.get(branch) {
                Ok(v) => Ok(v)
                Err(_) => fail
            }
        }
        [CBool(big), CInt(width), CInt(n)] if f == Prim.int_to_bytes => {
            raw = n.to_bytes()
            size_wanted = width.to_u64() ?? 0
            if n.is_negative() or width.is_negative() or (size_wanted > 0 and raw.len() > size_wanted) {
                fail
            } else {
                padding = List.repeat(0, if size_wanted > raw.len() { size_wanted - raw.len() } else { 0 })
                bytes = padding.concat(raw)
                ok(Const.CBytes(if big { bytes } else { bytes.rev() }))
            }
        }
        [CBool(big), CBytes(b)] if f == Prim.bytes_to_int => ok(Const.CInt(Int.from_bytes(if big { b } else { b.rev() })))
        [CBytes(policy), CBytes(name), CValue(value)] if f == Prim.lookup_coin => {
            found = value.find_first(|(p, _)| p == policy).map_ok(|(_, tokens)| tokens) ?? []
            ok(Const.CInt(found.find_first(|(t, _)| t == name).map_ok(|(_, n)| n) ?? Int.zero))
        }
        [CBytes(policy), CBytes(name), CInt(n), CValue(value)] if f == Prim.insert_coin => {
            ok(Const.CValue(insert_coin(value, policy, name, n)))
        }
        [CValue(value)] if f == Prim.value_data => ok(Const.CData(value_to_data(value)))
        [CValue(a), CValue(b)] if f == Prim.union_value => ok(Const.CValue(union_values(a, b)))
        [CInt(n), CValue(value)] if f == Prim.scale_value => {
            scaled = value.map(|(p, tokens)| (p, tokens.map(|(t, k)| (t, Int.times(k, n)))))
            ok(Const.CValue(if n.is_zero() { [] } else { scaled }))
        }
        [CValue(a), CValue(b)] if f == Prim.value_contains => {
            quantities = |value| value.join_map(|(_, tokens)| tokens.map(|(_, n)| n))
            if quantities(a).concat(quantities(b)).any(Int.is_negative) {
                fail
            } else {
                rest = union_values(a, b.map(|(p, tokens)| (p, tokens.map(|(t, k)| (t, k.negate())))))
                ok(Const.CBool(!quantities(rest).any(Int.is_negative)))
            }
        }
        _ => on_points(f, args)
    }
}

on_points : U64, List(Cek.Value) -> Try(Cek.Value, Cek.Failure)
on_points = |f, args| match args {
    [VConst(CBytes(b))] if f == Prim.g1_uncompress => match G1.uncompress(b) {
        Ok(point) => Ok(VPoint(point))
        Err(_) => Err(BuiltinFailed(Prim.name(f)))
    }
    [VPoint(a)] if f == Prim.g1_compress => ok(Const.CBytes(G1.compress(a)))
    [VPoint(a), VPoint(b)] if f == Prim.g1_plus => Ok(VPoint(G1.plus(a, b)))
    [VConst(CInt(n)), VPoint(a)] if f == Prim.g1_times => Ok(VPoint(G1.times(a, n)))
    _ => Err(Unsupported(Prim.name(f)))
}

as_data : Const -> Data
as_data = |c| match c {
    CData(d) => d
    _ => Data.B([])
}

on_ints : U64, Int, Int -> Try(Cek.Value, Cek.Failure)
on_ints = |f, a, b| {
    pick = |division, part| match division {
        Ok(pair) => ok(Const.CInt(part(pair)))
        Err(_) => Err(BuiltinFailed(Prim.name(f)))
    }
    match f {
        0 => ok(Const.CInt(Int.plus(a, b)))
        1 => ok(Const.CInt(Int.minus(a, b)))
        2 => ok(Const.CInt(Int.times(a, b)))
        3 => pick(Int.div_mod(a, b), |(q, _)| q)
        4 => pick(Int.quot_rem(a, b), |(q, _)| q)
        5 => pick(Int.quot_rem(a, b), |(_, r)| r)
        6 => pick(Int.div_mod(a, b), |(_, r)| r)
        7 => ok(Const.CBool(a == b))
        8 => ok(Const.CBool(Int.is_lt(a, b)))
        9 => ok(Const.CBool(Int.is_lte(a, b)))
        _ => Err(Unsupported(Prim.name(f)))
    }
}

on_bytes : U64, List(U8), List(U8) -> Try(Cek.Value, Cek.Failure)
on_bytes = |f, a, b| match f {
    10 => ok(Const.CBytes(a.concat(b)))
    15 => ok(Const.CBool(a == b))
    16 => ok(Const.CBool(bytes_order(a, b) == LT))
    17 => ok(Const.CBool(bytes_order(a, b) != GT))
    _ => Err(Unsupported(Prim.name(f)))
}

bytes_order : List(U8), List(U8) -> [LT, EQ, GT]
bytes_order = |a, b| {
    var $i = 0
    for x in a {
        match b.get($i) {
            Err(_) => return GT
            Ok(y) => {
                if x < y {
                    return LT
                }
                if x > y {
                    return GT
                }
            }
        }
        $i = $i + 1
    }
    if a.len() == b.len() { EQ } else { LT }
}

on_data : U64, Data -> Try(Cek.Value, Cek.Failure)
on_data = |f, d| {
    data_list = |items| Const.CList(Kind.KData, items.map(|x| Const.CData(x)))
    match d {
        _ if f == Prim.serialise => ok(Const.CBytes(d.to_cbor()))
        Constr(tag, items) if f == Prim.un_constr => ok(Const.CPair(Const.CInt(Int.of_u64(tag)), data_list(items)))
        Map(pairs) if f == Prim.un_map => {
            ok(Const.CList(Kind.KPair(Kind.KData, Kind.KData), pairs.map(|(k, v)| Const.CPair(Const.CData(k), Const.CData(v)))))
        }
        Array(items) if f == Prim.un_list => ok(data_list(items))
        I(n) if f == Prim.un_i => ok(Const.CInt(n))
        B(b) if f == Prim.un_b => ok(Const.CBytes(b))
        _ if f == Prim.un_value => match data_to_value(d) {
            Ok(value) => ok(Const.CValue(value))
            Err(_) => Err(BuiltinFailed(Prim.name(f)))
        }
        _ => Err(BuiltinFailed(Prim.name(f)))
    }
}

value_to_data : Tokens -> Data
value_to_data = |value| {
    Data.Map(value.map(|(p, tokens)| (Data.B(p), Data.Map(tokens.map(|(t, n)| (Data.B(t), Data.I(n)))))))
}

data_to_value : Data -> Try(Tokens, [NotAValue])
data_to_value = |d| {
    pairs = |x| match x {
        Data.Map(entries) => Ok(entries)
        _ => Err(NotAValue)
    }
    key = |x| match x {
        Data.B(b) if b.len() <= 32 => Ok(b)
        _ => Err(NotAValue)
    }
    entries = pairs(d)?
    value = entries.map_try(|(p, inner)| {
        policy = key(p)?
        tokens = pairs(inner)?.map_try(|(t, n)| {
            name = key(t)?
            match n {
                I(k) if !k.is_zero() => Ok((name, k))
                _ => Err(NotAValue)
            }
        })?
        if tokens.is_empty() or !ascending(tokens) { Err(NotAValue) } else { Ok((policy, tokens)) }
    })?
    if ascending(value) { Ok(value) } else { Err(NotAValue) }
}

ascending : List((List(U8), a)) -> Bool
ascending = |entries| {
    var $i = 1
    while $i < entries.len() {
        before = entries.get($i - 1).map_ok(|(k, _)| k) ?? []
        after = entries.get($i).map_ok(|(k, _)| k) ?? []
        if bytes_order(before, after) != LT {
            return Bool.False
        }
        $i = $i + 1
    }
    Bool.True
}

# Replaces the entry for a key, keeping keys sorted. `Err` removes it.
place : List((List(U8), a)), List(U8), Try(a, [Remove]) -> List((List(U8), a))
place = |entries, key, new| {
    below = entries.keep_if(|(k, _)| bytes_order(k, key) == LT)
    above = entries.keep_if(|(k, _)| bytes_order(k, key) == GT)
    here = match new {
        Ok(v) => [(key, v)]
        Err(_) => []
    }
    below.concat(here).concat(above)
}

insert_coin : Tokens, List(U8), List(U8), Int -> Tokens
insert_coin = |value, policy, name, n| {
    tokens = value.find_first(|(p, _)| p == policy).map_ok(|(_, t)| t) ?? []
    updated = place(tokens, name, if n.is_zero() { Err(Remove) } else { Ok(n) })
    place(value, policy, if updated.is_empty() { Err(Remove) } else { Ok(updated) })
}

union_values : Tokens, Tokens -> Tokens
union_values = |a, b| {
    var $sum = a
    for (policy, tokens) in b {
        for (name, n) in tokens {
            held = $sum.find_first(|(p, _)| p == policy).map_ok(|(_, t)| t) ?? []
            old = held.find_first(|(t, _)| t == name).map_ok(|(_, k)| k) ?? Int.zero
            $sum = insert_coin($sum, policy, name, Int.plus(old, n))
        }
    }
    $sum
}

int : I128 -> Uplc
int = |n| Uplc.Const(Const.CInt(Int.of(n)))

call2 : U64, Uplc, Uplc -> Uplc
call2 = |f, a, b| Uplc.App(Uplc.App(Uplc.Builtin(f), a), b)

# The independent evaluator in `measure/` reports the same cost for this term.
expect Cek.eval(call2(Prim.add, int(2), int(3))).cost == { cpu: 181308, mem: 602 }
expect match Cek.eval(Uplc.Case(Uplc.Const(Const.CPair(Const.CInt(Int.of(1)), Const.CInt(Int.of(5)))), [Uplc.Lam(1, Uplc.Lam(2, Uplc.Var(2)))])).result {
    Ok(VConst(c)) => c == Const.CInt(Int.of(5))
    _ => Bool.False
}
