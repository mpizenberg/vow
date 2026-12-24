# Constants that can appear in a script, with their types.

import Data
import Hex
import Int
import Kind

Const := [
    CInt(Int),
    CBytes(List(U8)),
    CStr(Str),
    CUnit,
    CBool(Bool),
    CData(Data),
    CList(Kind, List(Const)),
    CPair(Const, Const),
    CValue(List((List(U8), List((List(U8), Int))))),
].{
    is_eq : Const, Const -> Bool
    is_eq = |a, b| match (a, b) {
        (CInt(x), CInt(y)) => x == y
        (CBytes(x), CBytes(y)) => x == y
        (CStr(x), CStr(y)) => x == y
        (CUnit, CUnit) => Bool.True
        (CBool(x), CBool(y)) => x == y
        (CData(x), CData(y)) => x == y
        (CList(j, xs), CList(k, ys)) => j == k and xs == ys
        (CValue(x), CValue(y)) => x == y
        (CPair(p, q), CPair(r, s)) => Const.is_eq(p, r) and Const.is_eq(q, s)
        _ => Bool.False
    }

    kind : Const -> Kind
    kind = |c| match c {
        CInt(_) => Kind.KInt
        CBytes(_) => Kind.KBytes
        CStr(_) => Kind.KStr
        CUnit => Kind.KUnit
        CBool(_) => Kind.KBool
        CData(_) => Kind.KData
        CList(k, _) => Kind.KList(k)
        CPair(x, y) => Kind.KPair(Const.kind(x), Const.kind(y))
        CValue(_) => Kind.KValue
    }

    show : Const -> Str
    show = |c| match c {
        CInt(n) => n.to_str()
        CBytes(b) => "#${Hex.encode(b)}"
        CStr(s) => "\"${s}\""
        CUnit => "()"
        CBool(b) => if b { "True" } else { "False" }
        CData(d) => "(${Data.to_str(d)})"
        CList(_, items) => "[${items.map(Const.show)->Str.join_with(", ")}]"
        CPair(x, y) => "(${Const.show(x)}, ${Const.show(y)})"
        CValue(v) => {
            token = |(name, n)| "(#${Hex.encode(name)}, ${n.to_str()})"
            group = |(policy, tokens)| "(#${Hex.encode(policy)}, [${tokens.map(token)->Str.join_with(", ")}])"
            "[${v.map(group)->Str.join_with(", ")}]"
        }
    }
}

expect Const.show(Const.CList(Kind.KInt, [Const.CInt(Int.of(1)), Const.CInt(Int.of(-2))])) == "[1, -2]"
