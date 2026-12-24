# Constants that can appear in a script, with their types.

import Data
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
}
