# Untyped Plutus Core: terms, their binary (flat) form and their hash on chain.
#
# Variables carry names that are unique within a program. Names become de Bruijn indices only
# when a program is written out, so moving a term around never requires renumbering.

import Blake2b
import Const
import Data
import Hex
import Int
import Kind
import Prim

Uplc := [
    Var(U64),
    Lam(U64, Uplc),
    App(Uplc, Uplc),
    Delay(Uplc),
    Force(Uplc),
    Const(Const),
    Builtin(U64),
    Error,
    Constr(U64, List(Uplc)),
    Case(Uplc, List(Uplc)),
].{
    ## Bytes stored on chain, and the size the ledger charges for.
    to_script : Uplc -> List(U8)
    to_script = |term| {
        flat = Uplc.to_flat(term)
        Data.cbor_head([], 2, flat.len()).concat(flat)
    }

    ## Hash of a Plutus V3 script.
    script_hash : List(U8) -> List(U8)
    script_hash = |script| Blake2b.hash224([3].concat(script))

    to_flat : Uplc -> List(U8)
    to_flat = |term| {
        version = put_nat(put_nat(put_nat(no_bits, 1), 1), 0)
        pad(put_term(version, [], term)).bytes
    }

    from_flat : List(U8) -> Try(Uplc, [BadFlat(U64)])
    from_flat = |bytes| {
        (_, r1) = get_nat({ bytes, at: 0 })?
        (_, r2) = get_nat(r1)?
        (_, r3) = get_nat(r2)?
        ((term, _), _) = get_term(r3, [], 1)?
        Ok(term)
    }

    from_script : List(U8) -> Try(Uplc, [BadFlat(U64), BadCbor(U64)])
    from_script = |script| match Data.from_cbor(script) {
        Ok(B(flat)) => match Uplc.from_flat(flat) {
            Ok(term) => Ok(term)
            Err(BadFlat(at)) => Err(BadFlat(at))
        }
        _ => Err(BadCbor(0))
    }

    ## Textual program, as other Plutus tools read it.
    to_text : Uplc -> Str
    to_text = |term| "(program 1.1.0 ${show(term)})"

    is_eq : Uplc, Uplc -> Bool
    is_eq = |a, b| match (a, b) {
        (Var(x), Var(y)) => x == y
        (Lam(x, p), Lam(y, q)) => x == y and Uplc.is_eq(p, q)
        (App(p, q), App(r, s)) => Uplc.is_eq(p, r) and Uplc.is_eq(q, s)
        (Delay(p), Delay(q)) => Uplc.is_eq(p, q)
        (Force(p), Force(q)) => Uplc.is_eq(p, q)
        (Const(x), Const(y)) => x == y
        (Builtin(x), Builtin(y)) => x == y
        (Error, Error) => Bool.True
        (Constr(i, xs), Constr(j, ys)) => i == j and same_terms(xs, ys)
        (Case(s, xs), Case(t, ys)) => Uplc.is_eq(s, t) and same_terms(xs, ys)
        _ => Bool.False
    }
}

same_terms : List(Uplc), List(Uplc) -> Bool
same_terms = |xs, ys| xs.len() == ys.len() and List.map2(xs, ys, Uplc.is_eq).all(|same| same)

# ---- writing ----

Bits : { bytes : List(U8), last : U8, used : U8 }

no_bits : Bits
no_bits = { bytes: [], last: 0, used: 0 }

put_bits : Bits, U8, U8 -> Bits
put_bits = |b, count, value| {
    free = 8 - b.used
    if count < free {
        { ..b, last: b.last.bitwise_or(value.shl_wrap(free - count)), used: b.used + count }
    } else {
        over = count - free
        full = b.last.bitwise_or(value.shr_wrap(over))
        rest = if over == 0 { 0 } else { value.shl_wrap(8 - over) }
        { bytes: b.bytes.append(full), last: rest, used: over }
    }
}

pad : Bits -> Bits
pad = |b| put_bits(b, 8 - b.used, 1)

put_nat : Bits, U64 -> Bits
put_nat = |b, n| put_big_nat(b, Int.of_u64(n))

put_big_nat : Bits, Int -> Bits
put_big_nat = |b, n| {
    base = Int.of(128)
    var $b = b
    var $rest = n
    while Int.is_gte($rest, base) {
        (q, r) = Int.quot_rem($rest, base) ?? (Int.zero, Int.zero)
        $b = put_bits($b, 8, 128 + low_byte(r))
        $rest = q
    }
    put_bits($b, 8, low_byte($rest))
}

low_byte : Int -> U8
low_byte = |n| (n.to_u64() ?? 0).to_u8_wrap()

put_blob : Bits, List(U8) -> Bits
put_blob = |b, bytes| {
    var $out = pad(b).bytes
    for chunk in bytes.chunks_of(255) {
        $out = $out.append(chunk.len().to_u8_wrap()).concat(chunk)
    }
    { bytes: $out.append(0), last: 0, used: 0 }
}

put_list : Bits, List(a), (Bits, a -> Bits) -> Bits
put_list = |b, items, put| {
    var $b = b
    for item in items {
        $b = put(put_bits($b, 1, 1), item)
    }
    put_bits($b, 1, 0)
}

put_term : Bits, List(U64), Uplc -> Bits
put_term = |b, scope, term| match term {
    Var(x) => put_nat(put_bits(b, 4, 0), index_of(scope, x))
    Delay(t) => put_term(put_bits(b, 4, 1), scope, t)
    Lam(x, t) => put_term(put_bits(b, 4, 2), scope.append(x), t)
    App(f, a) => put_term(put_term(put_bits(b, 4, 3), scope, f), scope, a)
    Const(c) => put_const(put_list(put_bits(b, 4, 4), kind_tags(Const.kind(c)), |o, tag| put_bits(o, 4, tag)), c)
    Force(t) => put_term(put_bits(b, 4, 5), scope, t)
    Error => put_bits(b, 4, 6)
    Builtin(f) => put_bits(put_bits(b, 4, 7), 7, f.to_u8_wrap())
    Constr(tag, args) => put_list(put_nat(put_bits(b, 4, 8), tag), args, |o, t| put_term(o, scope, t))
    Case(s, branches) => put_list(put_term(put_bits(b, 4, 9), scope, s), branches, |o, t| put_term(o, scope, t))
}

index_of : List(U64), U64 -> U64
index_of = |scope, x| match scope.find_last_index(|y| y == x) {
    Ok(i) => scope.len() - i
    Err(_) => {
        crash "unbound variable ${x.to_str()}"
    }
}

kind_tags : Kind -> List(U8)
kind_tags = |k| match k {
    KInt => [0]
    KBytes => [1]
    KStr => [2]
    KUnit => [3]
    KBool => [4]
    KData => [8]
    KValue => [13]
    KList(x) => [7, 5].concat(kind_tags(x))
    KPair(x, y) => [7, 7, 6].concat(kind_tags(x)).concat(kind_tags(y))
}

put_const : Bits, Const -> Bits
put_const = |b, c| match c {
    CInt(n) => {
        double = Int.times(n, Int.of(2))
        put_big_nat(b, if n.is_negative() { Int.minus(Int.negate(double), Int.one) } else { double })
    }
    CBytes(bytes) => put_blob(b, bytes)
    CStr(s) => put_blob(b, s.to_utf8())
    CUnit => b
    CBool(x) => put_bits(b, 1, if x { 1 } else { 0 })
    CData(d) => put_blob(b, Data.to_cbor(d))
    CList(_, items) => put_list(b, items, put_const)
    CPair(x, y) => put_const(put_const(b, x), y)
    CValue(_) => {
        crash "values are built while a script runs, never written in it"
    }
}

# ---- reading ----

Reader : { bytes : List(U8), at : U64 }

Got(a) : Try((a, Reader), [BadFlat(U64)])

get_bits : Reader, U64 -> Got(U64)
get_bits = |r, count| {
    var $value = 0
    var $i = r.at
    while $i < r.at + count {
        byte = r.bytes.get($i // 8) ? |_| BadFlat(r.at)
        shift = (7 - $i % 8).to_u8_wrap()
        $value = $value * 2 + byte.shr_wrap(shift).bitwise_and(1).to_u64()
        $i = $i + 1
    }
    Ok(($value, { ..r, at: $i }))
}

get_nat : Reader -> Got(U64)
get_nat = |r| {
    (n, next) = get_big_nat(r)?
    small = n.to_u64() ? |_| BadFlat(r.at)
    Ok((small, next))
}

get_big_nat : Reader -> Got(Int)
get_big_nat = |r| {
    (byte, next) = get_bits(r, 8)?
    if byte < 128 {
        return Ok((Int.of_u64(byte), next))
    }
    (rest, end) = get_big_nat(next)?
    Ok((Int.plus(Int.times(rest, Int.of(128)), Int.of_u64(byte - 128)), end))
}

get_blob : Reader -> Got(List(U8))
get_blob = |r| {
    var $at = r.at // 8 + 1
    var $out = []
    var $size = (r.bytes.get($at) ? |_| BadFlat(r.at)).to_u64()
    while $size > 0 {
        $out = $out.concat(r.bytes.sublist({ start: $at + 1, len: $size }))
        $at = $at + 1 + $size
        $size = (r.bytes.get($at) ? |_| BadFlat(r.at)).to_u64()
    }
    Ok(($out, { ..r, at: ($at + 1) * 8 }))
}

# Terms come back with fresh names, so reading also threads the next free name.
get_term : Reader, List(U64), U64 -> Got((Uplc, U64))
get_term = |r, scope, fresh| {
    (tag, next) = get_bits(r, 4)?
    match tag {
        0 => {
            (i, end) = get_nat(next)?
            if i == 0 or i > scope.len() {
                return Err(BadFlat(r.at))
            }
            name = scope.get(scope.len() - i) ? |_| BadFlat(r.at)
            Ok(((Uplc.Var(name), fresh), end))
        }
        1 => {
            ((t, f), end) = get_term(next, scope, fresh)?
            Ok(((Uplc.Delay(t), f), end))
        }
        2 => {
            ((t, f), end) = get_term(next, scope.append(fresh), fresh + 1)?
            Ok(((Uplc.Lam(fresh, t), f), end))
        }
        3 => {
            ((g, f1), mid) = get_term(next, scope, fresh)?
            ((a, f2), end) = get_term(mid, scope, f1)?
            Ok(((Uplc.App(g, a), f2), end))
        }
        4 => {
            (tags, mid) = get_tags(next)?
            (kind, _) = parse_kind(tags, r.at)?
            (c, end) = get_const(mid, kind)?
            Ok(((Uplc.Const(c), fresh), end))
        }
        5 => {
            ((t, f), end) = get_term(next, scope, fresh)?
            Ok(((Uplc.Force(t), f), end))
        }
        6 => Ok(((Uplc.Error, fresh), next))
        7 => {
            (b, end) = get_bits(next, 7)?
            Ok(((Uplc.Builtin(b), fresh), end))
        }
        8 => {
            (n, mid) = get_nat(next)?
            ((args, f), end) = get_terms(mid, scope, fresh)?
            Ok(((Uplc.Constr(n, args), f), end))
        }
        9 => {
            ((s, f1), mid) = get_term(next, scope, fresh)?
            ((branches, f2), end) = get_terms(mid, scope, f1)?
            Ok(((Uplc.Case(s, branches), f2), end))
        }
        _ => Err(BadFlat(r.at))
    }
}

get_terms : Reader, List(U64), U64 -> Got((List(Uplc), U64))
get_terms = |r, scope, fresh| {
    var $out = []
    var $fresh = fresh
    (first, after) = get_bits(r, 1)?
    var $more = first
    var $r = after
    while $more == 1 {
        ((t, f), mid) = get_term($r, scope, $fresh)?
        (flag, end) = get_bits(mid, 1)?
        $out = $out.append(t)
        $fresh = f
        $more = flag
        $r = end
    }
    Ok((($out, $fresh), $r))
}

get_tags : Reader -> Got(List(U64))
get_tags = |r| {
    var $out = []
    (first, after) = get_bits(r, 1)?
    var $more = first
    var $r = after
    while $more == 1 {
        (tag, mid) = get_bits($r, 4)?
        (flag, end) = get_bits(mid, 1)?
        $out = $out.append(tag)
        $more = flag
        $r = end
    }
    Ok(($out, $r))
}

parse_kind : List(U64), U64 -> Try((Kind, List(U64)), [BadFlat(U64)])
parse_kind = |tags, at| match tags {
    [0, .. as rest] => Ok((Kind.KInt, rest))
    [1, .. as rest] => Ok((Kind.KBytes, rest))
    [2, .. as rest] => Ok((Kind.KStr, rest))
    [3, .. as rest] => Ok((Kind.KUnit, rest))
    [4, .. as rest] => Ok((Kind.KBool, rest))
    [8, .. as rest] => Ok((Kind.KData, rest))
    [13, .. as rest] => Ok((Kind.KValue, rest))
    [7, 5, .. as rest] => {
        (k, end) = parse_kind(rest, at)?
        Ok((Kind.KList(k), end))
    }
    [7, 7, 6, .. as rest] => {
        (x, mid) = parse_kind(rest, at)?
        (y, end) = parse_kind(mid, at)?
        Ok((Kind.KPair(x, y), end))
    }
    _ => Err(BadFlat(at))
}

get_const : Reader, Kind -> Got(Const)
get_const = |r, kind| match kind {
    KInt => {
        (n, end) = get_big_nat(r)?
        (half, odd) = Int.quot_rem(n, Int.of(2)) ?? (Int.zero, Int.zero)
        Ok((Const.CInt(if odd.is_zero() { half } else { Int.minus(Int.of(-1), half) }), end))
    }
    KBytes => {
        (bytes, end) = get_blob(r)?
        Ok((Const.CBytes(bytes), end))
    }
    KStr => {
        (bytes, end) = get_blob(r)?
        Ok((Const.CStr(Str.from_utf8_lossy(bytes)), end))
    }
    KUnit => Ok((Const.CUnit, r))
    KBool => {
        (bit, end) = get_bits(r, 1)?
        Ok((Const.CBool(bit == 1), end))
    }
    KData => {
        (bytes, end) = get_blob(r)?
        d = Data.from_cbor(bytes) ? |_| BadFlat(r.at)
        Ok((Const.CData(d), end))
    }
    KValue => Err(BadFlat(r.at))
    KList(k) => {
        var $out = []
        (first, after) = get_bits(r, 1)?
        var $more = first
        var $r = after
        while $more == 1 {
            (c, mid) = get_const($r, k)?
            (flag, end) = get_bits(mid, 1)?
            $out = $out.append(c)
            $more = flag
            $r = end
        }
        Ok((Const.CList(k, $out), $r))
    }
    KPair(j, k) => {
        (x, mid) = get_const(r, j)?
        (y, end) = get_const(mid, k)?
        Ok((Const.CPair(x, y), end))
    }
}

# ---- text ----

show : Uplc -> Str
show = |term| match term {
    Var(x) => "v${x.to_str()}"
    Lam(x, t) => "(lam v${x.to_str()} ${show(t)})"
    App(f, a) => "[${show(f)} ${show(a)}]"
    Delay(t) => "(delay ${show(t)})"
    Force(t) => "(force ${show(t)})"
    Const(c) => "(con ${Const.kind(c).show()} ${c.show()})"
    Builtin(b) => "(builtin ${Prim.name(b)})"
    Error => "(error)"
    Constr(i, args) => "(constr ${i.to_str()}${show_all(args)})"
    Case(s, branches) => "(case ${show(s)}${show_all(branches)})"
}

show_all : List(Uplc) -> Str
show_all = |terms| terms.map(|t| " ${show(t)}")->Str.join_with("")

sample : Uplc
sample = Uplc.Lam(1, Uplc.App(
    Uplc.App(Uplc.Force(Uplc.Builtin(Prim.mk_cons)), Uplc.Const(Const.CData(Data.B([1, 2])))),
    Uplc.Case(Uplc.Var(1), [
        Uplc.Constr(2, [Uplc.Delay(Uplc.Error), Uplc.Const(Const.CPair(Const.CInt(Int.of(-300)), Const.CBool(Bool.True)))]),
        Uplc.Const(Const.CList(Kind.KBytes, [Const.CBytes([]), Const.CBytes(List.repeat(5, 300))])),
    ]),
))

expect Uplc.from_script(Uplc.to_script(sample)) == Ok(sample)
expect Hex.encode(Uplc.to_flat(Uplc.Lam(1, Uplc.Const(Const.CUnit)))) == "0101002499"
