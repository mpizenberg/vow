# Plutus `Data`, the only shape in which datums, redeemers and transactions reach a script.

import Int
import Hex

Data := [
    Constr(U64, List(Data)),
    Map(List((Data, Data))),
    Array(List(Data)),
    I(Int),
    B(List(U8)),
].{
    int : I128 -> Data
    int = |n| Data.I(Int.of(n))

    is_eq : Data, Data -> Bool
    is_eq = |a, b| match (a, b) {
        (I(x), I(y)) => x == y
        (B(x), B(y)) => x == y
        (Array(x), Array(y)) => all_eq(x, y)
        (Constr(i, x), Constr(j, y)) => i == j and all_eq(x, y)
        (Map(x), Map(y)) => all_eq(x.map(|(k, _)| k), y.map(|(k, _)| k)) and all_eq(x.map(|(_, v)| v), y.map(|(_, v)| v))
        _ => Bool.False
    }

    # Size in 64-bit words, the unit in which Plutus prices data.
    words : Data -> U64
    words = |d| match d {
        I(n) => 4 + n.words()
        B(bytes) => 4 + bytes_words(bytes)
        Array(items) => items.fold(4, |sum, x| sum + Data.words(x))
        Constr(_, items) => items.fold(4, |sum, x| sum + Data.words(x))
        Map(pairs) => pairs.fold(4, |sum, (k, v)| sum + Data.words(k) + Data.words(v))
    }

    # Number of nodes, the unit in which Plutus prices reading a value.
    nodes : Data -> U64
    nodes = |d| match d {
        I(_) | B(_) => 1
        Array(items) => items.fold(1, |sum, x| sum + Data.nodes(x))
        Constr(_, items) => items.fold(1, |sum, x| sum + Data.nodes(x))
        Map(pairs) => pairs.fold(1, |sum, (k, v)| sum + Data.nodes(k) + Data.nodes(v))
    }

    bytes_words : List(U8) -> U64
    bytes_words = |bytes| if bytes.is_empty() { 1 } else { (bytes.len() - 1) // 8 + 1 }

    # CBOR exactly as the `serialiseData` builtin and the ledger produce it.
    to_cbor : Data -> List(U8)
    to_cbor = |d| write([], d)

    from_cbor : List(U8) -> Try(Data, [BadCbor(U64)])
    from_cbor = |bytes| {
        (d, end) = read(bytes, 0)?
        if end == bytes.len() { Ok(d) } else { Err(BadCbor(end)) }
    }

    # CBOR item header: major type and argument.
    cbor_head : List(U8), U8, U64 -> List(U8)
    cbor_head = |out, major, n| {
        m = major * 32
        byte = |shift| n.shr_wrap(shift).to_u8_wrap()
        if n < 24 {
            out.append(m + n.to_u8_wrap())
        } else if n < 256 {
            out.append(m + 24).append(byte(0))
        } else if n < 65536 {
            out.append(m + 25).append(byte(8)).append(byte(0))
        } else if n < 4294967296 {
            out.append(m + 26).append(byte(24)).append(byte(16)).append(byte(8)).append(byte(0))
        } else {
            var $out = out.append(m + 27)
            for shift in [56, 48, 40, 32, 24, 16, 8, 0] {
                $out = $out.append(byte(shift))
            }
            $out
        }
    }

    cbor_int : List(U8), Int -> List(U8)
    cbor_int = |out, n| {
        magnitude = if n.is_negative() { Int.minus(Int.negate(n), Int.one) } else { n }
        major = if n.is_negative() { 1 } else { 0 }
        match magnitude.to_u64() {
            Ok(small) => Data.cbor_head(out, major, small)
            Err(_) => Data.cbor_bytes(out.append(0xc2 + major), magnitude.to_bytes())
        }
    }

    cbor_bytes : List(U8), List(U8) -> List(U8)
    cbor_bytes = |out, bytes| {
        if bytes.len() <= 64 {
            Data.cbor_head(out, 2, bytes.len()).concat(bytes)
        } else {
            var $out = out.append(0x5f)
            for chunk in bytes.chunks_of(64) {
                $out = Data.cbor_head($out, 2, chunk.len()).concat(chunk)
            }
            $out.append(0xff)
        }
    }

    # The textual form used in UPLC programs.
    to_str : Data -> Str
    to_str = |d| match d {
        I(n) => "I ${n.to_str()}"
        B(bytes) => "B #${Hex.encode(bytes)}"
        Array(items) => "List [${items.map(Data.to_str)->Str.join_with(", ")}]"
        Constr(i, items) => "Constr ${i.to_str()} [${items.map(Data.to_str)->Str.join_with(", ")}]"
        Map(pairs) => {
            entries = pairs.map(|(k, v)| "(${Data.to_str(k)}, ${Data.to_str(v)})")
            "Map [${entries->Str.join_with(", ")}]"
        }
    }
}

all_eq : List(Data), List(Data) -> Bool
all_eq = |xs, ys| {
    if xs.len() != ys.len() {
        return Bool.False
    }
    var $i = 0
    for x in xs {
        match ys.get($i) {
            Ok(y) => if !Data.is_eq(x, y) {
                return Bool.False
            }
            Err(_) => return Bool.False
        }
        $i = $i + 1
    }
    Bool.True
}

write : List(U8), Data -> List(U8)
write = |out, d| match d {
    I(n) => Data.cbor_int(out, n)
    B(bytes) => Data.cbor_bytes(out, bytes)
    Array(items) => write_list(out, items)
    Map(pairs) => {
        var $out = Data.cbor_head(out, 5, pairs.len())
        for (k, v) in pairs {
            $out = write(write($out, k), v)
        }
        $out
    }
    Constr(i, items) => {
        if i < 7 {
            write_list(Data.cbor_head(out, 6, 121 + i), items)
        } else if i < 128 {
            write_list(Data.cbor_head(out, 6, 1280 + i - 7), items)
        } else {
            write_list(Data.cbor_head(Data.cbor_head(Data.cbor_head(out, 6, 102), 4, 2), 0, i), items)
        }
    }
}

write_list : List(U8), List(Data) -> List(U8)
write_list = |out, items| {
    if items.is_empty() {
        return out.append(0x80)
    }
    var $out = out.append(0x9f)
    for item in items {
        $out = write($out, item)
    }
    $out.append(0xff)
}

Read(a) : Try((a, U64), [BadCbor(U64)])

read_head : List(U8), U64 -> Read({ major : U8, n : U64, indefinite : Bool })
read_head = |bytes, at| {
    first = bytes.get(at) ? |_| BadCbor(at)
    major = first // 32
    low = first % 32
    if low < 24 {
        return Ok(({ major, n: low.to_u64(), indefinite: Bool.False }, at + 1))
    }
    sized = major == 2 or major == 4 or major == 5
    if low == 31 and sized {
        return Ok(({ major, n: 0, indefinite: Bool.True }, at + 1))
    }
    size = match low {
        24 => 1
        25 => 2
        26 => 4
        27 => 8
        _ => return Err(BadCbor(at))
    }
    if at + 1 + size > bytes.len() {
        return Err(BadCbor(at))
    }
    n = bytes.sublist({ start: at + 1, len: size }).fold(0.U64, |acc, b| acc * 256 + b.to_u64())
    # Every element takes at least a byte.
    if sized and n > bytes.len() {
        return Err(BadCbor(at))
    }
    Ok(({ major, n, indefinite: Bool.False }, at + 1 + size))
}

read : List(U8), U64 -> Read(Data)
read = |bytes, at| {
    (h, next) = read_head(bytes, at)?
    match h.major {
        0 => Ok((Data.I(Int.of_u64(h.n)), next))
        1 => Ok((Data.I(Int.minus(Int.of(-1), Int.of_u64(h.n))), next))
        2 => {
            (raw, end) = read_bytes(bytes, at)?
            Ok((Data.B(raw), end))
        }
        4 => {
            (items, end) = read_items(bytes, next, h)?
            Ok((Data.Array(items), end))
        }
        5 => {
            count = { ..h, n: h.n * 2 }
            (items, end) = read_items(bytes, next, count)?
            pairs = items.chunks_of(2).map(|pair| match pair {
                [k, v] => (k, v)
                _ => (Data.B([]), Data.B([]))
            })
            Ok((Data.Map(pairs), end))
        }
        6 => {
            if h.n == 2 or h.n == 3 {
                (raw, end) = read_bytes(bytes, next)?
                n = Int.from_bytes(raw)
                return Ok((Data.I(if h.n == 2 { n } else { Int.minus(Int.of(-1), n) }), end))
            }
            if h.n == 102 {
                (pair, end) = read(bytes, next)?
                return match pair {
                    Array([I(i), Array(items)]) => match i.to_u64() {
                        Ok(tag) => Ok((Data.Constr(tag, items), end))
                        Err(_) => Err(BadCbor(next))
                    }
                    _ => Err(BadCbor(next))
                }
            }
            tag = if h.n >= 121 and h.n <= 127 {
                h.n - 121
            } else if h.n >= 1280 and h.n <= 1400 {
                h.n - 1280 + 7
            } else {
                return Err(BadCbor(at))
            }
            (fields, end) = read(bytes, next)?
            match fields {
                Array(items) => Ok((Data.Constr(tag, items), end))
                _ => Err(BadCbor(next))
            }
        }
        _ => Err(BadCbor(at))
    }
}

read_bytes : List(U8), U64 -> Read(List(U8))
read_bytes = |bytes, at| {
    (h, next) = read_head(bytes, at)?
    if h.major != 2 {
        return Err(BadCbor(at))
    }
    if !h.indefinite {
        if next + h.n > bytes.len() {
            return Err(BadCbor(at))
        }
        return Ok((bytes.sublist({ start: next, len: h.n }), next + h.n))
    }
    var $out = []
    var $at = next
    while bytes.get($at) != Ok(0xff) {
        (chunk, end) = read_bytes(bytes, $at)?
        $out = $out.concat(chunk)
        $at = end
    }
    Ok(($out, $at + 1))
}

read_items : List(U8), U64, { major : U8, n : U64, indefinite : Bool } -> Read(List(Data))
read_items = |bytes, start, h| {
    var $items = []
    var $at = start
    var $left = h.n
    while if h.indefinite { bytes.get($at) != Ok(0xff) } else { $left > 0 } {
        (item, end) = read(bytes, $at)?
        $items = $items.append(item)
        $at = end
        $left = if h.indefinite { 0 } else { $left - 1 }
    }
    Ok(($items, if h.indefinite { $at + 1 } else { $at }))
}

sample : Data
sample = Data.Constr(1, [
    Data.Map([(Data.B([1, 2]), Data.int(-300))]),
    Data.Array([]),
    Data.B(List.repeat(7, 70)),
    Data.I(Int.times(Int.of_u64(18446744073709551615), Int.of(-9))),
    Data.Constr(9, []),
    Data.Constr(200, [Data.int(24)]),
])

expect Data.from_cbor(Data.to_cbor(sample)) == Ok(sample)
expect Data.from_cbor([0xbb, 0xff, 0, 0, 0, 0, 0, 0, 0]) == Err(BadCbor(0))
expect Hex.encode(Data.to_cbor(Data.Constr(0, [Data.int(1), Data.Array([])]))) == "d8799f0180ff"
expect Data.from_cbor([0x9f, 1]).is_err()
