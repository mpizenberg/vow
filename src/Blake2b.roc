# BLAKE2b (RFC 7693), unkeyed. Cardano hashes scripts, keys and transactions with it.

Blake2b :: [].{
    hash224 : List(U8) -> List(U8)
    hash224 = |bytes| digest(bytes, 28)

    hash256 : List(U8) -> List(U8)
    hash256 = |bytes| digest(bytes, 32)
}

iv : List(U64)
iv = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
]

sigma : List(List(U64))
sigma = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]

# The four state words each of the eight mixing steps of a round works on.
lanes : List((U64, U64, U64, U64))
lanes = [
    (0, 4, 8, 12),
    (1, 5, 9, 13),
    (2, 6, 10, 14),
    (3, 7, 11, 15),
    (0, 5, 10, 15),
    (1, 6, 11, 12),
    (2, 7, 8, 13),
    (3, 4, 9, 14),
]

at : List(U64), U64 -> U64
at = |list, i| list.get(i) ?? 0

put : List(U64), U64, U64 -> List(U64)
put = |list, i, x| list.set(i, x) ?? []

rotr : U64, U8 -> U64
rotr = |x, n| x.shr_wrap(n).bitwise_or(x.shl_wrap(64 - n))

digest : List(U8), U64 -> List(U8)
digest = |bytes, size| {
    var $h = put(iv, 0, at(iv, 0).bitwise_xor(0x01010000).bitwise_xor(size))
    blocks = if bytes.is_empty() { 1 } else { (bytes.len() + 127) // 128 }
    var $block = 0
    while $block < blocks {
        start = $block * 128
        last = $block + 1 == blocks
        counter = if last { bytes.len() } else { start + 128 }
        $h = compress($h, bytes, start, counter, last)
        $block = $block + 1
    }
    var $out = List.with_capacity(64)
    for word in $h {
        for shift in [0, 8, 16, 24, 32, 40, 48, 56] {
            $out = $out.append(word.shr_wrap(shift).to_u8_wrap())
        }
    }
    $out.take_first(size)
}

compress : List(U64), List(U8), U64, U64, Bool -> List(U64)
compress = |h, bytes, start, counter, last| {
    var $m = List.with_capacity(16)
    var $w = 0
    while $w < 16 {
        var $word = 0.U64
        var $b = 8
        while $b > 0 {
            $b = $b - 1
            $word = $word.shl_wrap(8).bitwise_or((bytes.get(start + $w * 8 + $b) ?? 0).to_u64())
        }
        $m = $m.append($word)
        $w = $w + 1
    }
    var $v = h.concat(iv)
    $v = put($v, 12, at($v, 12).bitwise_xor(counter))
    if last {
        $v = put($v, 14, at($v, 14).bitwise_xor(0xffffffffffffffff))
    }
    var $round = 0
    while $round < 12 {
        schedule = sigma.get($round % 10) ?? []
        var $k = 0
        for (a, b, c, d) in lanes {
            x = at($m, at(schedule, $k))
            y = at($m, at(schedule, $k + 1))
            va = at($v, a).plus_wrap(at($v, b)).plus_wrap(x)
            vd = rotr(at($v, d).bitwise_xor(va), 32)
            vc = at($v, c).plus_wrap(vd)
            vb = rotr(at($v, b).bitwise_xor(vc), 24)
            va2 = va.plus_wrap(vb).plus_wrap(y)
            vd2 = rotr(vd.bitwise_xor(va2), 16)
            vc2 = vc.plus_wrap(vd2)
            $v = put(put(put(put($v, a, va2), d, vd2), c, vc2), b, rotr(vb.bitwise_xor(vc2), 63))
            $k = $k + 2
        }
        $round = $round + 1
    }
    h.map_with_index(|word, i| word.bitwise_xor(at($v, i)).bitwise_xor(at($v, i + 8)))
}

expect Blake2b.hash256([]).take_first(4) == [0x0e, 0x57, 0x51, 0xc0]
expect Blake2b.hash224("abc".to_utf8()).take_first(4) == [0x9b, 0xd2, 0x37, 0xb0]
expect Blake2b.hash256(List.repeat('a', 200)).take_first(4) == [0x6b, 0x6e, 0x59, 0xaa]
