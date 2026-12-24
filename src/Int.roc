# Unbounded integers, as Plutus defines them.
#
# Values that fit in 128 bits stay machine integers; larger ones are a sign and base-2^32 limbs,
# least significant first. Every value has exactly one representation, so equality is structural.

Int := [Small(I128), Big({ neg : Bool, mag : List(U32) })].{
    zero : Int
    zero = Int.Small(0)

    one : Int
    one = Int.Small(1)

    of : I128 -> Int
    of = |n| Int.Small(n)

    of_u64 : U64 -> Int
    of_u64 = |n| Int.Small(n.to_i128())

    to_i128 : Int -> Try(I128, [TooBig])
    to_i128 = |a| match a {
        Small(n) => Ok(n)
        Big(_) => Err(TooBig)
    }

    to_u64 : Int -> Try(U64, [TooBig])
    to_u64 = |a| match a {
        Small(n) => if n >= 0 and n <= 18446744073709551615 { Ok(n.to_u64_wrap()) } else { Err(TooBig) }
        Big(_) => Err(TooBig)
    }

    is_eq : Int, Int -> Bool
    is_eq = |a, b| match (a, b) {
        (Small(x), Small(y)) => x == y
        (Big(x), Big(y)) => x.neg == y.neg and x.mag == y.mag
        _ => Bool.False
    }

    to_hash : Int, Hasher -> Hasher
    to_hash = |a, h| match a {
        Small(x) => x.to_hash(h)
        Big(x) => x.mag.to_hash(h)
    }

    compare : Int, Int -> [LT, EQ, GT]
    compare = |a, b| match (a, b) {
        (Small(x), Small(y)) => order(x, y)
        _ => {
            x = Int.parts(a)
            y = Int.parts(b)
            if x.neg != y.neg {
                if x.neg { LT } else { GT }
            } else if x.neg {
                Int.mag_cmp(y.mag, x.mag)
            } else {
                Int.mag_cmp(x.mag, y.mag)
            }
        }
    }

    is_lt : Int, Int -> Bool
    is_lt = |a, b| Int.compare(a, b) == LT

    is_lte : Int, Int -> Bool
    is_lte = |a, b| Int.compare(a, b) != GT

    is_gt : Int, Int -> Bool
    is_gt = |a, b| Int.compare(a, b) == GT

    is_gte : Int, Int -> Bool
    is_gte = |a, b| Int.compare(a, b) != LT

    is_negative : Int -> Bool
    is_negative = |a| match a {
        Small(x) => x < 0
        Big(x) => x.neg
    }

    is_zero : Int -> Bool
    is_zero = |a| a == Int.zero

    negate : Int -> Int
    negate = |a| Int.minus(Int.zero, a)

    abs : Int -> Int
    abs = |a| if Int.is_negative(a) { Int.negate(a) } else { a }

    plus : Int, Int -> Int
    plus = |a, b| match (a, b) {
        (Small(x), Small(y)) => match x.plus_try(y) {
            Ok(s) => Int.Small(s)
            Err(_) => Int.big_plus(a, b, Bool.False)
        }
        _ => Int.big_plus(a, b, Bool.False)
    }

    minus : Int, Int -> Int
    minus = |a, b| match (a, b) {
        (Small(x), Small(y)) => match x.minus_try(y) {
            Ok(s) => Int.Small(s)
            Err(_) => Int.big_plus(a, b, Bool.True)
        }
        _ => Int.big_plus(a, b, Bool.True)
    }

    times : Int, Int -> Int
    times = |a, b| match (a, b) {
        (Small(x), Small(y)) => match x.times_try(y) {
            Ok(s) => Int.Small(s)
            Err(_) => Int.big_times(a, b)
        }
        _ => Int.big_times(a, b)
    }

    # Truncated division: the quotient rounds toward zero, the remainder takes the dividend's sign.
    quot_rem : Int, Int -> Try((Int, Int), [DivByZero])
    quot_rem = |a, b| {
        if Int.is_zero(b) {
            return Err(DivByZero)
        }
        x = Int.parts(a)
        y = Int.parts(b)
        match (a, b) {
            (Small(p), Small(q)) if q != -1 => {
                quotient = p // q
                Ok((Int.Small(quotient), Int.Small(p - quotient * q)))
            }
            _ => {
                (q, r) = Int.mag_divmod(x.mag, y.mag)
                Ok((Int.from_parts(x.neg != y.neg, q), Int.from_parts(x.neg, r)))
            }
        }
    }

    # Floored division: the quotient rounds down, the remainder takes the divisor's sign.
    div_mod : Int, Int -> Try((Int, Int), [DivByZero])
    div_mod = |a, b| {
        (q, r) = Int.quot_rem(a, b)?
        if Int.is_zero(r) or Int.is_negative(r) == Int.is_negative(b) {
            Ok((q, r))
        } else {
            Ok((Int.minus(q, Int.one), Int.plus(r, b)))
        }
    }

    # Number of 64-bit words of the absolute value, the unit in which Plutus prices integers.
    words : Int -> U64
    words = |a| {
        limbs = Int.parts(a).mag.len()
        if limbs == 0 { 1 } else { (limbs + 1) // 2 }
    }

    # Big-endian bytes of the absolute value, without leading zeros.
    to_bytes : Int -> List(U8)
    to_bytes = |a| {
        var $out = []
        for limb in Int.parts(a).mag.iter_rev() {
            for shift in [24, 16, 8, 0] {
                byte = limb.shr_wrap(shift).to_u8_wrap()
                if byte != 0 or !$out.is_empty() {
                    $out = $out.append(byte)
                }
            }
        }
        $out
    }

    from_bytes : List(U8) -> Int
    from_bytes = |bytes| {
        var $acc = Int.zero
        for byte in bytes {
            $acc = Int.plus(Int.times($acc, Int.Small(256)), Int.Small(byte.to_i128()))
        }
        $acc
    }

    to_str : Int -> Str
    to_str = |a| match a {
        Small(n) => n.to_str()
        Big(_) => {
            chunk = Int.Small(1000000000000000000)
            var $rest = Int.abs(a)
            var $out = ""
            while !Int.is_zero($rest) {
                (q, r) = Int.quot_rem($rest, chunk) ?? (Int.zero, Int.zero)
                digits = Int.to_str(r)
                $out = if Int.is_zero(q) {
                    digits.concat($out)
                } else {
                    "0".repeat(18 - digits.count_utf8_bytes()).concat(digits).concat($out)
                }
                $rest = q
            }
            if Int.is_negative(a) { "-".concat($out) } else { $out }
        }
    }

    from_digits : Str -> Try(Int, [BadNumber])
    from_digits = |text| {
        negative = text.starts_with("-")
        digits = text.drop_prefix("-").to_utf8()
        if digits.is_empty() {
            return Err(BadNumber)
        }
        var $acc = Int.zero
        for d in digits {
            if d < '0' or d > '9' {
                return Err(BadNumber)
            }
            $acc = Int.plus(Int.times($acc, Int.Small(10)), Int.Small((d - '0').to_i128()))
        }
        Ok(if negative { Int.negate($acc) } else { $acc })
    }

    # ---- limbs ----

    parts : Int -> { neg : Bool, mag : List(U32) }
    parts = |a| match a {
        Big(p) => p
        Small(n) => {
            var $rest = if n < 0 { (0.U128).minus_wrap(n.to_u128_wrap()) } else { n.to_u128_wrap() }
            var $mag = []
            while $rest > 0 {
                $mag = $mag.append($rest.to_u32_wrap())
                $rest = $rest.shr_wrap(32)
            }
            { neg: n < 0, mag: $mag }
        }
    }

    from_parts : Bool, List(U32) -> Int
    from_parts = |neg, raw| {
        mag = Int.trim(raw)
        limb = |i| (mag.get(i) ?? 0).to_u128()
        if mag.len() <= 4 {
            value = limb(0)
                .bitwise_or(limb(1).shl_wrap(32))
                .bitwise_or(limb(2).shl_wrap(64))
                .bitwise_or(limb(3).shl_wrap(96))
            top = 170141183460469231731687303715884105728.U128
            if value < top {
                n = value.to_i128_wrap()
                return Int.Small(if neg { 0 - n } else { n })
            }
            if neg and value == top {
                return Int.Small(value.to_i128_wrap())
            }
        }
        Int.Big({ neg, mag })
    }

    trim : List(U32) -> List(U32)
    trim = |mag| {
        var $n = mag.len()
        while $n > 0 and (mag.get($n - 1) ?? 0) == 0 {
            $n = $n - 1
        }
        mag.take_first($n)
    }

    mag_cmp : List(U32), List(U32) -> [LT, EQ, GT]
    mag_cmp = |a, b| {
        if a.len() != b.len() {
            return order(a.len(), b.len())
        }
        var $i = a.len()
        while $i > 0 {
            $i = $i - 1
            x = a.get($i) ?? 0
            y = b.get($i) ?? 0
            if x != y {
                return order(x, y)
            }
        }
        EQ
    }

    mag_plus : List(U32), List(U32) -> List(U32)
    mag_plus = |a, b| {
        n = a.len().max(b.len()) + 1
        var $out = List.with_capacity(n)
        var $carry = 0.U64
        var $i = 0
        while $i < n {
            sum = (a.get($i) ?? 0).to_u64() + (b.get($i) ?? 0).to_u64() + $carry
            $out = $out.append(sum.to_u32_wrap())
            $carry = sum.shr_wrap(32)
            $i = $i + 1
        }
        $out
    }

    # Requires a >= b.
    mag_minus : List(U32), List(U32) -> List(U32)
    mag_minus = |a, b| {
        var $out = List.with_capacity(a.len())
        var $borrow = 0.U64
        var $i = 0
        while $i < a.len() {
            x = (a.get($i) ?? 0).to_u64()
            y = (b.get($i) ?? 0).to_u64() + $borrow
            $borrow = if x < y { 1 } else { 0 }
            $out = $out.append((x + $borrow * 4294967296 - y).to_u32_wrap())
            $i = $i + 1
        }
        $out
    }

    big_plus : Int, Int, Bool -> Int
    big_plus = |a, b, flip| {
        x = Int.parts(a)
        y = Int.parts(b)
        y_neg = y.neg != flip
        if x.neg == y_neg {
            Int.from_parts(x.neg, Int.mag_plus(x.mag, y.mag))
        } else if Int.mag_cmp(x.mag, y.mag) == LT {
            Int.from_parts(y_neg, Int.mag_minus(y.mag, x.mag))
        } else {
            Int.from_parts(x.neg, Int.mag_minus(x.mag, y.mag))
        }
    }

    big_times : Int, Int -> Int
    big_times = |a, b| {
        x = Int.parts(a)
        y = Int.parts(b)
        var $out = List.repeat(0.U32, x.mag.len() + y.mag.len() + 1)
        var $i = 0
        for p in x.mag {
            var $carry = 0.U64
            var $j = $i
            for q in y.mag {
                sum = p.to_u64() * q.to_u64() + ($out.get($j) ?? 0).to_u64() + $carry
                $out = $out.set($j, sum.to_u32_wrap()) ?? []
                $carry = sum.shr_wrap(32)
                $j = $j + 1
            }
            $out = $out.set($j, $carry.to_u32_wrap()) ?? []
            $i = $i + 1
        }
        Int.from_parts(x.neg != y.neg, $out)
    }

    # Bit-at-a-time long division. Only values beyond 128 bits come here.
    mag_divmod : List(U32), List(U32) -> (List(U32), List(U32))
    mag_divmod = |a, b| {
        var $quotient = List.repeat(0.U32, a.len())
        var $rest = []
        var $i = a.len()
        while $i > 0 {
            $i = $i - 1
            limb = a.get($i) ?? 0
            var $bits = 0.U32
            var $k = 32.U8
            while $k > 0 {
                $k = $k - 1
                $rest = Int.trim(Int.shift_in($rest, limb.shr_wrap($k).bitwise_and(1)))
                $bits = $bits.shl_wrap(1)
                if Int.mag_cmp($rest, b) != LT {
                    $rest = Int.trim(Int.mag_minus($rest, b))
                    $bits = $bits.bitwise_or(1)
                }
            }
            $quotient = $quotient.set($i, $bits) ?? []
        }
        ($quotient, $rest)
    }

    shift_in : List(U32), U32 -> List(U32)
    shift_in = |mag, bit| {
        var $out = List.with_capacity(mag.len() + 1)
        var $carry = bit
        for limb in mag {
            $out = $out.append(limb.shl_wrap(1).bitwise_or($carry))
            $carry = limb.shr_wrap(31)
        }
        $out.append($carry)
    }
}

order : n, n -> [LT, EQ, GT] where [n.is_lt : n, n -> Bool, n.is_eq : n, n -> Bool]
order = |a, b| if a < b { LT } else if a == b { EQ } else { GT }

parse : Str -> Int
parse = |s| Int.from_digits(s) ?? Int.zero

expect Int.times(parse("340282366920938463463374607431768211456"), parse("-3")).to_str() == "-1020847100762815390390123822295304634368"
expect parse("-170141183460469231731687303715884105728") == Int.Small(-170141183460469231731687303715884105728)
expect Int.negate(parse("-170141183460469231731687303715884105728")).to_str() == "170141183460469231731687303715884105728"
expect {
    a = parse("123456789012345678901234567890123456789012345678901234567890")
    b = parse("-987654321098765432109876543210987654321")
    (q, r) = Int.div_mod(a, b) ?? (Int.zero, Int.zero)
    q.to_str() == "-124999998860937500015" and Int.plus(Int.times(q, b), r) == a and Int.is_negative(r)
}
expect Int.div_mod(Int.of(-7), Int.of(2)) == Ok((Int.of(-4), Int.of(1)))
expect Int.quot_rem(Int.of(-7), Int.of(2)) == Ok((Int.of(-3), Int.of(-1)))
expect Int.from_bytes(Int.to_bytes(parse("36893488147419103233"))) == parse("36893488147419103233")
expect Int.words(parse("18446744073709551616")) == 2
