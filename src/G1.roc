# The group G1 of the curve BLS12-381: y² = x³ + 4 over the integers modulo a prime. Its elements add
# up, and nobody can tell from a sum how many times an element was added.

import Hex
import Int

# The point (x/z², y/z³), or the identity if z is zero.
G1 := { x : Field, y : Field, z : Field }.{
    ## The number of elements of the group.
    order : Int
    order = Int.from_bytes(hex("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001"))

    generator : G1
    generator = {
        x: field(hex("17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb")),
        y: field(hex("08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1")),
        z: one,
    }

    is_eq : G1, G1 -> Bool
    is_eq = |a, b| {
        (aa, bb) = (squared(a.z), squared(b.z))
        if a.z == zero or b.z == zero {
            a.z == b.z
        } else {
            product(a.x, bb) == product(b.x, aa) and product(a.y, product(b.z, bb)) == product(b.y, product(a.z, aa))
        }
    }

    plus : G1, G1 -> G1
    plus = |a, b| {
        if a.z == zero {
            return b
        }
        if b.z == zero {
            return a
        }
        (aa, bb) = (squared(a.z), squared(b.z))
        (u, v) = (product(a.x, bb), product(b.x, aa))
        (s, t) = (product(a.y, product(b.z, bb)), product(b.y, product(a.z, aa)))
        if u == v {
            return if s == t { doubled(a) } else { identity }
        }
        (h, r) = (minus(v, u), minus(t, s))
        hh = squared(h)
        hhh = product(h, hh)
        w = product(u, hh)
        x = minus(minus(squared(r), hhh), sum(w, w))
        { x, y: minus(product(r, minus(w, x)), product(s, hhh)), z: product(h, product(a.z, b.z)) }
    }

    times : G1, Int -> G1
    times = |a, n| {
        (_, scalar) = Int.div_mod(n, G1.order) ?? (Int.zero, Int.zero)
        by_bits(scalar.to_bytes(), identity, doubled, |x| G1.plus(x, a))
    }

    ## Its horizontal coordinate, with three bits on top: a mark, whether it is the identity, and
    ## which of the two points with this coordinate it is.
    compress : G1 -> List(U8)
    compress = |a| if a.z == zero { at_infinity } else {
        inverse = power(a.z, bytes_of(before(prime, limbs([2])).difference))
        square = squared(inverse)
        x = bytes_of(product(a.x, product(square, plain_one)))
        [(x.first() ?? 0) + (if is_upper(product(a.y, product(square, inverse))) { 0xa0 } else { 0x80 })].concat(x.drop_first(1))
    }

    ## Refuses points of the curve that are outside the group, as the ledger does.
    uncompress : List(U8) -> Try(G1, [NotAPoint])
    uncompress = |bytes| {
        top = bytes.first() ?? 0
        if bytes == at_infinity {
            return Ok(identity)
        }
        number = [top % 32].concat(bytes.drop_first(1))
        if bytes.len() != 48 or top < 0x80 or top >= 0xc0 or !before(limbs(number), prime).is_less {
            return Err(NotAPoint)
        }
        x = field(number)
        square = sum(product(x, squared(x)), field([4]))
        root = power(square, a_quarter)
        point = { x, y: if is_upper(root) == (top >= 0xa0) { root } else { minus(zero, root) }, z: one }
        in_group = by_bits(G1.order.to_bytes(), identity, doubled, |p| G1.plus(p, point)).z == zero
        if squared(root) == square and in_group { Ok(point) } else { Err(NotAPoint) }
    }
}

identity : G1
identity = { x: one, y: one, z: zero }

at_infinity : List(U8)
at_infinity = [0xc0].concat(List.repeat(0, 47))

hex : Str -> List(U8)
hex = |text| Hex.decode(text) ?? []

doubled : G1 -> G1
doubled = |a| {
    twice = |n| sum(n, n)
    (xx, yy) = (squared(a.x), squared(a.y))
    d = twice(twice(product(a.x, yy)))
    e = sum(twice(xx), xx)
    x = minus(squared(e), twice(d))
    { x, y: minus(product(e, minus(d, x)), twice(twice(twice(squared(yy))))), z: twice(product(a.y, a.z)) }
}

# Goes through the bits of a number from the highest one.
by_bits : List(U8), a, (a -> a), (a -> a) -> a
by_bits = |bytes, start, twice, once| {
    var $acc = start
    for byte in bytes {
        for bit in [128, 64, 32, 16, 8, 4, 2, 1] {
            $acc = twice($acc)
            if byte.bitwise_and(bit) != 0 {
                $acc = once($acc)
            }
        }
    }
    $acc
}

# ---- numbers modulo the prime ----

# Six limbs, least significant first, of the number times 2^384. With this factor a product is reduced
# without dividing (Montgomery).
Field : List(U64)

prime : Field
prime = limbs(hex("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab"))

# A square to this power is one of its roots: a quarter of the prime plus one.
a_quarter : List(U8)
a_quarter = hex("0680447a8e5ff9a692c6e9ed90d2eb35d91dd2e13ce144afd9cc34a83dac3d8907aaffffac54ffffee7fbfffffffeaab")

zero : Field
zero = limbs([])

one : Field
one = field([1])

plain_one : Field
plain_one = limbs([1])

limbs : List(U8) -> Field
limbs = |bytes| {
    padded = List.repeat(0, 48 - bytes.len().min(48)).concat(bytes)
    padded.chunks_of(8).rev().map(|chunk| chunk.fold(0, |n, b| n * 256 + b.to_u64()))
}

bytes_of : Field -> List(U8)
bytes_of = |a| a.rev().join_map(|limb| [56, 48, 40, 32, 24, 16, 8, 0].map(|k| limb.shr_wrap(k).to_u8_wrap()))

field : List(U8) -> Field
field = |bytes| product(limbs(bytes), limbs(hex("11988fe592cae3aa9a793e85b519952d67eb88a9939d83c08de5476c4c95b6d50a76e6a609d104f1f4df1f341c341746")))

is_upper : Field -> Bool
is_upper = |a| {
    plain = product(a, plain_one)
    before(prime, added(plain, plain)).is_less
}

added : Field, Field -> Field
added = |a, b| {
    var $out = List.with_capacity(6)
    var $carry = 0.U128
    for i in [0, 1, 2, 3, 4, 5] {
        n = (a.get(i) ?? 0).to_u128() + (b.get(i) ?? 0).to_u128() + $carry
        $out = $out.append(n.to_u64_wrap())
        $carry = n.shr_wrap(64)
    }
    $out
}

# What is left of `a` without `b`, plus 2^384 if `a` is less.
before : Field, Field -> { difference : Field, is_less : Bool }
before = |a, b| {
    var $out = List.with_capacity(6)
    var $borrow = 0.U128
    for i in [0, 1, 2, 3, 4, 5] {
        n = 18446744073709551616 + (a.get(i) ?? 0).to_u128() - (b.get(i) ?? 0).to_u128() - $borrow
        $out = $out.append(n.to_u64_wrap())
        $borrow = 1 - n.shr_wrap(64)
    }
    { difference: $out, is_less: $borrow == 1 }
}

reduced : Field -> Field
reduced = |a| {
    less = before(a, prime)
    if less.is_less { a } else { less.difference }
}

sum : Field, Field -> Field
sum = |a, b| reduced(added(a, b))

minus : Field, Field -> Field
minus = |a, b| {
    less = before(a, b)
    if less.is_less { added(less.difference, prime) } else { less.difference }
}

product : Field, Field -> Field
product = |a, b| {
    var $sum = zero
    for x in a {
        first = ($sum.get(0) ?? 0).to_u128() + x.to_u128() * (b.get(0) ?? 0).to_u128()
        # This many primes make the lowest limb vanish.
        m = first.to_u64_wrap().times_wrap(0x89f3fffcfffcfffd).to_u128()
        var $carry = first.shr_wrap(64)
        var $other = (first.to_u64_wrap().to_u128() + m * (prime.get(0) ?? 0).to_u128()).shr_wrap(64)
        var $next = List.with_capacity(6)
        for j in [1, 2, 3, 4, 5] {
            n = ($sum.get(j) ?? 0).to_u128() + x.to_u128() * (b.get(j) ?? 0).to_u128() + $carry
            k = n.to_u64_wrap().to_u128() + m * (prime.get(j) ?? 0).to_u128() + $other
            $next = $next.append(k.to_u64_wrap())
            $carry = n.shr_wrap(64)
            $other = k.shr_wrap(64)
        }
        $sum = $next.append(($carry + $other).to_u64_wrap())
    }
    reduced($sum)
}

squared : Field -> Field
squared = |a| product(a, a)

power : Field, List(U8) -> Field
power = |a, n| by_bits(n, one, squared, |x| product(x, a))

# ---- tests ----

expect G1.compress(G1.generator) == hex("97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb")
expect G1.uncompress(G1.compress(G1.generator)) == Ok(G1.generator)
expect G1.uncompress(G1.compress(identity)) == Ok(identity)
expect G1.plus(G1.times(G1.generator, Int.of(-1)), G1.generator) == identity
expect G1.plus(G1.times(G1.generator, Int.of(2)), G1.generator) == G1.times(G1.generator, Int.of(3))
# A point of the curve outside the group.
expect G1.uncompress(hex("a000000000000000000000000054686973206973206120736563726574206d65737361676520666f7220416c6963652e")) == Err(NotAPoint)
# Computed by another program.
expect {
    secret = Int.from_digits("42435875175126190479447740508185965837690552500527637822603658699938581184513") ?? Int.zero
    G1.compress(G1.times(G1.generator, secret)) == hex("8ae45d4463406206d4ddd77212fa559fdd26b776b35e238e1ecb2e35ed890797f0ce64c757f70c90e567e81f802352ac")
}
