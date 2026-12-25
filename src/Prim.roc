# Plutus builtin functions by their flat tag: name, number of type arguments (forces) and arity.

Prim :: [].{
    name : U64 -> Str
    name = |f| get(f).name

    forces : U64 -> U64
    forces = |f| get(f).forces

    arity : U64 -> U64
    arity = |f| get(f).arity

    # Execution units of a call whose arguments have the given sizes.
    price : U64, List(U64) -> Try({ cpu : U64, mem : U64 }, [Unpriced(Str)])
    price = |f, sizes| {
        info = get(f)
        cpu = grow(info.cpu, sizes) ? |_| Unpriced(info.name)
        mem = grow(info.mem, sizes) ? |_| Unpriced(info.name)
        Ok({ cpu, mem })
    }

    add = 0.U64
    subtract = 1.U64
    multiply = 2.U64
    divide = 3.U64
    quotient = 4.U64
    remainder = 5.U64
    modulo = 6.U64
    eq_int = 7.U64
    lt_int = 8.U64
    lte_int = 9.U64
    append_bytes = 10.U64
    cons_bytes = 11.U64
    slice_bytes = 12.U64
    len_bytes = 13.U64
    index_bytes = 14.U64
    eq_bytes = 15.U64
    lt_bytes = 16.U64
    lte_bytes = 17.U64
    sha2_256 = 18.U64
    sha3_256 = 19.U64
    blake2b_256 = 20.U64
    verify_ed25519 = 21.U64
    if_then_else = 26.U64
    fst_pair = 29.U64
    snd_pair = 30.U64
    choose_list = 31.U64
    mk_cons = 32.U64
    head_list = 33.U64
    tail_list = 34.U64
    null_list = 35.U64
    choose_data = 36.U64
    constr_data = 37.U64
    map_data = 38.U64
    list_data = 39.U64
    i_data = 40.U64
    b_data = 41.U64
    un_constr = 42.U64
    un_map = 43.U64
    un_list = 44.U64
    un_i = 45.U64
    un_b = 46.U64
    eq_data = 47.U64
    mk_pair = 48.U64
    mk_nil = 49.U64
    mk_nil_pair = 50.U64
    serialise = 51.U64
    g1_plus = 54.U64
    g1_times = 56.U64
    g1_compress = 58.U64
    g1_uncompress = 59.U64
    blake2b_224 = 72.U64
    int_to_bytes = 73.U64
    bytes_to_int = 74.U64
    drop_list = 88.U64
    insert_coin = 94.U64
    lookup_coin = 95.U64
    union_value = 96.U64
    value_contains = 97.U64
    value_data = 98.U64
    un_value = 99.U64
    scale_value = 100.U64
}

# How a builtin's price grows with the sizes (x, y, z, u) of its arguments.
Growth : [
    Flat(U64),
    X(U64, U64),
    Y(U64, U64),
    Z(U64, U64),
    U(U64, U64),
    Sum(U64, U64),
    Product(U64, U64),
    Min(U64, U64),
    Max(U64, U64),
    Difference(U64, U64, U64),
    Diagonal(U64, U64, U64),
    Contains(U64, U64, U64, U64),
    Division,
    QuadraticX(U64, U64, U64),
    QuadraticY(U64, U64, U64),
    QuadraticZ(U64, U64, U64),
    Interaction(U64, U64, U64, U64),
    SumYZ(U64, U64, U64),
    MaxYZ(U64, U64),
    Width,
    Unpriced,
]

grow : Growth, List(U64) -> Try(U64, [NoPrice])
grow = |growth, sizes| {
    x = sizes.get(0) ?? 0
    y = sizes.get(1) ?? 0
    z = sizes.get(2) ?? 0
    u = sizes.get(3) ?? 0
    match growth {
        Flat(a) => Ok(a)
        X(a, b) => Ok(a + b * x)
        Y(a, b) => Ok(a + b * y)
        Z(a, b) => Ok(a + b * z)
        U(a, b) => Ok(a + b * u)
        Sum(a, b) => Ok(a + b * (x + y))
        Product(a, b) => Ok(a + b * x * y)
        Min(a, b) => Ok(a + b * x.min(y))
        Max(a, b) => Ok(a + b * x.max(y))
        Difference(a, b, least) => Ok(least.max(a + b * (if x > y { x - y } else { 0 })))
        Diagonal(a, b, c) => Ok(if x == y { b + c * x } else { a })
        Contains(a, b, c, d) => Ok(if x < y { a } else { b + c * x + d * y })
        Division => Ok(if x < y { 85848 } else { division(x, y) })
        QuadraticX(a, b, c) => Ok(a + b * x + c * x * x)
        QuadraticY(a, b, c) => Ok(a + b * y + c * y * y)
        QuadraticZ(a, b, c) => Ok(a + b * z + c * z * z)
        Interaction(a, b, c, d) => Ok(a + b * x + c * y + d * x * y)
        SumYZ(a, b, c) => Ok(a + b * y + c * z)
        MaxYZ(a, b) => Ok(a + b * y.max(z))
        Width => Ok(if y == 0 { z } else { (y - 1) // 8 + 1 })
        Unpriced => Err(NoPrice)
    }
}

division : U64, U64 -> U64
division = |a, b| {
    x = a.to_i128()
    y = b.to_i128()
    price = 123203 + 7305 * y - 900 * y * y + 1716 * x + 960 * x * y + 57 * x * x
    price.max(85848).to_u64_wrap()
}

Info : { name : Str, forces : U64, arity : U64, cpu : Growth, mem : Growth }

get : U64 -> Info
get = |f| table.get(f) ?? { name: "unknown", forces: 0, arity: 1, cpu: Unpriced, mem: Unpriced }

# Mainnet prices at protocol version 11.
table : List(Info)
table = [
    { name: "addInteger", forces: 0, arity: 2, cpu: Max(100788, 420), mem: Max(1, 1) },
    { name: "subtractInteger", forces: 0, arity: 2, cpu: Max(100788, 420), mem: Max(1, 1) },
    { name: "multiplyInteger", forces: 0, arity: 2, cpu: Product(90434, 519), mem: Sum(0, 1) },
    { name: "divideInteger", forces: 0, arity: 2, cpu: Division, mem: Difference(0, 1, 1) },
    { name: "quotientInteger", forces: 0, arity: 2, cpu: Division, mem: Difference(0, 1, 1) },
    { name: "remainderInteger", forces: 0, arity: 2, cpu: Division, mem: Y(0, 1) },
    { name: "modInteger", forces: 0, arity: 2, cpu: Division, mem: Y(0, 1) },
    { name: "equalsInteger", forces: 0, arity: 2, cpu: Min(51775, 558), mem: Flat(1) },
    { name: "lessThanInteger", forces: 0, arity: 2, cpu: Min(44749, 541), mem: Flat(1) },
    { name: "lessThanEqualsInteger", forces: 0, arity: 2, cpu: Min(43285, 552), mem: Flat(1) },
    { name: "appendByteString", forces: 0, arity: 2, cpu: Sum(1000, 173), mem: Sum(0, 1) },
    { name: "consByteString", forces: 0, arity: 2, cpu: Y(72010, 178), mem: Sum(0, 1) },
    { name: "sliceByteString", forces: 0, arity: 3, cpu: Z(20467, 1), mem: Z(4, 0) },
    { name: "lengthOfByteString", forces: 0, arity: 1, cpu: Flat(22100), mem: Flat(10) },
    { name: "indexByteString", forces: 0, arity: 2, cpu: Flat(13169), mem: Flat(4) },
    { name: "equalsByteString", forces: 0, arity: 2, cpu: Diagonal(30623, 28755, 75), mem: Flat(1) },
    { name: "lessThanByteString", forces: 0, arity: 2, cpu: Min(28999, 74), mem: Flat(1) },
    { name: "lessThanEqualsByteString", forces: 0, arity: 2, cpu: Min(28999, 74), mem: Flat(1) },
    { name: "sha2_256", forces: 0, arity: 1, cpu: X(270652, 22588), mem: Flat(4) },
    { name: "sha3_256", forces: 0, arity: 1, cpu: X(1457325, 64566), mem: Flat(4) },
    { name: "blake2b_256", forces: 0, arity: 1, cpu: X(201305, 8356), mem: Flat(4) },
    { name: "verifyEd25519Signature", forces: 0, arity: 3, cpu: Y(53384111, 14333), mem: Flat(10) },
    { name: "appendString", forces: 0, arity: 2, cpu: Sum(1000, 59957), mem: Sum(4, 1) },
    { name: "equalsString", forces: 0, arity: 2, cpu: Diagonal(39184, 1000, 60594), mem: Flat(1) },
    { name: "encodeUtf8", forces: 0, arity: 1, cpu: X(1000, 42921), mem: X(4, 2) },
    { name: "decodeUtf8", forces: 0, arity: 1, cpu: X(91189, 769), mem: X(4, 2) },
    { name: "ifThenElse", forces: 1, arity: 3, cpu: Flat(76049), mem: Flat(1) },
    { name: "chooseUnit", forces: 1, arity: 2, cpu: Flat(61462), mem: Flat(4) },
    { name: "trace", forces: 1, arity: 2, cpu: Flat(59498), mem: Flat(32) },
    { name: "fstPair", forces: 2, arity: 1, cpu: Flat(141895), mem: Flat(32) },
    { name: "sndPair", forces: 2, arity: 1, cpu: Flat(141992), mem: Flat(32) },
    { name: "chooseList", forces: 2, arity: 3, cpu: Flat(132994), mem: Flat(32) },
    { name: "mkCons", forces: 1, arity: 2, cpu: Flat(72362), mem: Flat(32) },
    { name: "headList", forces: 1, arity: 1, cpu: Flat(83150), mem: Flat(32) },
    { name: "tailList", forces: 1, arity: 1, cpu: Flat(81663), mem: Flat(32) },
    { name: "nullList", forces: 1, arity: 1, cpu: Flat(74433), mem: Flat(32) },
    { name: "chooseData", forces: 1, arity: 6, cpu: Flat(94375), mem: Flat(32) },
    { name: "constrData", forces: 0, arity: 2, cpu: Flat(22151), mem: Flat(32) },
    { name: "mapData", forces: 0, arity: 1, cpu: Flat(68246), mem: Flat(32) },
    { name: "listData", forces: 0, arity: 1, cpu: Flat(33852), mem: Flat(32) },
    { name: "iData", forces: 0, arity: 1, cpu: Flat(15299), mem: Flat(32) },
    { name: "bData", forces: 0, arity: 1, cpu: Flat(11183), mem: Flat(32) },
    { name: "unConstrData", forces: 0, arity: 1, cpu: Flat(24588), mem: Flat(32) },
    { name: "unMapData", forces: 0, arity: 1, cpu: Flat(24623), mem: Flat(32) },
    { name: "unListData", forces: 0, arity: 1, cpu: Flat(25933), mem: Flat(32) },
    { name: "unIData", forces: 0, arity: 1, cpu: Flat(20744), mem: Flat(32) },
    { name: "unBData", forces: 0, arity: 1, cpu: Flat(20142), mem: Flat(32) },
    { name: "equalsData", forces: 0, arity: 2, cpu: Min(898148, 27279), mem: Flat(1) },
    { name: "mkPairData", forces: 0, arity: 2, cpu: Flat(11546), mem: Flat(32) },
    { name: "mkNilData", forces: 0, arity: 1, cpu: Flat(7243), mem: Flat(32) },
    { name: "mkNilPairData", forces: 0, arity: 1, cpu: Flat(7391), mem: Flat(32) },
    { name: "serialiseData", forces: 0, arity: 1, cpu: X(955506, 213312), mem: X(0, 2) },
    { name: "verifyEcdsaSecp256k1Signature", forces: 0, arity: 3, cpu: Flat(43053543), mem: Flat(10) },
    { name: "verifySchnorrSecp256k1Signature", forces: 0, arity: 3, cpu: Y(43574283, 26308), mem: Flat(10) },
    { name: "bls12_381_G1_add", forces: 0, arity: 2, cpu: Flat(962335), mem: Flat(18) },
    { name: "bls12_381_G1_neg", forces: 0, arity: 1, cpu: Flat(267929), mem: Flat(18) },
    { name: "bls12_381_G1_scalarMul", forces: 0, arity: 2, cpu: X(76433006, 8868), mem: Flat(18) },
    { name: "bls12_381_G1_equal", forces: 0, arity: 2, cpu: Flat(442008), mem: Flat(1) },
    { name: "bls12_381_G1_compress", forces: 0, arity: 1, cpu: Flat(2780678), mem: Flat(6) },
    { name: "bls12_381_G1_uncompress", forces: 0, arity: 1, cpu: Flat(52948122), mem: Flat(18) },
    { name: "bls12_381_G1_hashToGroup", forces: 0, arity: 2, cpu: X(52538055, 3756), mem: Flat(18) },
    { name: "bls12_381_G2_add", forces: 0, arity: 2, cpu: Flat(1995836), mem: Flat(36) },
    { name: "bls12_381_G2_neg", forces: 0, arity: 1, cpu: Flat(284546), mem: Flat(36) },
    { name: "bls12_381_G2_scalarMul", forces: 0, arity: 2, cpu: X(158221314, 26549), mem: Flat(36) },
    { name: "bls12_381_G2_equal", forces: 0, arity: 2, cpu: Flat(901022), mem: Flat(1) },
    { name: "bls12_381_G2_compress", forces: 0, arity: 1, cpu: Flat(3227919), mem: Flat(12) },
    { name: "bls12_381_G2_uncompress", forces: 0, arity: 1, cpu: Flat(74698472), mem: Flat(36) },
    { name: "bls12_381_G2_hashToGroup", forces: 0, arity: 2, cpu: X(166917843, 4307), mem: Flat(36) },
    { name: "bls12_381_millerLoop", forces: 0, arity: 2, cpu: Flat(254006273), mem: Flat(72) },
    { name: "bls12_381_mulMlResult", forces: 0, arity: 2, cpu: Flat(2174038), mem: Flat(72) },
    { name: "bls12_381_finalVerify", forces: 0, arity: 2, cpu: Flat(333849714), mem: Flat(1) },
    { name: "keccak_256", forces: 0, arity: 1, cpu: X(2261318, 64571), mem: Flat(4) },
    { name: "blake2b_224", forces: 0, arity: 1, cpu: X(207616, 8310), mem: Flat(4) },
    { name: "integerToByteString", forces: 0, arity: 3, cpu: QuadraticZ(1293828, 28716, 63), mem: Width },
    { name: "byteStringToInteger", forces: 0, arity: 2, cpu: QuadraticY(1006041, 43623, 251), mem: Y(0, 1) },
    { name: "andByteString", forces: 0, arity: 3, cpu: SumYZ(100181, 726, 719), mem: MaxYZ(0, 1) },
    { name: "orByteString", forces: 0, arity: 3, cpu: SumYZ(100181, 726, 719), mem: MaxYZ(0, 1) },
    { name: "xorByteString", forces: 0, arity: 3, cpu: SumYZ(100181, 726, 719), mem: MaxYZ(0, 1) },
    { name: "complementByteString", forces: 0, arity: 1, cpu: X(107878, 680), mem: X(0, 1) },
    { name: "readBit", forces: 0, arity: 2, cpu: Flat(95336), mem: Flat(1) },
    { name: "writeBits", forces: 0, arity: 3, cpu: Y(281145, 18848), mem: X(0, 1) },
    { name: "replicateByte", forces: 0, arity: 2, cpu: X(180194, 159), mem: X(1, 1) },
    { name: "shiftByteString", forces: 0, arity: 2, cpu: X(158519, 8942), mem: X(0, 1) },
    { name: "rotateByteString", forces: 0, arity: 2, cpu: X(159378, 8813), mem: X(0, 1) },
    { name: "countSetBits", forces: 0, arity: 1, cpu: X(107490, 3298), mem: Flat(1) },
    { name: "findFirstSetBit", forces: 0, arity: 1, cpu: X(106057, 655), mem: Flat(1) },
    { name: "ripemd_160", forces: 0, arity: 1, cpu: X(1964219, 24520), mem: Flat(3) },
    { name: "expModInteger", forces: 0, arity: 3, cpu: Unpriced, mem: Z(0, 1) },
    { name: "dropList", forces: 1, arity: 2, cpu: X(116711, 1957), mem: Flat(4) },
    { name: "lengthOfArray", forces: 1, arity: 1, cpu: Flat(231883), mem: Flat(10) },
    { name: "listToArray", forces: 1, arity: 1, cpu: X(1000, 24838), mem: X(7, 1) },
    { name: "indexArray", forces: 1, arity: 2, cpu: Flat(232010), mem: Flat(32) },
    { name: "bls12_381_G1_multiScalarMul", forces: 0, arity: 2, cpu: X(321837444, 25087669), mem: Flat(18) },
    { name: "bls12_381_G2_multiScalarMul", forces: 0, arity: 2, cpu: X(617887431, 67302824), mem: Flat(36) },
    { name: "insertCoin", forces: 0, arity: 4, cpu: U(356924, 18413), mem: U(45, 21) },
    { name: "lookupCoin", forces: 0, arity: 3, cpu: Z(219951, 9444), mem: Flat(1) },
    { name: "unionValue", forces: 0, arity: 2, cpu: Interaction(1000, 172116, 183150, 6), mem: Sum(24, 21) },
    { name: "valueContains", forces: 0, arity: 2, cpu: Contains(213283, 618401, 1998, 28258), mem: Flat(1) },
    { name: "valueData", forces: 0, arity: 1, cpu: X(1000, 38159), mem: X(2, 22) },
    { name: "unValueData", forces: 0, arity: 1, cpu: QuadraticX(1000, 95933, 1), mem: X(1, 11) },
    { name: "scaleValue", forces: 0, arity: 2, cpu: Y(1000, 277577), mem: Y(12, 21) },
]
