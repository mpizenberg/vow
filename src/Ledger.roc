# The part of the Conway ledger that contracts meet: transactions, their size, their fee, and
# the script context each script receives.

import Blake2b
import Data
import Int

Ledger :: [].{
    Cred := [Key(List(U8)), Script(List(U8))].{
        is_eq : Ledger.Cred, Ledger.Cred -> Bool
        is_eq = |a, b| match (a, b) {
            (Key(x), Key(y)) => x == y
            (Script(x), Script(y)) => x == y
            _ => Bool.False
        }

        to_data : Ledger.Cred -> Data
        to_data = |c| match c {
            Key(h) => Data.Constr(0, [Data.B(h)])
            Script(h) => Data.Constr(1, [Data.B(h)])
        }

        hash : Ledger.Cred -> List(U8)
        hash = |c| match c {
            Key(h) => h
            Script(h) => h
        }
    }

    Address : { pay : Ledger.Cred, stake : Try(Ledger.Cred, [NoStake]) }

    # Sorted by policy, then by name. ADA has the empty policy and name.
    Value : List((List(U8), List((List(U8), Int))))

    Ref : { id : List(U8), index : U64 }

    Output : { address : Ledger.Address, value : Ledger.Value, datum : Try(Data, [NoDatum]), script : Try(List(U8), [NoScript]) }

    Input : { ref : Ledger.Ref, output : Ledger.Output }

    Purpose := [Spend(Ledger.Ref), Mint(List(U8)), Withdraw(Ledger.Cred)].{
        is_eq : Ledger.Purpose, Ledger.Purpose -> Bool
        is_eq = |a, b| match (a, b) {
            (Spend(x), Spend(y)) => x == y
            (Mint(x), Mint(y)) => x == y
            (Withdraw(x), Withdraw(y)) => x == y
            _ => Bool.False
        }
    }

    Units : { cpu : U64, mem : U64 }

    Tx : {
        inputs : List(Ledger.Input),
        references : List(Ledger.Input),
        outputs : List(Ledger.Output),
        fee : U64,
        mint : Ledger.Value,
        withdrawals : List((Ledger.Cred, U64)),
        from : Try(U64, [Unbounded]),
        until : Try(U64, [Unbounded]),
        signers : List(List(U8)),
        redeemers : List((Ledger.Purpose, Data)),
    }

    empty : Ledger.Tx
    empty = {
        inputs: [],
        references: [],
        outputs: [],
        fee: 0,
        mint: [],
        withdrawals: [],
        from: Err(Unbounded),
        until: Err(Unbounded),
        signers: [],
        redeemers: [],
    }

    ## Puts inputs, tokens and signatures in the order the ledger shows them to scripts.
    sorted : Ledger.Tx -> Ledger.Tx
    sorted = |tx| {
        by_ref = |a, b| ref_order(a.ref, b.ref)
        {
            ..tx,
            inputs: tx.inputs.sort_with(by_ref),
            references: tx.references.sort_with(by_ref),
            signers: tx.signers.sort_with(byte_order),
            withdrawals: tx.withdrawals.sort_with(|(a, _), (b, _)| cred_order(a, b)),
            redeemers: tx.redeemers.sort_with(|(a, _), (b, _)| purpose_order(a, b)),
        }
    }

    # ---- values ----

    ada : I128 -> Ledger.Value
    ada = |n| if n == 0 { [] } else { [([], [([], Int.of(n))])] }

    token : List(U8), List(U8), I128 -> Ledger.Value
    token = |policy, name, n| if n == 0 { [] } else { [(policy, [(name, Int.of(n))])] }

    add : Ledger.Value, Ledger.Value -> Ledger.Value
    add = |a, b| b.fold(a, |sum, (policy, tokens)| tokens.fold(sum, |acc, (name, n)| {
        Ledger.set(acc, policy, name, Int.plus(Ledger.amount(acc, policy, name), n))
    }))

    negate : Ledger.Value -> Ledger.Value
    negate = |v| v.map(|(p, tokens)| (p, tokens.map(|(t, n)| (t, n.negate()))))

    amount : Ledger.Value, List(U8), List(U8) -> Int
    amount = |v, policy, name| {
        tokens = v.find_first(|(p, _)| p == policy).map_ok(|(_, t)| t) ?? []
        tokens.find_first(|(t, _)| t == name).map_ok(|(_, n)| n) ?? Int.zero
    }

    lovelace : Ledger.Value -> Int
    lovelace = |v| Ledger.amount(v, [], [])

    set : Ledger.Value, List(U8), List(U8), Int -> Ledger.Value
    set = |v, policy, name, n| {
        tokens = v.find_first(|(p, _)| p == policy).map_ok(|(_, t)| t) ?? []
        updated = place(tokens, name, tokens_or_nothing(n))
        place(v, policy, if updated.is_empty() { Err(Remove) } else { Ok(updated) })
    }

    value_data : Ledger.Value -> Data
    value_data = |v| Data.Map(v.map(|(p, tokens)| (Data.B(p), Data.Map(tokens.map(|(t, n)| (Data.B(t), Data.I(n)))))))

    # ---- what scripts see ----

    address_data : Ledger.Address -> Data
    address_data = |a| Data.Constr(0, [
        Ledger.Cred.to_data(a.pay),
        Ledger.stake_data(a.stake),
    ])

    stake_data : Try(Ledger.Cred, [NoStake]) -> Data
    stake_data = |stake| match stake {
        Ok(c) => Data.Constr(0, [Data.Constr(0, [Ledger.Cred.to_data(c)])])
        Err(_) => nothing
    }

    ref_data : Ledger.Ref -> Data
    ref_data = |r| Data.Constr(0, [Data.B(r.id), Data.I(Int.of_u64(r.index))])

    output_data : Ledger.Output -> Data
    output_data = |o| Data.Constr(0, [
        Ledger.address_data(o.address),
        Ledger.value_data(o.value),
        match o.datum {
            Ok(d) => Data.Constr(2, [d])
            Err(_) => Data.Constr(0, [])
        },
        match o.script {
            Ok(s) => Data.Constr(0, [Data.B(Blake2b.hash224([3].concat(s)))])
            Err(_) => nothing
        },
    ])

    context : Ledger.Tx, Ledger.Purpose -> Data
    context = |tx, purpose| {
        input = |i| Data.Constr(0, [Ledger.ref_data(i.ref), Ledger.output_data(i.output)])
        lovelace_data = |n| Data.I(Int.of_u64(n))
        lower = match tx.from {
            Ok(t) => Data.Constr(1, [lovelace_data(t)])
            Err(_) => Data.Constr(0, [])
        }
        upper = match tx.until {
            Ok(t) => Data.Constr(1, [lovelace_data(t)])
            Err(_) => Data.Constr(2, [])
        }
        # The ledger includes the lower bound and excludes a finite upper bound.
        upper_closed = if tx.until.is_ok() { no } else { yes }
        info = Data.Constr(0, [
            Data.Array(tx.inputs.map(input)),
            Data.Array(tx.references.map(input)),
            Data.Array(tx.outputs.map(Ledger.output_data)),
            lovelace_data(tx.fee),
            Ledger.value_data(tx.mint),
            Data.Array([]),
            Data.Map(tx.withdrawals.map(|(c, n)| (Ledger.Cred.to_data(c), lovelace_data(n)))),
            Data.Constr(0, [Data.Constr(0, [lower, yes]), Data.Constr(0, [upper, upper_closed])]),
            Data.Array(tx.signers.map(|k| Data.B(k))),
            Data.Map(tx.redeemers.map(|(p, r)| (purpose_data(p), r))),
            Data.Map([]),
            Data.B(Ledger.id(tx)),
            Data.Map([]),
            Data.Array([]),
            nothing,
            nothing,
        ])
        redeemer = tx.redeemers.find_first(|(p, _)| p == purpose).map_ok(|(_, r)| r) ?? Data.B([])
        script_info = match purpose {
            Spend(ref) => {
                datum = tx.inputs.find_first(|i| i.ref == ref).map_ok(|i| i.output.datum)
                Data.Constr(1, [
                    Ledger.ref_data(ref),
                    match datum {
                        Ok(Ok(d)) => Data.Constr(0, [d])
                        _ => nothing
                    },
                ])
            }
            Mint(policy) => Data.Constr(0, [Data.B(policy)])
            Withdraw(cred) => Data.Constr(2, [Ledger.Cred.to_data(cred)])
        }
        Data.Constr(0, [info, redeemer, script_info])
    }

    # ---- size and fee ----

    id : Ledger.Tx -> List(U8)
    id = |tx| Blake2b.hash256(body(tx))

    ## Bytes of the complete signed transaction.
    size : Ledger.Tx, List(Ledger.Units) -> U64
    size = |tx, units| {
        # A signature is a 32-byte key and a 64-byte signature with CBOR headers.
        signatures = Ledger.witnesses(tx).len().max(1) * 101 + 5
        redeemers = tx.redeemers.map_with_index(|(p, d), i| {
            spent = units.get(i) ?? { cpu: 0, mem: 0 }
            nat(nat([].concat([0x82, 0, 0, 0x82]), spent.mem), spent.cpu).len() + d.to_cbor().len() + (if purpose_index(tx, p) > 23 { 1 } else { 0 })
        }).sum()
        body(tx).len() + signatures + redeemers + (if tx.redeemers.is_empty() { 0 } else { 2 }) + 4
    }

    ## Keys that must sign: those that own inputs and those that scripts ask for.
    witnesses : Ledger.Tx -> List(List(U8))
    witnesses = |tx| tx.inputs.fold(tx.signers, |keys, i| match i.output.address.pay {
        Key(k) if !keys.contains(k) => keys.append(k)
        _ => keys
    })

    ## Lovelace the ledger charges, with the scripts carried by inputs and reference inputs.
    min_fee : Ledger.Tx, List(Ledger.Units) -> U64
    min_fee = |tx, units| {
        cpu = units.fold(0, |n, u| n + u.cpu)
        mem = units.fold(0, |n, u| n + u.mem)
        scripts = tx.inputs.concat(tx.references).fold(0, |n, i| n + (i.output.script.map_ok(List.len) ?? 0))
        155381 + 44 * Ledger.size(tx, units) + Ledger.units_fee({ cpu, mem }) + 15 * scripts
    }

    units_fee : Ledger.Units -> U64
    units_fee = |u| (577000 * u.mem + 721 * u.cpu + 9999999) // 10000000

    ## Smallest amount of lovelace an output must hold.
    min_lovelace : Ledger.Output -> U64
    min_lovelace = |o| 4310 * (160 + output_bytes([], o).len())

    ## Whether an output has no amount below zero, and enough lovelace for its size.
    is_allowed : Ledger.Output -> Bool
    is_allowed = |o| !o.value.any(|(_, tokens)| tokens.any(|(_, n)| n.is_negative())) and !Int.is_lt(Ledger.lovelace(o.value), Int.of_u64(Ledger.min_lovelace(o)))

    byte_order : List(U8), List(U8) -> [Before, Same, After]
    byte_order = |a, b| {
        pairs = List.map2(a, b, |x, y| (x, y))
        match pairs.find_first(|(x, y)| x != y) {
            Ok((x, y)) => if x < y { Before } else { After }
            Err(_) => if a.len() < b.len() { Before } else if a.len() == b.len() { Same } else { After }
        }
    }
}

nothing : Data
nothing = Data.Constr(1, [])

no : Data
no = Data.Constr(0, [])

yes : Data
yes = Data.Constr(1, [])

tokens_or_nothing : Int -> Try(Int, [Remove])
tokens_or_nothing = |n| if n.is_zero() { Err(Remove) } else { Ok(n) }

place : List((List(U8), a)), List(U8), Try(a, [Remove]) -> List((List(U8), a))
place = |entries, key, new| {
    below = entries.keep_if(|(k, _)| Ledger.byte_order(k, key) == Before)
    above = entries.keep_if(|(k, _)| Ledger.byte_order(k, key) == After)
    here = match new {
        Ok(v) => [(key, v)]
        Err(_) => []
    }
    below.concat(here).concat(above)
}

ref_order : Ledger.Ref, Ledger.Ref -> [Before, Same, After]
ref_order = |a, b| match Ledger.byte_order(a.id, b.id) {
    Same => if a.index < b.index { Before } else if a.index == b.index { Same } else { After }
    other => other
}

# Scripts sort before keys.
cred_order : Ledger.Cred, Ledger.Cred -> [Before, Same, After]
cred_order = |a, b| match (a, b) {
    (Script(_), Key(_)) => Before
    (Key(_), Script(_)) => After
    _ => Ledger.byte_order(Ledger.Cred.hash(a), Ledger.Cred.hash(b))
}

purpose_order : Ledger.Purpose, Ledger.Purpose -> [Before, Same, After]
purpose_order = |a, b| {
    rank = |p| match p {
        Spend(_) => 0
        Mint(_) => 1
        Withdraw(_) => 2
    }
    match (a, b) {
        (Spend(x), Spend(y)) => ref_order(x, y)
        (Mint(x), Mint(y)) => Ledger.byte_order(x, y)
        (Withdraw(x), Withdraw(y)) => cred_order(x, y)
        _ => if rank(a) < rank(b) { Before } else { After }
    }
}

purpose_data : Ledger.Purpose -> Data
purpose_data = |p| match p {
    Mint(policy) => Data.Constr(0, [Data.B(policy)])
    Spend(ref) => Data.Constr(1, [Ledger.ref_data(ref)])
    Withdraw(cred) => Data.Constr(2, [Ledger.Cred.to_data(cred)])
}

purpose_index : Ledger.Tx, Ledger.Purpose -> U64
purpose_index = |tx, p| match p {
    Spend(ref) => tx.inputs.find_first_index(|i| i.ref == ref) ?? 0
    Mint(policy) => tx.mint.find_first_index(|(q, _)| q == policy) ?? 0
    Withdraw(cred) => tx.withdrawals.find_first_index(|(c, _)| c == cred) ?? 0
}

# ---- transaction CBOR ----

nat : List(U8), U64 -> List(U8)
nat = |out, n| Data.cbor_head(out, 0, n)

blob : List(U8), List(U8) -> List(U8)
blob = |out, b| Data.cbor_head(out, 2, b.len()).concat(b)

address_bytes : Ledger.Address -> List(U8)
address_bytes = |a| {
    pay_bit = match a.pay {
        Key(_) => 0
        Script(_) => 0x10
    }
    match a.stake {
        Err(_) => [0x61 + pay_bit].concat(Ledger.Cred.hash(a.pay))
        Ok(stake) => {
            stake_bit = match stake {
                Key(_) => 0
                Script(_) => 0x20
            }
            [0x01 + pay_bit + stake_bit].concat(Ledger.Cred.hash(a.pay)).concat(Ledger.Cred.hash(stake))
        }
    }
}

tokens_bytes : List(U8), Ledger.Value -> List(U8)
tokens_bytes = |out, v| {
    var $out = Data.cbor_head(out, 5, v.len())
    for (policy, tokens) in v {
        $out = Data.cbor_head(blob($out, policy), 5, tokens.len())
        for (name, n) in tokens {
            $out = Data.cbor_int(blob($out, name), n)
        }
    }
    $out
}

value_bytes : List(U8), Ledger.Value -> List(U8)
value_bytes = |out, v| {
    tokens = v.keep_if(|(p, _)| !p.is_empty())
    coin = Ledger.lovelace(v)
    if tokens.is_empty() {
        Data.cbor_int(out, coin)
    } else {
        tokens_bytes(Data.cbor_int(Data.cbor_head(out, 4, 2), coin), tokens)
    }
}

output_bytes : List(U8), Ledger.Output -> List(U8)
output_bytes = |out, o| {
    count = 2 + (if o.datum.is_ok() { 1 } else { 0 }) + (if o.script.is_ok() { 1 } else { 0 })
    basic = value_bytes(blob(Data.cbor_head(out, 5, count).append(0), address_bytes(o.address)).append(1), o.value)
    with_datum = match o.datum {
        Ok(d) => blob(basic.concat([2, 0x82, 1, 0xd8, 24]), d.to_cbor())
        Err(_) => basic
    }
    match o.script {
        Ok(s) => blob(with_datum.concat([3, 0xd8, 24]), Data.cbor_head([0x82, 3], 2, s.len()).concat(s))
        Err(_) => with_datum
    }
}

refs_bytes : List(U8), List(Ledger.Ref) -> List(U8)
refs_bytes = |out, refs| {
    var $out = Data.cbor_head(out.concat([0xd9, 0x01, 0x02]), 4, refs.len())
    for r in refs {
        $out = nat(blob($out.append(0x82), r.id), r.index)
    }
    $out
}

# Script transactions name collateral, its change and the hash of their script data.
body : Ledger.Tx -> List(U8)
body = |tx| {
    entry = |fields, key, bytes| fields.append([key].concat(bytes))
    var $fields = entry([], 0, refs_bytes([], tx.inputs.map(|i| i.ref)))
    $fields = entry($fields, 1, tx.outputs.fold(Data.cbor_head([], 4, tx.outputs.len()), output_bytes))
    $fields = entry($fields, 2, nat([], tx.fee.max(65536)))
    if tx.until.is_ok() {
        $fields = entry($fields, 3, nat([], 200000000))
    }
    if !tx.withdrawals.is_empty() {
        $fields = entry($fields, 5, tx.withdrawals.fold(Data.cbor_head([], 5, tx.withdrawals.len()), |out, (c, n)| {
            header = match c {
                Key(_) => 0xe1
                Script(_) => 0xf1
            }
            nat(blob(out, [header].concat(Ledger.Cred.hash(c))), n)
        }))
    }
    if tx.from.is_ok() {
        $fields = entry($fields, 8, nat([], 200000000))
    }
    if !tx.mint.is_empty() {
        $fields = entry($fields, 9, tokens_bytes([], tx.mint))
    }
    if !tx.redeemers.is_empty() {
        wallet = { pay: Ledger.Cred.Key(List.repeat(0, 28)), stake: Ok(Ledger.Cred.Key(List.repeat(0, 28))) }
        change = { address: wallet, value: Ledger.ada(4000000), datum: Err(NoDatum), script: Err(NoScript) }
        $fields = entry($fields, 11, blob([], List.repeat(0, 32)))
        $fields = entry($fields, 13, refs_bytes([], [{ id: List.repeat(0, 32), index: 0 }]))
        $fields = entry($fields, 16, output_bytes([], change))
        $fields = entry($fields, 17, nat([], 300000))
    }
    if !tx.signers.is_empty() {
        start = Data.cbor_head([0xd9, 0x01, 0x02], 4, tx.signers.len())
        $fields = entry($fields, 14, tx.signers.fold(start, blob))
    }
    if !tx.references.is_empty() {
        $fields = entry($fields, 18, refs_bytes([], tx.references.map(|i| i.ref)))
    }
    Data.cbor_head([], 5, $fields.len()).concat($fields.join())
}

# A transaction from mainnet has this fee structure: 155381 + 44 per byte + execution units.
expect Ledger.units_fee({ cpu: 100000000, mem: 1000000 }) == 64910
expect {
    out = {
        address: { pay: Ledger.Cred.Key(List.repeat(1, 28)), stake: Ok(Ledger.Cred.Key(List.repeat(2, 28))) },
        value: Ledger.ada(1000000),
        datum: Err(NoDatum),
        script: Err(NoScript),
    }
    # The well-known minimum for a plain payment to a staked address.
    Ledger.min_lovelace(out) == 978370
}
expect Ledger.add(Ledger.token([2], [1], 5), Ledger.add(Ledger.ada(3), Ledger.token([2], [1], -5))) == Ledger.ada(3)
