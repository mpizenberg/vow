# Alters valid transactions in the ways an attacker would, one or two changes at a time.

import Data
import Int
import Ledger
import Model
import Play
import Unique

Attack :: [].{
    ## Every transaction that differs from this one by a single change, with its description.
    variants : Ledger.Tx -> List({ what : Str, tx : Ledger.Tx })
    variants = |tx| {
        outputs = tx.outputs.map_with_index(|o, i| {
            here = "output ${i.to_str()}"
            put = |new| { ..tx, outputs: tx.outputs.update(i, |_| new) ?? [] }
            values = amounts(o.value).map(|x| { what: "${here} ${x.what}", tx: put({ ..o, value: x.value }) })
            datums = match o.datum {
                Ok(d) => datum_variants(d).map(|x| { what: "${here} datum ${x.what}", tx: put({ ..o, datum: Ok(x.data) }) })
                Err(_) => []
            }
            values.concat(datums).concat([
                { what: "${here} to a thief", tx: put({ ..o, address: thief }) },
                { what: "${here} without its staking part", tx: put({ ..o, address: { ..o.address, stake: Err(NoStake) } }) },
                { what: "${here} staked by a thief", tx: put({ ..o, address: { ..o.address, stake: Ok(thief.pay) } }) },
                { what: "${here} without datum", tx: put({ ..o, datum: Err(NoDatum) }) },
                { what: "${here} with a script", tx: put({ ..o, script: Ok([1, 2, 3]) }) },
                { what: "without ${here}", tx: { ..tx, outputs: tx.outputs.drop_at(i) } },
            ])
        }).join()
        mints = tx.mint.join_map(|(policy, tokens)| tokens.join_map(|(name, n)| {
            put = |k| { ..tx, mint: Ledger.set(tx.mint, policy, name, k) }
            [
                { what: "mint one more", tx: put(Int.plus(n, Int.one)) },
                { what: "mint one less", tx: put(Int.minus(n, Int.one)) },
                { what: "mint the opposite", tx: put(n.negate()) },
                { what: "mint another token too", tx: { ..tx, mint: Ledger.set(tx.mint, policy, [1], Int.of(5)) } },
            ]
        }))
        signers = tx.signers.map_with_index(|_, i| { what: "without signature ${i.to_str()}", tx: { ..tx, signers: tx.signers.drop_at(i) } })
        redeemers = tx.redeemers.map_with_index(|(p, r), i| datum_variants(r).map(|x| {
            { what: "redeemer ${i.to_str()} ${x.what}", tx: { ..tx, redeemers: tx.redeemers.update(i, |_| (p, x.data)) ?? [] } }
        })).join()
        times = [
            { what: "never expires", tx: { ..tx, until: Err(Unbounded) } },
            { what: "expires far later", tx: { ..tx, until: tx.until.map_ok(|t| t + 100000000) } },
            { what: "starts at any time", tx: { ..tx, from: Err(Unbounded) } },
            { what: "starts at zero", tx: { ..tx, from: tx.from.map_ok(|_| 0) } },
        ]
        inputs = tx.inputs.map_with_index(|input, i| amounts(input.output.value).map(|x| {
            { what: "input ${i.to_str()} ${x.what}", tx: { ..tx, inputs: tx.inputs.update(i, |_| { ..input, output: { ..input.output, value: x.value } }) ?? [] } }
        })).join()
        # Two scripts that count the same outputs.
        shared = tx.redeemers.map_with_index(|(p, r), i| tx.redeemers.map_with_index(|(_, other), j| (j, other)).drop_if(|(_, other)| other == r).map(|(j, other)| {
            { what: "redeemer ${i.to_str()} copied from ${j.to_str()}", tx: { ..tx, redeemers: tx.redeemers.update(i, |_| (p, other)) ?? [] } }
        })).join()
        outputs.concat(mints).concat(signers).concat(redeemers).concat(shared).concat(times).concat(inputs).concat(Attack.forgeries(tx)).concat(nobodies(tx))
    }

    ## What no script may accept: tokens for a state that this transaction doesn't create, or a new state
    ## that is missing. Each token comes with all that its name ends with, in case one vouches for another.
    forgeries : Ledger.Tx -> List({ what : Str, tx : Ledger.Tx })
    forgeries = |tx| posing(tx).concat(tx.redeemers.map_with_index(|(purpose, redeemer), i| match (purpose, redeemer) {
        (Mint(policy), Array([position, .. as plans])) => {
            identity = List.repeat(3, 28)
            Unique.of(plans).join_map(|plan| [("claims", identity), ("seals", [0].concat(identity))].map(|(what, name)| {
                names = List.repeat({}, name.len() + 1).map_with_index(|_, k| name.drop_first(k))
                cleared = { ..tx, mint: tx.mint.drop_if(|(p, _)| p == policy) }
                {
                    what: "forged ${what}, with plan ${Str.inspect(plan)}",
                    tx: {
                        ..cleared,
                        mint: names.fold(cleared.mint, |v, n| Ledger.set(v, policy, n, Int.of(Model.whole_supply))),
                        redeemers: tx.redeemers.update(i, |_| (purpose, Data.Array([position].concat(names.map(|_| plan))))) ?? [],
                    },
                }
            }))
        }
        _ => []
    }).join())

    ## The same transaction, in which another contract takes part too. This must not change a verdict.
    ## Whatever is foreign comes last, because redeemers hold positions. New states come after as many
    ## outputs as there are inputs, so beside one the other contract doesn't spend anything.
    in_company : Ledger.Tx -> Ledger.Tx
    in_company = |tx| {
        last = List.repeat(255, 28)
        stranger = { pay: Ledger.Cred.Script(last), stake: Err(NoStake) }
        output = { address: stranger, value: Ledger.set(Ledger.ada(3_000_000), last, [1], Int.one), datum: Ok(Data.Constr(2, [Data.I(Int.one)])), script: Err(NoScript) }
        input = { ref: { id: List.repeat(255, 32), index: 0 }, output }
        beside_new = tx.outputs.drop_first(tx.inputs.len()).any(|o| match o.address.pay {
            Script(_) => Bool.True
            Key(_) => Bool.False
        })
        (spent, spends) = if beside_new { ([], []) } else { ([input], [Ledger.Purpose.Spend(input.ref)]) }
        purposes = spends.append(Ledger.Purpose.Mint(last))
        {
            ..tx,
            inputs: tx.inputs.concat(spent),
            references: tx.references.append({ ..input, ref: { ..input.ref, index: 1 } }),
            outputs: tx.outputs.append(output),
            mint: Ledger.set(tx.mint, last, [1], Int.of(-1)),
            signers: tx.signers.append(last),
            redeemers: tx.redeemers.concat(purposes.map(|p| (p, Data.I(Int.zero)))),
        }
    }

    ## The output of a state with someone who can't be paid or approve, or with less than nothing.
    impostors : Data -> List({ what : Str, data : Data })
    impostors = |output| match output {
        Constr(tag, [address, value, datum, script]) => {
            altered = people(datum).join_map(|person| broken(person).map(|nobody| { what: "someone who is ${nobody.what}", data: replaced(datum, person, nobody.data) }))
                .concat(numbers(datum).drop_if(|n| n.is_negative()).map(|n| { what: "${n.to_str()} below zero", data: replaced(datum, Data.I(n), Data.I(Int.minus(Int.of(-1), n))) }))
            altered.map(|x| { ..x, data: Data.Constr(tag, [address, value, x.data, script]) })
        }
        _ => []
    }

    ## Attacks on which two versions of the scripts disagree.
    disagreements : Play.Played, (Str, List(U8) -> List(U8)) -> { tried : U64, accepted : List(Str), different : List(Str) }
    disagreements = |p, other| {
        ok = |runs| runs.all(|r| r.outcome.result.is_ok())
        results = Attack.variants(p.tx).map(|v| {
            { what: v.what, ours: ok(Play.judge(p, v.tx, |_, code| code)), theirs: ok(Play.judge(p, v.tx, other)) }
        })
        {
            tried: results.len(),
            accepted: results.keep_if(|r| r.ours).map(|r| r.what),
            different: results.keep_if(|r| r.ours != r.theirs).map(|r| "${r.what}: vow ${verdict(r.ours)}, other ${verdict(r.theirs)}"),
        }
    }
}

thief : Ledger.Address
thief = { pay: Ledger.Cred.Key(List.repeat(7, 28)), stake: Err(NoStake) }

# A state that stays looks just like a new one beside it, whose assets go to a thief. Anyone can prepare
# this by hand, because no script runs when a state without claims is created.
posing : Ledger.Tx -> List({ what : Str, tx : Ledger.Tx })
posing = |tx| tx.outputs.map_with_index(|new, p| tx.inputs.map_with_index(|input, i| match tx.outputs.get(i) {
    Ok(next) if i != p and new.datum.is_ok() and next.address == new.address and input.output.address == new.address => {
        disguised = {
            ..tx,
            inputs: tx.inputs.update(i, |_| { ..input, output: { ..input.output, datum: new.datum } }) ?? [],
            outputs: (tx.outputs.update(i, |_| { ..next, datum: new.datum }) ?? []).update(p, |_| { ..new, address: thief, datum: Err(NoDatum) }) ?? [],
        }
        tx.redeemers.map_with_index(|(purpose, redeemer), k| match redeemer {
            Constr(tag, fields) => fields.map_with_index(|f, j| (f, j)).keep_if(|(f, _)| f == Data.I(Int.of_u64(p))).map(|(_, j)| {
                moved = Data.Constr(tag, fields.update(j, |_| Data.I(Int.of_u64(i))) ?? [])
                { what: "input ${i.to_str()} posing as output ${p.to_str()}", tx: { ..disguised, redeemers: tx.redeemers.update(k, |_| (purpose, moved)) ?? [] } }
            })
            _ => []
        }).join()
    }
    _ => []
}).join()).join()

# The same transaction, in which someone that it names in a new state can't be paid or can't approve.
nobodies : Ledger.Tx -> List({ what : Str, tx : Ledger.Tx })
nobodies = |tx| {
    datums = |list| list.join_map(|o| o.datum.map_ok(|d| people(d)) ?? [])
    known = datums(tx.inputs.map(|i| i.output))
    named = Unique.of(datums(tx.outputs)).drop_if(|p| known.contains(p))
    named.join_map(|person| broken(person).map(|nobody| {
        swap = |d| replaced(d, person, nobody.data)
        {
            what: "someone new is ${nobody.what}",
            tx: {
                ..tx,
                outputs: tx.outputs.map(|o| { ..o, datum: o.datum.map_ok(swap) }),
                redeemers: tx.redeemers.map(|(p, r)| (p, swap(r))),
            },
        }
    }))
}

# The addresses, credentials and points in some data.
people : Data -> List(Data)
people = |d| match d {
    Constr(_, [B(hash)]) if hash.len() == 28 => [d]
    Constr(0, [Constr(_, [B(hash)]), Constr(_, _)]) if hash.len() == 28 => [d]
    B(point) if point.len() == 48 => [d]
    Constr(_, items) | Array(items) => items.join_map(people)
    _ => []
}

# The position in a reference to an output, such as the mark of a payment, is not a number of the state.
numbers : Data -> List(Int)
numbers = |d| match d {
    Constr(0, [B(id), I(_)]) if id.len() == 32 => []
    I(n) => [n]
    Constr(_, items) | Array(items) => Unique.of(items.join_map(numbers))
    _ => []
}

# What looks like a person and is not one.
broken : Data -> List({ what : Str, data : Data })
broken = |person| match person {
    Constr(tag, [B(hash)]) => [
        { what: "a number", data: Data.I(Int.zero) },
        { what: "a short hash", data: Data.Constr(tag, [Data.B(hash.drop_last(1))]) },
        { what: "neither key nor script", data: Data.Constr(tag + 2, [Data.B(hash)]) },
        { what: "two hashes", data: Data.Constr(tag, [Data.B(hash), Data.B(hash)]) },
    ]
    Constr(tag, [credential, stake]) => {
        broken(credential).map(|c| { ..c, data: Data.Constr(tag, [c.data, stake]) }).concat([
            { what: "no address", data: Data.Constr(tag + 1, [credential, stake]) },
            { what: "half an address", data: Data.Constr(tag, [credential]) },
            { what: "more than an address", data: Data.Constr(tag, [credential, stake, stake]) },
            { what: "staked by nonsense", data: Data.Constr(tag, [credential, credential]) },
            { what: "staked by nobody and someone", data: Data.Constr(tag, [credential, Data.Constr(1, [credential])]) },
        ])
    }
    B(point) => [
        { what: "no point of the group", data: Data.B(point.drop_last(1).append(250)) },
        { what: "half a point", data: Data.B(point.take_first(24)) },
        { what: "anyone", data: Data.B([0xc0].concat(List.repeat(0, 47))) },
    ]
    _ => []
}

replaced : Data, Data, Data -> Data
replaced = |d, old, new| if d == old { new } else {
    match d {
        Constr(tag, items) => Data.Constr(tag, items.map(|x| replaced(x, old, new)))
        Array(items) => Data.Array(items.map(|x| replaced(x, old, new)))
        Map(entries) => Data.Map(entries.map(|(k, v)| (replaced(k, old, new), replaced(v, old, new))))
        _ => d
    }
}

verdict : Bool -> Str
verdict = |ok| if ok { "accepts" } else { "rejects" }

steps : List({ what : Str, by : Int })
steps = [
    { what: "plus one", by: Int.one },
    { what: "minus one", by: Int.of(-1) },
    { what: "plus a million", by: Int.of(1000000) },
    { what: "minus a million", by: Int.of(-1000000) },
]

amounts : Ledger.Value -> List({ what : Str, value : Ledger.Value })
amounts = |value| {
    changed = value.join_map(|(policy, tokens)| tokens.join_map(|(name, n)| {
        label = if name.is_empty() { "ada" } else if name.len() == 28 { "claims" } else { Str.from_utf8_lossy(name) }
        steps.keep_if(|s| !Int.plus(n, s.by).is_negative()).map(|s| {
            { what: "${label} ${s.what}", value: Ledger.set(value, policy, name, Int.plus(n, s.by)) }
        })
    }))
    changed.append({ what: "with a stray token", value: Ledger.set(value, List.repeat(9, 28), [9], Int.one) })
}

# Changes one number or one piece of bytes anywhere inside.
datum_variants : Data -> List({ what : Str, data : Data })
datum_variants = |d| match d {
    I(n) => steps.map(|s| { what: "${n.to_str()} ${s.what}", data: Data.I(Int.plus(n, s.by)) })
    B(b) => [{ what: "other bytes", data: Data.B(b.drop_last(1).append(250)) }]
    Array(items) => inside(items, |new| Data.Array(new)).concat([
        { what: "with an extra item", data: Data.Array(items.append(Data.I(Int.zero))) },
        { what: "without its last item", data: Data.Array(items.drop_last(1)) },
    ])
    Constr(tag, items) => inside(items, |new| Data.Constr(tag, new)).concat([
        { what: "of case ${(tag + 1).to_str()}", data: Data.Constr(tag + 1, items) },
        { what: "of case 0", data: Data.Constr(0, items) },
    ])
    Map(_) => []
}

inside : List(Data), (List(Data) -> Data) -> List({ what : Str, data : Data })
inside = |items, wrap| items.map_with_index(|x, i| datum_variants(x).map(|v| {
    { what: "${i.to_str()}: ${v.what}", data: wrap(items.update(i, |_| v.data) ?? []) }
})).join()

# A number that is already below zero needs no change to be wrong.
expect {
    altered = |n| Attack.impostors(Data.Constr(0, [Data.I(Int.zero), Data.I(Int.zero), Data.Constr(0, [Data.I(Int.of(n))]), Data.I(Int.zero)])).len()
    altered(-1) == 0 and altered(1) == 1
}
