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

    ## What no script may accept: tokens for a state that this transaction doesn't create. Each token comes
    ## with all that its name ends with, in case one vouches for another.
    forgeries : Ledger.Tx -> List({ what : Str, tx : Ledger.Tx })
    forgeries = |tx| tx.redeemers.map_with_index(|(purpose, redeemer), i| match (purpose, redeemer) {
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
    }).join()

    ## Outputs that a thief can have, because the scripts accept another one in their place: what two
    ## states owe, or what continues them, or a new state.
    thefts : Play.Played -> List(Str)
    thefts = |p| {
        accepts = |tx| Play.accepted({ ..p, tx, runs: Play.judge(p, tx, |_, code| code) })
        p.tx.outputs.map_with_index(|o, i| (o, i)).keep_if(|(o, i)| {
            anywhere = p.tx.outputs.map_with_index(|_, k| Data.I(Int.of_u64(k)))
            o.datum.is_ok() and p.tx.outputs.drop_at(i).any(|x| x.address == o.address) and [p.tx].concat(disguised(p.tx, i)).concat(unclaimed(p.tx)).any(|tx| {
                robbed = { ..tx, outputs: tx.outputs.update(i, |_| { ..o, address: thief, datum: Err(NoDatum) }) ?? [] }
                !accepts(robbed) and robbed.redeemers.map_with_index(|(q, r), k| with_number(r, |_| anywhere).map(|x| {
                    ..robbed,
                    redeemers: robbed.redeemers.update(k, |_| (q, x)) ?? [],
                })).join().any(accepts)
            })
        }).map(|(_, i)| "output ${i.to_str()}")
    }

    ## The same transaction, in which another contract takes part too. This must not change a verdict.
    ## Whatever is foreign comes last, because redeemers hold positions.
    in_company : Ledger.Tx -> Ledger.Tx
    in_company = |tx| {
        last = List.repeat(255, 28)
        stranger = { pay: Ledger.Cred.Script(last), stake: Err(NoStake) }
        output = { address: stranger, value: Ledger.set(Ledger.ada(3_000_000), last, [1], Int.one), datum: Ok(Data.Constr(2, [Data.I(Int.one)])), script: Err(NoScript) }
        input = { ref: { id: List.repeat(255, 32), index: 0 }, output }
        purposes = [Ledger.Purpose.Spend(input.ref), Ledger.Purpose.Mint(last)]
        {
            ..tx,
            inputs: tx.inputs.append(input),
            references: tx.references.append({ ..input, ref: { ..input.ref, index: 1 } }),
            outputs: tx.outputs.append(output),
            mint: Ledger.set(tx.mint, last, [1], Int.of(-1)),
            signers: tx.signers.append(last),
            redeemers: tx.redeemers.concat(purposes.map(|p| (p, Data.I(Int.zero)))),
        }
    }

    ## The output of a state with someone who can't be paid or approve, or with less than nothing.
    ## The first `head` slots of its datum are not its own numbers. Without fields, it is only a reference.
    impostors : Data, U64 -> List({ what : Str, data : Data })
    impostors = |output, head| match output {
        Constr(tag, [address, value, datum, script]) => {
            own_numbers = match datum {
                Constr(_, [Array(slots)]) | Constr(_, [Constr(_, slots)]) if !numbers(datum).is_empty() => Unique.of(slots.drop_first(head).join_map(numbers))
                _ => []
            }
            altered = people(datum).join_map(|person| broken(person).map(|nobody| { what: "someone who is ${nobody.what}", data: replaced(datum, person, nobody.data) }))
                .concat(own_numbers.drop_if(|n| n.is_negative()).map(|n| { what: "${n.to_str()} below zero", data: replaced(datum, Data.I(n), Data.I(Int.minus(Int.of(-1), n))) }))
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

# All that tells a state that stays from a new one beside it is its tag. Anyone can prepare this by hand,
# because no script runs when a state without claims is created. A wallet's own money needs no such care.
disguised : Ledger.Tx, U64 -> List(Ledger.Tx)
disguised = |tx, p| tx.inputs.map_with_index(|input, i| tx.outputs.map_with_index(|next, q| match tx.outputs.get(p) {
    Ok({ address: { pay: Script(_), .. }, .. } as new) if q != p and next.address == new.address and input.output.address == new.address => {
        tag = Data.I(Int.of_u64(i))
        (new.datum.map_ok(|d| with_number(d, |_| [tag])) ?? []).map(|d| {
            ..tx,
            inputs: tx.inputs.update(i, |_| { ..input, output: { ..input.output, datum: Ok(d) } }) ?? [],
            outputs: tx.outputs.update(q, |_| { ..next, datum: Ok(d) }) ?? [],
        })
    }
    _ => []
}).join()).join()

# The same transaction without the claims of one new state.
unclaimed : Ledger.Tx -> List(Ledger.Tx)
unclaimed = |tx| tx.redeemers.map_with_index(|(purpose, redeemer), k| match (purpose, redeemer) {
    (Mint(policy), Array([position, .. as plans])) => {
        tokens = tx.mint.find_first(|(p, _)| p == policy).map_ok(|(_, t)| t) ?? []
        tokens.map_with_index(|(name, _), i| {
            ..tx,
            mint: Ledger.set(tx.mint, policy, name, Int.zero),
            redeemers: tx.redeemers.update(k, |_| (purpose, Data.Array([position].concat(plans.drop_at(i))))) ?? [],
        })
    }
    _ => []
}).join()

# The same data with one of its numbers replaced, by each of those that `f` gives.
with_number : Data, (Int -> List(Data)) -> List(Data)
with_number = |d, f| {
    among = |items, wrap| items.map_with_index(|x, i| with_number(x, f).map(|y| wrap(items.update(i, |_| y) ?? []))).join()
    match d {
        I(n) => f(n)
        Constr(tag, items) => among(items, |all| Data.Constr(tag, all))
        Array(items) => among(items, |all| Data.Array(all))
        _ => []
    }
}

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
    altered = |fields| Attack.impostors(Data.Constr(0, [Data.I(Int.zero), Data.I(Int.zero), Data.Constr(2, [fields]), Data.I(Int.zero)]), 0).len()
    altered(Data.Array([Data.I(Int.of(-1))])) == 0 and altered(Data.Array([Data.I(Int.one)])) == 1
        and altered(Ledger.ref_data({ id: List.repeat(1, 32), index: 1 })) == 0
}
