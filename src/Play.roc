# Plays a journey: builds each transaction from the interface, as a wallet would, runs the scripts, adds up the fees.
# It only knows a protocol through its interface, so that it is easy to follow and to replace. It shares code
# with the compiler: the independent checks are `measure` and the Aiken versions.

import Blake2b
import Cek
import Data
import G1
import Hex
import Int
import Interface
import Layout
import Ledger
import Lower
import Model
import Poly
import Rule
import Syntax
import Tighten
import Unique
import Uplc

Play :: [].{
    # One script execution, with its verdict.
    Run : { kind : Str, purpose : Ledger.Purpose, code : List(U8), context : Data, outcome : Cek.Outcome }

    # Whether a new state that no script vouches for is well-formed, which needs no transaction.
    WellFormed : { kind : Str, code : List(U8), context : Data, outcome : Cek.Outcome }

    Played : { at : Syntax.Pos, rejected : Bool, objections : List(Str), tx : Ledger.Tx, runs : List(Play.Run), well_formed : List(Play.WellFormed), fee : U64, size : U64 }

    # A script with its arguments, which makes it one that the ledger can run.
    Script : { name : Str, code : List(U8), hash : List(U8) }

    ## Gives the scripts of an interface the values in a journey, and plays it.
    play : Str, Syntax.Journey -> Try({ scripts : List(Play.Script), done : List(Play.Played) }, Syntax.Error)
    play = |text, journey| {
        iface = Interface.read(text)?
        given = iface.parameters.map_try(|p| match journey.givens.find_first(|g| g.name == p.name) {
            Ok(g) => slots(iface.types, Syntax.Type.from_str(p.type), g.value, g.at)
            Err(_) => error({ line: 1, col: 1 }, "The journey doesn't give `${p.name}`.")
        })?
        first = start(iface, given.join()) ? |{ says, program }| {
            about = |name| program.arguments.any(|a| match a {
                Ref(path) => path == name or path.starts_with("${name}.")
                _ => Bool.False
            })
            at = journey.givens.find_last(|g| about(g.name)).map_ok(|g| g.at) ?? { line: 1, col: 1 }
            { at, message: "The scripts of `${iface.protocol}` only work if ${says}." }
        }
        journey.events.fold_try((first, []), |(w, done), e| {
            (next, played) = event(w, e)?
            Ok((next, done.append(played)))
        }).map_ok(|(_, done)| { scripts: first.scripts, done })
    }

    ## A transaction that uses a rule, with the numbers that a counterexample gives. The rest is made
    ## up: names of people and assets, and how much ada everyone has. If that doesn't meet what the source
    ## says about parameters or states, there is none. What the scripts accept doesn't depend on what they cost, so
    ## these are the first ones.
    example : Syntax.Protocol, Tighten.Checked, Rule.Rule, List((Str, Int)) -> Try(Play.Played, Syntax.Error)
    example = |source, checked, r, numbers| {
        nowhere = { line: 1, col: 1 }
        value = |name| numbers.find_first(|(n, _)| n == name).map_ok(|(_, n)| n) ?? Int.zero
        iface = Interface.read(Interface.of(source, checked.protocol, Lower.draft(checked)?)?)?
        # Enough for every group of approvers.
        people = iface.actions.join_map(|a| a.by).fold(1, |most, who| match who {
            Among(n, _) => most.max(n)
            _ => most
        })
        made_up = |type, path, chosen| filled(iface.types, type, path, { chosen, people, value })
        w = start(iface, iface.parameters.join_map(|p| made_up(Syntax.Type.from_str(p.type), p.name, "each"))) ? |c| { at: nowhere, message: "The example needs that ${c.says}." }
        actions = w.iface.actions.keep_if(|a| r.actions.contains(a.name))
        choice_name = actions.join_map(|a| a.choose).first().map_ok(|c| c.name) ?? "each"
        fill = |type, path| made_up(type, path, choice_name)
        window = { from: value("now.from").to_u64() ?? 0, until: value("now.until").to_u64() ?? 0 }
        e = { at: nowhere, window: Ok(window), rejected: Bool.False, uses: [] }
        find = |kind| Ok({ kind, input: existing(w, state_of(w, kind) ? |_| { at: nowhere, message: "There is no state called `${kind}`." }, fill, |name| Ok(value(name)), e)? })
        found = find(r.kind)?
        beside = match r.side {
            Ok(member) => Ok(find(member)?)
            Err(_) => Err(Nothing)
        }
        bare = scene_of(w, Ok(found), beside, [])
        typed = actions.join_map(|a| a.asks.drop_if(|x| x.type == "Int").map(|x| argument(w, a.name, x, fill(Syntax.Type.from_str(x.type), "${a.name}.${x.name}"))))
        asked = informed(bare, typed.join_map(|x| x.known))
        (told, published, sources) = actions.join_map(|a| a.given).fold_try((asked, [], []), |(before, inputs, hints), g| {
            input = match state_of(w, g.type) {
                Ok(s) => {
                    read = existing(w, s, |type, path| fill(type, "${g.name}.${path.drop_prefix("${Model.variable(s.name)}.")}"), |_| Err(Untold), e)?
                    (policy, name) = asset_at(before, g.asset)
                    { ref: { ..read.ref, index: 1 }, output: { ..read.output, value: Ledger.set(read.output.value, policy, name, Int.of(Model.whole_supply)) } }
                }
                Err(_) => publish(before, g.name, g.asset, fill(Syntax.Type.from_str(g.type), g.name))
            }
            Ok((informed(before, seen(w, g, input)), inputs.append(input), hints.append((Reference(g.name), Published(input.ref)))))
        })?
        choices = actions.join_map(|a| a.choose).map(|c| choice(told, c, 0))
        scene = informed(told, choices.join_map(|c| c.known))
        draft = by_rule(scene, checked.protocol, found.input, r, published, typed.concat(choices).join_map(|x| x.hints).concat(sources), value, e)?
        live = [{ label: "state", kind: found.kind, input: found.input }].concat(match beside {
            Ok(b) => [{ label: "other", kind: b.kind, input: b.input }]
            Err(_) => []
        })
        (tx, _) = assemble({ ..w, live }, draft, e)?
        Ok(run({ ..w, live }, draft, tx, e))
    }

    ## The same transaction judged again by all its scripts, whose code may be replaced.
    judge : Play.Played, Ledger.Tx, (Str, List(U8) -> List(U8)) -> List(Play.Run)
    judge = |p, tx, code_of| p.runs.keep_if(|r| tx.redeemers.any(|(q, _)| q == r.purpose)).map(|r| {
        code = code_of(r.kind, r.code)
        context = Ledger.context(tx, r.purpose)
        { ..r, code, context, outcome: Cek.run_script(Uplc.from_script(code) ?? Uplc.Error, context) }
    })

    ## What refuses the transaction on chain.
    refusals : Play.Played -> List(Str)
    refusals = |p| {
        ledger = if p.tx.outputs.all(Ledger.is_allowed) { [] } else { ["the ledger (invalid output)"] }
        ledger.concat(p.runs.keep_if(|r| r.outcome.result.is_err()).map(|r| "${r.kind} script"))
    }

    ## The new states that are not well-formed, which nothing on chain refuses.
    malformed : Play.Played -> List(Str)
    malformed = |p| p.well_formed.keep_if(|w| w.outcome.result.is_err()).map(|w| w.kind)

    accepted : Play.Played -> Bool
    accepted = |p| Play.refusals(p).is_empty() and Play.malformed(p).is_empty()

    well_formed : Str, List(U8), Data -> Play.WellFormed
    well_formed = |kind, code, context| { kind, code, context, outcome: Cek.run_script(Uplc.from_script(code) ?? Uplc.Error, context) }
}

World : {
    iface : Interface.File,
    params : List(Known),
    scripts : List(Play.Script),
    live : List({ label : Str, kind : Str, input : Ledger.Input }),
    spent : List(Ledger.Ref),
    # Transactions so far, which makes references differ.
    count : U64,
}

# The scripts for some values of the parameters, or the condition that these don't meet.
start : Interface.File, List(Data) -> Try(World, { says : Str, program : Interface.Program })
start = |iface, given| {
    params = known(iface, iface.parameters, given)
    for c in iface.conditions {
        if Cek.run(Uplc.from_script(finished(iface, params, c.program)) ?? Uplc.Error).result.is_err() {
            return Err(c)
        }
    }
    scripts = iface.scripts.map(|s| {
        code = finished(iface, params, s.program)
        { name: s.name, code, hash: Uplc.script_hash(code) }
    })
    Ok({ iface, params, scripts, live: [], spent: [], count: 0 })
}

# A program with its arguments.
finished : Interface.File, List(Known), Interface.Program -> List(U8)
finished = |iface, params, { arguments, code }| Uplc.applied(bytes_of(code), arguments.map(|a| match a {
    Ref(name) => called(params, name).data
    SeedOf(kind) => Ledger.ref_data(seed_of(kind))
    HashOf(name) => Data.B(Uplc.script_hash(finished(iface, params, called(iface.scripts, name).program)))
}))

# What an interface always has under a name that it gives.
called : List({ name : Str, ..a }), Str -> { name : Str, ..a }
called = |all, name| match all.find_first(|x| x.name == name) {
    Ok(x) => x
    Err(_) => {
        crash "nothing is called `${name}`"
    }
}

bytes_of : Str -> List(U8)
bytes_of = |hex| Hex.decode(hex) ?? []

error : Syntax.Pos, Str -> Try(_, Syntax.Error)
error = |at, message| Err({ at, message })

# ---- names and literals ----

key_of : Str -> List(U8)
key_of = |name| Blake2b.hash224(name.to_utf8())

wallet : Str -> Ledger.Address
wallet = |name| { pay: Ledger.Cred.Key(key_of(name)), stake: Ok(Ledger.Cred.Key(key_of("${name}'s stake"))) }

secret_of : Str -> Int
secret_of = |name| Int.from_bytes(Blake2b.hash256("${name}'s secret".to_utf8()))

# One of the many registers of a person, which nobody else can tell is theirs.
register : Str, Str -> { g : Data, u : Data }
register = |name, which| {
    base = G1.times(G1.generator, Int.from_bytes(Blake2b.hash256("${name} ${which}".to_utf8())))
    { g: Data.B(G1.compress(base)), u: Data.B(G1.compress(G1.times(base, secret_of(name)))) }
}

asset_of : Str -> (List(U8), List(U8))
asset_of = |name| if name == "ada" { ([], []) } else { (key_of("${name}'s policy"), name.to_utf8()) }

# Stores a literal the way a datum stores a value of the given type.
slots : Interface.Types, Syntax.Type, Syntax.Literal, Syntax.Pos -> Try(List(Data), Syntax.Error)
slots = |types, type, value, at| {
    asset = |name| {
        (policy, token) = asset_of(name)
        [Data.B(policy), Data.B(token)]
    }
    match (type, value) {
        (ListOf(item), Many(items)) => {
            all = items.map_try(|x| slots(types, item, x, at).map_ok(|s| match s {
                [one] if Syntax.Type.is_plain(item) => one
                _ => Data.Array(s)
            }))?
            Ok([Data.Array(all)])
        }
        (Named("Int"), Count(n)) | (Named("Time"), Count(n)) | (Named("Duration"), Count(n)) => Ok([Data.I(n)])
        (Named("Fraction"), Part(n, d)) | (Named("Ratio"), Part(n, d)) => Ok([Data.I(n), Data.I(d)])
        (Named("Fraction"), Count(n)) | (Named("Ratio"), Count(n)) => Ok([Data.I(n), Data.I(Int.one)])
        (Named("Party"), Called(who, [])) => Ok([Ledger.address_data(wallet(who))])
        (Named("Owner"), Called(who, [])) => Ok([Ledger.Cred.to_data(Ledger.Cred.Key(key_of(who)))])
        # The first and the last of all bytes, or else a hash.
        (Named("Bytes"), Text(t)) => Ok([Data.B(t.to_utf8())])
        (Named("Bytes"), Called("first", [])) => Ok([Data.B([])])
        (Named("Bytes"), Called("last", [])) => Ok([Data.B(List.repeat(255, 28))])
        (Named("Bytes"), Called("policy", [Called(name, [])])) => Ok([Data.B(asset_of(name).0)])
        (Named("Key"), Called(who, [])) | (Named("Bytes"), Called(who, [])) => Ok([Data.B(key_of(who))])
        (Named("Stealth"), Called(who, [])) => {
            { g, u } = register(who, Str.inspect(at))
            Ok([g, u])
        }
        (Named("Asset"), Called(name, [])) => Ok(asset(name))
        (Named("Money"), Worth(n, _, name)) => Ok(asset(name).append(Data.I(n)))
        (Named("Price"), Worth(n, d, name)) => Ok(asset(name).append(Data.I(n)).append(Data.I(d)))
        (Named(record), Called(name, args)) if record == name => {
            fields = types.find_first(|t| t.name == name).map_ok(|t| t.fields) ?? []
            if fields.len() != args.len() {
                return error(at, "`${name}` has ${fields.len().to_str()} fields.")
            }
            List.map2(fields, args, |f, x| (f, x)).map_try(|(f, x)| slots(types, Syntax.Type.from_str(f.type), x, at)).map_ok(List.join)
        }
        _ => error(at, "This value doesn't have the expected type.")
    }
}

# ---- names ----

# What a name of the interface stands for.
Known : { name : Str, holds : Layout.Holds, data : Data }

# The names in the slots that store some fields.
known : Interface.File, List(Interface.Field), List(Data) -> List(Known)
known = |iface, fields, stored_in| named_in(fields.join_map(|f| Interface.slots(iface.types, Syntax.Type.from_str(f.type), f.name)), stored_in)

named_in : List(Layout.Slot), List(Data) -> List(Known)
named_in = |slots_of, stored_in| List.map2(slots_of, stored_in, |{ name, holds }, data| { name, holds, data })

within : Str, List(Interface.Field) -> List(Interface.Field)
within = |path, fields| fields.map(|f| { ..f, name: "${path}.${f.name}" })

# The names in an element of a list.
element : Interface.File, Syntax.Type, Str, Data -> List(Known)
element = |iface, type, name, data| named_in(Interface.slots(iface.types, type, name), match data {
    Array(items) if !Syntax.Type.is_plain(type) => items
    _ => [data]
})

# The fields that the datum of a state stores.
in_datum : Interface.State -> List(Interface.Field)
in_datum = |s| s.fields.drop_if(|f| s.staking == Owner(f.name))

# The fields of a state, under the name that `path` gives it.
fields_of : Interface.File, Interface.State, Str, Ledger.Output -> List(Known)
fields_of = |iface, s, path, output| {
    owner = match (s.staking, output.address.stake) {
        (Owner(f), Ok(c)) => [{ name: "${path}.${f}", holds: Plain(Named("Owner")), data: Ledger.Cred.to_data(c) }]
        _ => []
    }
    known(iface, within(path, in_datum(s)), datum_slots(output).drop_first(s.head.len())).concat(owner)
}

# A state that a transaction finds.
Found : { kind : Str, input : Ledger.Input }

# What an action meets: a state, the one that ends beside it, and what it is given. `picked` is whose
# staking a new state takes, if whoever acts can pick.
Scene : { world : World, live : Try(Found, [Nothing]), beside : Try(Found, [Nothing]), known : List(Known), picked : Try(Ledger.Cred, [NoStake]), next_id : List(U8) }

scene_of : World, Try(Found, [Nothing]), Try(Found, [Nothing]), List(U8) -> Scene
scene_of = |w, live, beside, next_id| {
    fields = |found| match found {
        Ok({ kind, input }) => state_of(w, kind).map_ok(|s| fields_of(w.iface, s, Model.variable(kind), input.output)) ?? []
        Err(_) => []
    }
    bare = { world: w, live, beside, known: fields(live).concat(fields(beside)).concat(w.params), picked: Err(NoStake), next_id }
    asset = |name, policy, token| [(".policy", policy), (".name", token)].map(|(part, b)| { name: "${name}${part}", holds: Plain(Named("Bytes")), data: Data.B(b) })
    informed(bare, asset("ada", [], []).concat(w.iface.states.join_map(|s| {
        (policy, id) = (hash_of(w, s.name), id_of(bare, s.name))
        asset("seal of ${s.name}", policy, [0].concat(id)).concat(s.claim.map_ok(|c| asset(c, policy, id)) ?? [])
    })))
}

informed : Scene, List(Known) -> Scene
informed = |scene, more| { ..scene, known: more.concat(scene.known) }

datum_slots : Ledger.Output -> List(Data)
datum_slots = |o| match o.datum {
    Ok(Array(items)) | Ok(Constr(_, items)) => items
    _ => []
}

state_of : World, Str -> Try(Interface.State, [Missing])
state_of = |w, kind| w.iface.states.find_first(|s| s.name == kind).map_err(|_| Missing)

# The script with the name that a kind of state gives.
script_of : World, List({ name : Str, ..a }), Str -> { name : Str, ..a }
script_of = |w, scripts, kind| called(scripts, called(w.iface.states, kind).script)

cases_of : World, Str -> Interface.Script
cases_of = |w, kind| script_of(w, w.iface.scripts, kind)

code_of : World, Str -> List(U8)
code_of = |w, kind| script_of(w, w.scripts, kind).code

hash_of : World, Str -> List(U8)
hash_of = |w, kind| script_of(w, w.scripts, kind).hash

data_at : Scene, Str -> Try(Data, [Absent])
data_at = |scene, name| match scene.known.find_first(|k| k.name == name) {
    Ok(k) => Ok(k.data)
    Err(_) => match name.split_last(".") {
        Ok({ before, after: "hash" }) => Ok(Data.B(credential(data_at(scene, before)?).hash()))
        _ => Err(Absent)
    }
}

resolve : Scene, Interface.Value -> Try(Data, [Absent])
resolve = |scene, value| match value {
    Ref(name) => data_at(scene, name)
    Bytes(hex) => Hex.decode(hex).map_ok(|b| Data.B(b)).map_err(|_| Absent)
}

bytes_at : Scene, Str -> List(U8)
bytes_at = |scene, name| match data_at(scene, name) {
    Ok(B(b)) => b
    _ => []
}

# What tells the tokens of a state from those of others. It is new unless the transaction finds the state.
id_of : Scene, Str -> List(U8)
id_of = |scene, kind| match state_of(scene.world, kind).map_ok(|s| s.called) {
    Ok(Ok(value)) => match resolve(scene, value) {
        Ok(B(b)) => b
        _ => []
    }
    _ => match [scene.live, scene.beside].find_first(|x| x.map_ok(|found| found.kind) == Ok(kind)) {
        Ok(Ok(found)) => match datum_slots(found.input.output) {
            [B(id), ..] => id
            _ => scene.next_id
        }
        _ => scene.next_id
    }
}

# The policy and the name of an asset.
asset_at : Scene, Str -> (List(U8), List(U8))
asset_at = |scene, key| (bytes_at(scene, "${key}.policy"), bytes_at(scene, "${key}.name"))

held : Scene, Ledger.Value, Str -> Int
held = |scene, value, asset| {
    (policy, name) = asset_at(scene, asset)
    Ledger.amount(value, policy, name)
}

worth : Scene, Str, Int -> Ledger.Value
worth = |scene, asset, n| {
    (policy, name) = asset_at(scene, asset)
    Ledger.set([], policy, name, n)
}

number_at : Scene, List((Str, Int)), Str -> Try(Int, [Absent])
number_at = |scene, given, name| match given.find_first(|(n, _)| n == name) {
    Ok((_, n)) => Ok(n)
    Err(_) => {
        quantities = [scene.live, scene.beside].join_map(|x| match x {
            Ok({ kind, input }) => match state_of(scene.world, kind) {
                Ok(s) => {
                    amount = |asset| held(scene, input.output.value, asset)
                    claims = s.claim.map_ok(|c| [("${c}.supply", Int.minus(Int.of(Model.whole_supply), amount(c)))]) ?? []
                    s.holds.map(|h| (h.name, amount(h.asset))).concat(claims)
                }
                Err(_) => []
            }
            Err(_) => []
        })
        match quantities.find_first(|(n, _)| n == name) {
            Ok((_, n)) => Ok(n)
            Err(_) => match data_at(scene, name)? {
                I(n) => Ok(n)
                _ => Err(Absent)
            }
        }
    }
}

Numbers : Interface.Factor -> Try(Int, [Absent])

numbers_in : Scene, List((Str, Int)), List((Str, Int)) -> Numbers
numbers_in = |scene, given, totals| |factor| match factor {
    Ref(name) => number_at(scene, given, name)
    Total(name) => Ok(totals.find_first(|(n, _)| n == name).map_ok(|(_, n)| n) ?? Int.zero)
    Final(_) | Now => Err(Absent)
}

sum_at : Interface.Sum, Numbers -> Try(Int, [Absent])
sum_at = |sum, number| sum.fold_try(Int.zero, |total, term| {
    coefficient = Int.from_digits(term.coefficient) ? |_| Absent
    product = term.factors.fold_try(coefficient, |n, factor| Ok(Int.times(n, number(factor)?)))?
    Ok(Int.plus(total, product))
})

round : Interface.Amount, Numbers -> Try(Int, [Absent])
round = |r, number| {
    num = sum_at(r.num, number)?
    den = sum_at(r.den, number)?
    up = if r.round == Up { Int.minus(den, Int.one) } else { Int.zero }
    # Scripts refuse every amount where a divisor is not positive.
    Ok(Int.div_mod(Int.plus(num, up), den).map_ok(|(q, _)| q) ?? Int.zero)
}

# ---- drafts ----

# A transaction under construction. Positions are only known once all inputs are.
Draft : {
    # A state's input, with the output that continues it.
    states : List({ kind : Str, input : Ledger.Input, next : Try(Ledger.Output, [Gone]), case : U64, hints : Hints }),
    others : List((Str, Ledger.Output)),
    mints : List({ kind : Str, name : List(U8), amount : Int, case : U64, hints : Hints }),
    # What someone spends instead of their other coins.
    seeds : List((Str, Ledger.Ref)),
    # What each person gains, negative for what they give.
    gains : List((Str, Ledger.Value)),
    signers : List(List(U8)),
    published : List(Ledger.Input),
    # Those who must be paid something, because a new state names them.
    shown : List(Ledger.Address),
    timed : { from : Bool, until : Bool },
    # What the interface says against it.
    objections : List(Str),
    # The states among the outputs, and the input that each comes from, if it is a state.
    live : List({ label : Str, kind : Str, output : Str, from : Try(Ledger.Ref, [Nobody]) }),
}

# What to write in a redeemer.
Hints : List((Interface.Part, Hint))

# `Position` of an output of the draft, by name, or of an input, or of the reference input that publishes a
# fact, or of the redeemer for an input. `Shown` is any output for someone.
Hint : [Exactly(Data), Position(Str), Input(Ledger.Ref), Published(Ledger.Ref), Turn(Ledger.Ref), Signer(List(U8)), Shown(Ledger.Address)]

blank : Draft
blank = { states: [], others: [], mints: [], seeds: [], gains: [], signers: [], published: [], shown: [], timed: { from: Bool.False, until: Bool.False }, objections: [], live: [] }

gain : Draft, Str, Ledger.Value -> Draft
gain = |d, who, value| match d.gains.find_first_index(|(w, _)| w == who) {
    Ok(i) => { ..d, gains: d.gains.update(i, |(w, v)| (w, Ledger.add(v, value))) ?? [] }
    Err(_) => { ..d, gains: d.gains.append((who, value)) }
}

wallet_ref : World, Str -> Ledger.Ref
wallet_ref = |w, who| { id: Blake2b.hash256("${who}'s coins ${w.count.to_str()}".to_utf8()), index: 0 }

# The output that whoever creates the only state of a kind has to spend.
seed_of : Str -> Ledger.Ref
seed_of = |kind| { id: Blake2b.hash256("the seed of ${kind}".to_utf8()), index: 0 }

state_id : Ledger.Ref -> List(U8)
state_id = |ref| Blake2b.hash224([ref.index.to_u8_wrap()].concat(ref.id))

# Lovelace for a state. Scripts keep what it starts with, and the ledger asks for more when it gets
# larger.
provision : I128
provision = 3000000

# Adds the lovelace that an output needs. Returns what was added.
fund : Ledger.Output -> (Ledger.Output, Ledger.Value)
fund = |o| provide(o, 0)

# The same for a state, with room to grow.
provide : Ledger.Output, I128 -> (Ledger.Output, Ledger.Value)
provide = |o, room| {
    least = Ledger.min_lovelace({ ..o, value: Ledger.set(o.value, [], [], Int.of(provision)) }).to_i128().max(room)
    missing = Int.minus(Int.of(least), Ledger.lovelace(o.value))
    if missing.is_negative() or missing.is_zero() {
        (o, [])
    } else {
        added = Ledger.set([], [], [], missing)
        ({ ..o, value: Ledger.add(o.value, added) }, added)
    }
}

# The lovelace that a new state gets for room to grow, unless it counts its lovelace.
room_for : Scene, List(Str) -> I128
room_for = |scene, assets| if assets.any(|a| asset_at(scene, a).0.is_empty()) { 0 } else { provision }

event : World, Syntax.Event -> Try((World, Play.Played), Syntax.Error)
event = |w, e| {
    # Uses of the same state share its input.
    groups = e.uses.fold([], |found, u| match (u.on, found.find_first_index(|g| g.on == u.on)) {
        (Ok(_), Ok(i)) => found.update(i, |g| { ..g, uses: g.uses.append(u) }) ?? found
        _ => found.append({ on: u.on, uses: [u] })
    })
    draft = groups.fold_try(blank, |d, g| match g.on {
        Ok(label) => spend(w, d, labelled(w, label, e.at)?, g.uses, e)
        Err(_) => g.uses.fold_try(d, |acc, u| match u.what {
            Creates(kind, holding) => create(w, acc, u, kind, holding, e.at)
            Does(name) => open(w, acc, u, name, e)
        })
    })?
    after = { ..w, count: w.count + 1 }
    (tx, outputs) = assemble(w, draft, e)?
    index_of = |l| outputs.find_first_index(|n| n == l.output) ?? 0
    bare = run(w, draft, tx, e)
    well_formed = draft.live.join_map(|l| match (state_of(w, l.kind).map_ok(|s| s.well_formed), bare.tx.outputs.get(index_of(l))) {
        (Ok(Ok(program)), Ok(output)) => [Play.well_formed(l.kind, finished(w.iface, w.params, program), Ledger.output_data(output))]
        _ => []
    })
    new_states = draft.live.join_map(|l| bare.tx.outputs.get(index_of(l)).map_ok(|output| unsound(w, l.kind, output, e)) ?? [])
    poor = if bare.tx.outputs.all(Ledger.is_allowed) { [] } else { ["an output holds too little"] }
    played = { ..bare, well_formed, objections: bare.objections.concat(new_states).concat(poor) }
    if e.rejected or !Play.accepted(played) {
        return Ok((w, played))
    }
    id = Ledger.id(played.tx)
    born = draft.live.join_map(|l| {
        index = index_of(l)
        played.tx.outputs.get(index).map_ok(|output| [{ label: l.label, kind: l.kind, input: { ref: { id, index }, output } }]) ?? []
    })
    spent = draft.states.map(|s| s.input.ref)
    kept = w.live.drop_if(|l| spent.contains(l.input.ref))
    Ok(({ ..after, live: kept.concat(born), spent: w.spent.concat(played.tx.inputs.map(|i| i.ref)) }, played))
}

labelled : World, Str, Syntax.Pos -> Try({ label : Str, kind : Str, input : Ledger.Input }, Syntax.Error)
labelled = |w, label, at| w.live.find_first(|l| l.label == label).map_err(|_| { at, message: "There is no state labelled `${label}`." })

# A state that nobody's script has to approve.
create : World, Draft, Syntax.Use, Str, List(Syntax.Literal), Syntax.Pos -> Try(Draft, Syntax.Error)
create = |w, d, u, variable, holding, at| {
    s = w.iface.states.find_first(|x| Model.variable(x.name) == variable) ? |_| { at, message: "There is no state called `${variable}`." }
    declared = s.fields
    if declared.len() != u.args.len() {
        return error(at, "`${s.name}` has ${declared.len().to_str()} fields.")
    }
    parts = List.map2(declared, u.args, |f, x| (f, x)).map_try(|(f, x)| slots(w.iface.types, Syntax.Type.from_str(f.type), x, at).map_ok(|stored_as| (f.name, stored_as)))?
    all = parts.drop_if(|(name, _)| s.staking == Owner(name)).join_map(|(_, stored_as)| stored_as)
    owner = match parts.find_first(|(name, _)| s.staking == Owner(name)) {
        Ok((_, [x])) => Ok(credential(x))
        _ => picked(u)
    }
    if u.staked.is_ok() and s.staking != Anyone {
        return error(at, "A `${variable}` is not `staked by anyone`, so nobody can be picked.")
    }
    value = holding.fold([], |v, h| match h {
        Worth(n, _, name) => {
            (policy, token) = asset_of(name)
            Ledger.add(v, Ledger.set([], policy, token, n))
        }
        _ => v
    })
    bare = output_of(w, s, [], all, owner, value)
    scene = scene_of(w, Ok({ kind: s.name, input: { ref: wallet_ref(w, u.who), output: bare } }), Err(Nothing), [])
    (output, _) = provide(bare, room_for(scene, s.holds.map(|h| h.asset)))
    name = u.label ?? "unnamed"
    Ok(gain({
        ..d,
        others: d.others.append((name, output)),
        live: d.live.append({ label: name, kind: s.name, output: name, from: Err(Nobody) }),
    }, u.who, Ledger.negate(output.value)))
}

# A state with its identity and the slots of its fields. `owner` is who decides on its staking, if the fields
# don't say it. Its tag is only known once all inputs are.
output_of : World, Interface.State, List(U8), List(Data), Try(Ledger.Cred, [NoStake]), Ledger.Value -> Ledger.Output
output_of = |w, s, id, fields, owner, value| {
    field = |name| known(w.iface, in_datum(s), fields).find_first(|k| k.name == name).map_ok(|k| k.data) ?? Data.B([])
    stake = match s.staking {
        Nobody => Err(NoStake)
        Anyone | Owner(_) => owner
        Key(name) => Ok(credential(field(name)))
        Like(name) => address_of(field(name)).stake
    }
    head = s.head.map(|h| match h {
        Id => Data.B(id)
        Tag => Data.I(Int.zero)
    })
    { address: { pay: Ledger.Cred.Script(hash_of(w, s.name)), stake }, value, datum: Ok(data_of_slots(head.concat(fields), s.constructor)), script: Err(NoScript) }
}

data_of_slots : List(Data), Try(U64, [Missing]) -> Data
data_of_slots = |fields, constructor| match constructor {
    Ok(k) => Data.Constr(k, fields)
    Err(_) => Data.Array(fields)
}

# Whose staking the creator of a state picks: nobody's, unless the journey says so.
picked : Syntax.Use -> Try(Ledger.Cred, [NoStake])
picked = |u| match u.staked {
    Ok(who) => wallet(who).stake
    Err(_) => Err(NoStake)
}

# The credential of a key, an owner or a party.
credential : Data -> Ledger.Cred
credential = |d| match d {
    B(h) => Ledger.Cred.Key(h)
    Constr(0, [B(h)]) => Ledger.Cred.Key(h)
    Constr(_, [B(h)]) => Ledger.Cred.Script(h)
    Constr(_, [pay, _]) => credential(pay)
    _ => Ledger.Cred.Key([])
}

address_of : Data -> Ledger.Address
address_of = |d| match d {
    Constr(_, [pay, Constr(0, [Constr(0, [stake])])]) => { pay: credential(pay), stake: Ok(credential(stake)) }
    Constr(_, [pay, _]) => { pay: credential(pay), stake: Err(NoStake) }
    _ => wallet("nobody")
}

# What an action was given: amounts under the names its flows use, the others as names, and what the
# redeemer writes of them.
Arguments : { numbers : List((Str, Int)), known : List(Known), hints : Hints, published : List(Ledger.Input) }

publish : Scene, Str, Str, List(Data) -> Ledger.Input
publish = |scene, name, asset, fields| {
    value = Ledger.add(Ledger.ada(provision), worth(scene, asset, Int.one))
    output = { address: wallet(name), value, datum: Ok(Data.Array(fields)), script: Err(NoScript) }
    { ref: { id: Blake2b.hash256("${name} ${scene.world.count.to_str()}".to_utf8()), index: 0 }, output }
}

# The names in a published fact.
seen : World, { name : Str, type : Str, .. }, Ledger.Input -> List(Known)
seen = |w, fact, input| match state_of(w, fact.type) {
    Ok(s) => fields_of(w.iface, s, fact.name, input.output)
    Err(_) => known(w.iface, [{ name: fact.name, type: fact.type }], datum_slots(input.output))
}

# The names in an argument that is not a number, and its parts in a redeemer.
argument : World, Str, Interface.Field, List(Data) -> { known : List(Known), hints : Hints }
argument = |w, action, input, parts| {
    known: known(w.iface, [{ ..input, name: "${action}.${input.name}" }], parts),
    hints: parts.map_with_index(|x, k| (Argument(input.name, k), Exactly(x))),
}

arguments : Scene, Interface.Action, Syntax.Use, Syntax.Pos -> Try(Arguments, Syntax.Error)
arguments = |scene, action, u, at| {
    w = scene.world
    expected = action.asks.len() + action.choose.len()
    if u.args.len() != expected {
        return error(at, "`${action.name}` takes ${expected.to_str()} arguments.")
    }
    picks = action.creates.concat(action.pays.join_map(|p| match p.to {
        New(c) => [c]
        Someone(_) => []
    })).keep_if(|c| c.stake == Pick).map(|c| c.state)
    if u.staked.is_ok() and picks.is_empty() {
        return error(at, "`${action.name}` creates no state that is `staked by anyone`, so nobody can be picked.")
    }
    first = { numbers: [], known: [], hints: picks.map(|kind| (Staking(kind), Exactly(Ledger.stake_data(picked(u))))), published: [] }
    inputs = List.map2(action.asks, u.args, |i, x| (i, x)).fold_try(first, |acc, (input, x)| match (input.type, x) {
        ("Int", Count(n)) => Ok({ ..acc, numbers: acc.numbers.append(("${action.name}.${input.name}", n)) })
        _ => {
            given = argument(w, action.name, input, slots(w.iface.types, Syntax.Type.from_str(input.type), x, at)?)
            Ok({ ..acc, known: acc.known.concat(given.known), hints: acc.hints.concat(given.hints) })
        }
    })?
    if u.facts.len() != action.given.len() {
        return error(at, "`${action.name}` relies on ${action.given.len().to_str()} facts.")
    }
    informed_by = List.map2(action.given, u.facts, |g, x| (g, x)).fold_try(inputs, |acc, (g, x)| {
        input = match x {
            Called(label, []) if state_of(w, g.type).is_ok() => labelled(w, label, at)?.input
            _ => publish(informed(scene, acc.known), g.name, g.asset, slots(w.iface.types, Syntax.Type.from_str(g.type), x, at)?)
        }
        Ok({ ..acc, known: acc.known.concat(seen(w, g, input)), hints: acc.hints.append((Reference(g.name), Published(input.ref))), published: acc.published.append(input) })
    })?
    Ok(List.map2(action.choose, u.args.drop_first(action.asks.len()), |c, x| (c, x)).fold(informed_by, |acc, (c, x)| {
        index = match x {
            Count(n) => n
            _ => Int.zero
        }
        chosen = choice(informed(scene, acc.known), c, index.to_u64() ?? 0)
        { ..acc, known: acc.known.concat(chosen.known), hints: acc.hints.concat(chosen.hints) }
    }))
}

# The element of a list that whoever acts picks.
choice : Scene, { name : Str, from : Str }, U64 -> { known : List(Known), hints : Hints }
choice = |scene, { name, from }, index| {
    found = match scene.known.find_first(|k| k.name == from) {
        Ok({ holds: Plain(ListOf(type)), data: Array(items), .. }) => items.get(index).map_ok(|x| element(scene.world.iface, type, name, x)) ?? []
        _ => []
    }
    { known: found, hints: [(Choice(name), Exactly(Data.I(Int.of_u64(index))))] }
}

add_number : List((a, Int)), a, Int -> List((a, Int)) where [a.is_eq : a, a -> Bool]
add_number = |all, name, n| match all.find_first_index(|(x, _)| x == name) {
    Ok(i) => all.update(i, |(x, m)| (x, Int.plus(m, n))) ?? all
    Err(_) => all.append((name, n))
}

# The value of moves into and out of a state, and the amounts in their order.
moved : Scene, Str, List(Interface.Move), Numbers, Syntax.Event -> Try({ value : Ledger.Value, amounts : List(Int) }, Syntax.Error)
moved = |scene, action, moves, number, e| moves.fold_try({ value: [], amounts: [] }, |acc, m| {
    n = due(m.amount, m.into, number, e) ? |_| { at: e.at, message: "I can't compute an amount of `${action}`." }
    Ok({ value: Ledger.add(acc.value, worth(scene, m.asset, if m.into { n } else { n.negate() })), amounts: acc.amounts.append(n) })
})

# An amount at one end of the interval in which a transaction is valid.
timely : Numbers, Syntax.Event, [Start, End] -> Numbers
timely = |number, e, side| |name| match e.window {
    Ok(window) if name == Now => Ok(Int.of_u64(if side == End { window.until } else { window.from }))
    _ => number(name)
}

# Time counts against whoever submits: they owe the most that is due in the interval, and are owed
# the least.
due : Interface.Amount, Bool, Numbers, Syntax.Event -> Try(Int, [Absent])
due = |amount, owes, number, e| {
    from = round(amount, timely(number, e, Start))?
    until = round(amount, timely(number, e, End))?
    Ok(if Int.is_lt(from, until) == owes { until } else { from })
}

# Who can approve. A counterexample says what a rule allows, whoever has to approve it.
Actors : [Anyone, Only(List(Str))]

# All that act in a transaction sign it.
actors_of : Syntax.Event -> Actors
actors_of = |e| Only(e.uses.join_map(|u| [u.who].concat(u.others)))

# Signatures, address witnesses and interval bounds that a way through a script needs.
witnesses : Scene, Draft, Actors, Interface.Case -> { draft : Draft, hints : Hints }
witnesses = |scene, d, actors, case| {
    timed = { from: d.timed.from or case.reads.from, until: d.timed.until or case.reads.until }
    number = |n| Exactly(Data.I(n))
    case.redeemer.fold({ draft: { ..d, timed }, hints: [] }, |acc, part| {
        hinted = |hint| { ..acc, hints: acc.hints.append((part, hint)) }
        match part {
            Signer(who, k) => match able(scene, actors, who).get(k) {
                Ok({ key, .. }) => { ..hinted(Signer(key)), draft: { ..acc.draft, signers: Unique.of(acc.draft.signers.append(key)) } }
                Err(_) => acc
            }
            Member(who, k) => able(scene, actors, who).get(k).map_ok(|m| hinted(number(Int.of_u64(m.position)))) ?? acc
            Challenge(name) => hinted(number(proof(scene, actors, name).challenge))
            Answer(name) => hinted(number(proof(scene, actors, name).answer))
            Someone(name) => {
                someone = address_of(data_at(scene, name) ?? Data.B([]))
                { ..hinted(Shown(someone)), draft: { ..acc.draft, shown: acc.draft.shown.append(someone) } }
            }
            _ => acc
        }
    })
}

# Those who act and can approve, with the key that signs, and their position if they are in a group.
able : Scene, Actors, Interface.Approver -> List({ position : U64, key : List(U8) })
able = |scene, actors, who| {
    acts = |h| match actors {
        Anyone => Bool.True
        Only(people) => people.any(|name| key_of(name) == h)
    }
    signing = |people| people.map_with_index(|person, position| match person {
        B(key) | Constr(0, [B(key)]) | Constr(0, [Constr(0, [B(key)]), _]) if acts(key) => [{ position, key }]
        _ => []
    }).join()
    named = |name| data_at(scene, name) ?? Data.I(Int.zero)
    match who {
        One(name) => signing([named(name)])
        Of(_, names) => signing(names.map(named))
        Among(_, list) => match named(list) {
            Array(people) => signing(people)
            _ => []
        }
        Secret(name) => [{ position: 0, key: proof(scene, actors, name).once }]
    }
}

# What the interface says against an action: who doesn't approve it, and the conditions that don't hold.
objections : Scene, Actors, Interface.Action, Numbers, Syntax.Event -> List(Str)
objections = |scene, actors, action, number, e| {
    missing = action.by.drop_if(|who| match who {
        One(_) => !able(scene, actors, who).is_empty()
        Of(n, _) | Among(n, _) => able(scene, actors, who).len() >= n
        Secret(name) => proof(scene, actors, name).known
    }).map(|who| "`${action.name}` needs ${Str.inspect(who)}")
    missing.concat(unmet(scene, action.needs, number, e))
}

# The conditions that don't hold in the whole interval in which a transaction is valid. Nobody can tell what
# all the states that belong to another one add up to.
unmet : Scene, List(Interface.Condition), Numbers, Syntax.Event -> List(Str)
unmet = |scene, conditions, number, e| {
    adds_up = |sum| sum.any(|t| t.factors.any(|f| match f {
        Total(name) => scene.world.iface.states.any(|s| name.starts_with("${Model.variable(s.name)}."))
        _ => Bool.False
    }))
    always = |sum, holds| adds_up(sum) or [Start, End].all(|side| sum_at(sum, timely(number, e, side)).map_ok(holds) ?? Bool.False)
    conditions.drop_if(|c| match c {
        AtLeastZero(sum) => always(sum, |n| !n.is_negative())
        Zero(sum) => always(sum, |n| n.is_zero())
        Same(a, b) => resolve(scene, a).is_ok() and resolve(scene, a) == resolve(scene, b)
        Before(a, b) => match (resolve(scene, a), resolve(scene, b)) {
            (Ok(B(x)), Ok(B(y))) => Ledger.byte_order(x, y) == Before
            _ => Bool.False
        }
        Different(a, b) => asset_at(scene, a) != asset_at(scene, b)
        Counts(n, list) => match data_at(scene, list) {
            Ok(Array(items)) => items.len() >= n
            _ => Bool.False
        }
    }).map(|c| Str.inspect(c))
}

# The conditions of its kind that a state breaks.
unsound : World, Str, Ledger.Output, Syntax.Event -> List(Str)
unsound = |w, kind, output, e| {
    scene = scene_of(w, Ok({ kind, input: { ref: { id: [], index: 0 }, output } }), Err(Nothing), [])
    unmet(scene, state_of(w, kind).map_ok(|s| s.always) ?? [], numbers_in(scene, [], []), e)
}

# Shows that someone who acts knows a secret. A key that nothing else uses signs, so that the signature
# doesn't tell who it is.
proof : Scene, Actors, Str -> { known : Bool, once : List(U8), challenge : Int, answer : Int }
proof = |scene, actors, name| {
    (base, public) = (bytes_at(scene, "${name}.g"), bytes_at(scene, "${name}.u"))
    point = G1.uncompress(base) ?? G1.generator
    people = match actors {
        Anyone => ["someone"]
        Only(all) => all
    }
    knows = |x| G1.compress(G1.times(point, secret_of(x))) == public
    who = people.find_first(knows) ?? (people.first() ?? "")
    once = key_of("${who}'s key ${scene.world.count.to_str()}")
    nonce = Int.from_bytes(Blake2b.hash256("${who} ${Str.inspect(base)} ${Str.inspect(once)}".to_utf8()))
    challenge = Int.from_bytes(Blake2b.hash224(base.concat(G1.compress(G1.times(point, nonce))).concat(public).concat(once)))
    (_, answer) = Int.div_mod(Int.minus(nonce, Int.times(challenge, secret_of(who))), G1.order) ?? (Int.zero, Int.zero)
    { known: knows(who), once, challenge, answer }
}

# The first case that allows some actions, in a certain way.
case_for : List(Interface.Case), List(Str), [Acts, Closes, Guided, Seals] -> Try((U64, Interface.Case), [Impossible])
case_for = |cases, names, way| cases.map_with_index(|c, i| (i, c)).find_first(|(_, c)| c.way == way and names.all(|n| c.actions.contains(n))).map_err(|_| Impossible)

action_of : World, Str, Syntax.Pos -> Try(Interface.Action, Syntax.Error)
action_of = |w, name, at| w.iface.actions.find_first(|a| a.name == name).map_err(|_| { at, message: "There is no action `${name}`." })

# What to do with the last claims of a state: they are burned, with its seals.
burnt : Scene, Str, Ledger.Value -> { mints : List({ kind : Str, name : List(U8), amount : Int, case : U64, hints : Hints }), left : Ledger.Value }
burnt = |scene, kind, value| {
    policy = hash_of(scene.world, kind)
    issued(scene, kind).fold({ mints: [], left: value }, |acc, name| {
        n = Ledger.amount(value, policy, name)
        if n.is_zero() { acc } else { { mints: acc.mints.append({ kind, name, amount: n.negate(), case: 0, hints: [] }), left: Ledger.set(acc.left, policy, name, Int.zero) } }
    })
}

spend : World, Draft, { label : Str, kind : Str, input : Ledger.Input }, List(Syntax.Use), Syntax.Event -> Try(Draft, Syntax.Error)
spend = |w, d, live, uses, e| {
    first = uses.first() ? |_| { at: e.at, message: "nothing happens" }
    found = |l| Ok({ kind: l.kind, input: l.input })
    beside = match first.beside {
        Ok(label) => found(labelled(w, label, e.at)?)
        Err(_) => Err(Nothing)
    }
    base = { ..scene_of(w, found(live), beside, state_id(live.input.ref)), picked: picked(first) }
    planned = uses.map_try(|u| {
        action = action_of(w, match u.what {
            Does(name) => name
            Creates(name, _) => name
        }, e.at)?
        Ok({ who: u.who, action, args: arguments(base, action, u, e.at)? })
    })?
    act(informed(base, planned.join_map(|p| p.args.known)), d, live, planned, first.label, e)
}

# One or several actions on a state. `label` names the state that they create, or else the one they lead to.
act : Scene, Draft, { label : Str, kind : Str, input : Ledger.Input }, List({ who : Str, action : Interface.Action, args : Arguments }), Try(Str, [NoLabel]), Syntax.Event -> Try(Draft, Syntax.Error)
act = |scene, d, live, planned, label, e| {
    w = scene.world
    at = e.at
    cases = cases_of(w, live.kind).spend
    names = planned.map(|p| p.action.name)
    (index, case) = case_for(cases, names, Acts) ? |_| { at, message: "`${names->Str.join_with("` and `")}` can't happen together on `${live.label}`." }
    payer = planned.first().map_ok(|p| p.who) ?? ""
    totals = planned.join_map(|p| p.args.numbers).fold([], |all, (name, n)| add_number(all, name, n))
    tag = Ok(Ledger.ref_data(live.input.ref))
    var $value = live.input.output.value
    var $d = { ..d, published: d.published.concat(planned.join_map(|p| p.args.published)) }
    var $amounts = totals.map(|(name, n)| (Number(name), n))
    var $payments = []
    for p in planned {
        number = numbers_in(scene, p.args.numbers, totals)
        m = moved(scene, p.action.name, p.action.moves, number, e)?
        $value = Ledger.add($value, m.value)
        $d = gain($d, p.who, Ledger.negate(m.value))
        $amounts = m.amounts.map_with_index(|n, i| (Moved(p.action.name, i), n)).fold($amounts, |all, (part, n)| add_number(all, part, n))
        for (j, q) in p.action.pays.map_with_index(|q, j| (j, q)) {
            n = due(q.amount, Bool.True, number, e) ? |_| { at, message: "I can't compute a payment of `${p.action.name}`." }
            $amounts = add_number($amounts, Paid(j), n)
            value = worth(scene, q.asset, n)
            payment : { to : Str, asset : Str, output : Ledger.Output, kind : Try(Str, [Nobody]), room : I128 }
            payment = match q.to {
                Someone(name) => { to: name, asset: q.asset, output: { address: address_of(data_at(scene, name) ?? Data.B([])), value, datum: tag, script: Err(NoScript) }, kind: Err(Nobody), room: 0 }
                New(c) => { to: "", asset: "", output: created_beside(scene, live.kind, live.input.ref, c, number, value, e)?, kind: Ok(c.state), room: room_for(scene, c.assets) }
            }
            same = |x| { ..x, output: { ..x.output, value } } == payment
            $payments = match $payments.find_first_index(same) {
                Ok(i) => $payments.update(i, |x| { ..x, output: { ..x.output, value: Ledger.add(x.output.value, value) } }) ?? $payments
                Err(_) => $payments.append(payment)
            }
        }
    }
    creates = $payments.any(|p| p.kind.is_ok())
    next_label = if creates { live.label } else { label ?? live.label }
    place = |k| "payment ${k.to_str()} ${live.label}"
    for (k, p) in $payments.map_with_index(|p, k| (k, p)) {
        (output, _) = provide(p.output, p.room)
        new = p.kind.map_ok(|kind| [{ label: label ?? "unnamed", kind, output: place(k), from: Ok(live.input.ref) }]) ?? []
        $d = gain({ ..$d, others: $d.others.append((place(k), output)), live: $d.live.concat(new) }, payer, Ledger.negate(output.value))
    }
    ends = match planned.map(|p| p.action.then) {
        [Ends(_), ..] => 1
        _ => 0
    }
    chosen = $amounts.map(|(part, n)| (part, Exactly(Data.I(n)))).concat(planned.join_map(|p| p.args.hints))
    signed = witnesses(scene, $d, actors_of(e), case)
    $d = signed.draft
    beside = match scene.beside {
        Ok(l) => {
            (guide, _) = case_for(cases, [], Guided) ? |_| { at, message: "`${l.kind}` can't end here." }
            hints = [(OwnInput, Input(l.input.ref)), (WholeInput, Input(live.input.ref)), (WholeRedeemer, Turn(live.input.ref))]
            $d = gain({ ..$d, states: $d.states.append({ kind: l.kind, input: l.input, next: Err(Gone), case: guide, hints }) }, payer, l.input.output.value)
            [(OtherInput, Input(l.input.ref))]
        }
        Err(_) => []
    }
    # Everyone in a list comes after all other payments.
    first_each = $payments.len() + ends
    everyone = each_paid(scene, if first_each == 0 { tag } else { Err(NoDatum) }, names, |one, amount| {
        round(amount, numbers_in(one, totals, totals))
    }) ? |_| { at, message: "I can't compute what everyone gets." }
    to_each = |draft| everyone.fold(draft, |acc, output| {
        gain({ ..acc, others: acc.others.append(("each ${live.label}", output)) }, payer, Ledger.negate(output.value))
    })
    next_name = "next ${live.label}"
    outputs = $payments.map_with_index(|_, k| k).concat(List.repeat($payments.len(), ends)).map(|k| (Output(Payment(k)), Position(place(k))))
    hints = chosen.concat(outputs).concat(signed.hints).concat(beside).concat([(OwnInput, Input(live.input.ref)), (Output(Next), Position(next_name)), (Output(Payment(first_each)), Position("each ${live.label}"))])
    # Requirements see the combined flows and the successor's fields. On exit the remainder
    # is still in the balance before it is handed out.
    balance = { ..live.input.output, value: $value }
    keep = |draft, next, case_index| {
        output = match planned.first().map_ok(|p| p.action.then) {
            Ok(Becomes(c)) if c.state != live.kind => balance
            _ => next ?? balance
        }
        after = scene_of(w, Ok({ kind: live.kind, input: { ..live.input, output } }), Err(Nothing), scene.next_id)
        issues = planned.join_map(|p| {
            before = numbers_in(scene, p.args.numbers, totals)
            number = |factor| match factor {
                Final(name) => match number_at(after, [], name) {
                    Ok(n) => Ok(n)
                    Err(_) => before(Ref(name))
                }
                _ => before(factor)
            }
            objections(scene, actors_of(e), p.action, number, e)
        })
        { ..draft, objections: draft.objections.concat(issues), states: draft.states.append({ kind: live.kind, input: live.input, next, case: case_index, hints }) }
    }
    continues = |draft, kind, output| {
        kept = keep(draft, Ok(output), index)
        { ..kept, live: kept.live.append({ label: next_label, kind, output: next_name, from: Ok(live.input.ref) }) }
    }
    # A state that ends takes the claims it still holds with it.
    end = burnt(scene, live.kind, $value)
    state = state_of(w, live.kind) ? |_| { at, message: "There is no state `${live.kind}`." }
    match planned.map(|p| (p.action.then, p.args.numbers)) {
        [(Becomes(c), numbers), ..] => {
            number = numbers_in(scene, numbers, totals)
            made = born(scene, c, number, $value, e)?
            draft = continues(gain(to_each($d), payer, made.gained), c.state, made.output)
            minting(scene, draft, c, made.output, names, chosen, live.input.ref, next_name, e)
        }
        [(Ends(to), _), ..] => {
            address = address_of(data_at(scene, to) ?? Data.B([]))
            (output, added) = fund({ address, value: end.left, datum: tag, script: Err(NoScript) })
            rest = place($payments.len())
            paid = gain({ ..$d, others: $d.others.append((rest, output)), mints: $d.mints.concat(end.mints) }, payer, Ledger.negate(added))
            Ok(keep(to_each(paid), Err(Gone), index))
        }
        [(EndsAnywhere, _), ..] => Ok(gain(keep({ ..to_each($d), mints: $d.mints.concat(end.mints) }, Err(Gone), index), payer, end.left))
        _ => {
            nothing_left = state.holds.all(|h| held(scene, end.left, h.asset).is_zero())
            all_back = nothing_left and state.claim.map_ok(|c| held(scene, $value, c)) == Ok(Int.of(Model.whole_supply))
            match case_for(cases, names, Closes) {
                Ok((last, _)) if all_back => Ok(gain(keep({ ..to_each($d), mints: $d.mints.concat(end.mints) }, Err(Gone), last), payer, end.left))
                _ => Ok(continues(to_each($d), live.kind, balance))
            }
        }
    }
}

# ---- counterexamples ----

# Slots of a value of some type, with numbers from a counterexample, which doesn't tell those that don't matter. A
# list has the element that an action chooses, or as many as there are `people`.
filled : Interface.Types, Syntax.Type, Str, { chosen : Str, people : U64, value : Str -> Int } -> List(Data)
filled = |types, type, path, by| Interface.slots(types, type, path).map(|{ name, holds }| match holds {
    Plain(ListOf(item)) => Data.Array(if Syntax.Type.is_plain(item) {
        List.repeat(item, by.people).map_with_index(|_, k| filled(types, item, "${name} ${k.to_str()}", by)).join()
    } else {
        [Data.Array(filled(types, item, by.chosen, by))]
    })
    Plain(Named("Party")) => Ledger.address_data(wallet(name))
    Plain(Named("Owner")) => Ledger.Cred.to_data(Ledger.Cred.Key(key_of(name)))
    Plain(Named("Key")) | Plain(Named("Bytes")) | Policy | AssetName => Data.B(key_of(name))
    Plain(_) => Data.I((by.value)(name))
    Denominator => Data.I(if (by.value)(name).is_zero() { Int.one } else { (by.value)(name) })
    Generator => register("someone", "").g
    Multiple => register("someone", "").u
})

# A state with the numbers of a counterexample. What it holds doesn't matter if they don't tell it.
existing : World, Interface.State, (Syntax.Type, Str -> List(Data)), (Str -> Try(Int, [Untold])), Syntax.Event -> Try(Ledger.Input, Syntax.Error)
existing = |w, s, fill, amount, e| {
    own = Model.variable(s.name)
    identity = Blake2b.hash224("the state".to_utf8())
    fields = in_datum(s).join_map(|f| fill(Syntax.Type.from_str(f.type), "${own}.${f.name}"))
    owner = match s.staking {
        Owner(f) => Ok(Ledger.Cred.Key(key_of("${own}.${f}")))
        _ => Err(NoStake)
    }
    empty = output_of(w, s, identity, fields, owner, Ledger.ada(provision))
    ref = { id: Blake2b.hash256(own.to_utf8()), index: 0 }
    scene = scene_of(w, Ok({ kind: s.name, input: { ref, output: empty } }), Err(Nothing), identity)
    tokens = s.holds.join_map(|h| amount(h.name).map_ok(|n| [(h.asset, n)]) ?? [])
        .concat(s.claim.map_ok(|c| [(c, Int.minus(Int.of(Model.whole_supply), amount("${c}.supply") ?? Int.zero))]) ?? [])
    holding = tokens.fold(empty.value, |v, (asset, n)| {
        (policy, name) = asset_at(scene, asset)
        Ledger.set(v, policy, name, n)
    })
    output = { ..empty, value: holding }
    if unsound(w, s.name, output, e).is_empty() { Ok({ ref, output }) } else { error(e.at, "I can't make up a `${s.name}` that an action can leave.") }
}

# A draft that does what a rule says, with the numbers of a counterexample.
by_rule : Scene, Model.Protocol, Ledger.Input, Rule.Rule, List(Ledger.Input), Hints, (Str -> Int), Syntax.Event -> Try(Draft, Syntax.Error)
by_rule = |scene, protocol, input, r, published, given, value, e| {
    w = scene.world
    kind = protocol.kinds.find_first(|k| k.name == r.kind) ? |_| { at: e.at, message: "There is no state called `${r.kind}`." }
    scope = Interface.scope_for(protocol, r.actions)
    person = |expr| {
        name = Interface.reference(scope, expr)?
        data_at(scene, name).map_ok(address_of).map_err(|_| { at: e.at, message: "I can't find `${name}`." })
    }
    # A promise may break in a part of what a case allows. The amounts of the other actions are zero.
    cases = cases_of(w, r.kind).spend
    (index, case) = case_for(cases, r.actions, if Rule.is_closing(r) { Closes } else { Acts }) ? |_| { at: e.at, message: "I can't build a transaction that uses `${r.name}`." }
    evaluate = |p| Poly.evaluate(Rule.through_finals(kind, r, p), |name| Ok(value(name))) ?? Int.zero
    number = |factor| match factor {
        Ref(name) => Ok(evaluate(Poly.named(name)))
        Final(name) => Ok(evaluate(Poly.named("final ${name}")))
        Total(name) => Ok(value(name))
        Now => Err(Absent)
    }
    after = r.changes.fold(input.output.value, |v, c| Ledger.add(v, worth(scene, c.asset.key, evaluate(c.amount))))
    tag = Ledger.ref_data(input.ref)
    next = match r.next {
        Stays => Ok({ ..input.output, value: after })
        Turns(c) if c.claim.is_err() or c.kind == r.kind => Ok(born(scene, Interface.created(protocol, scope, { ..c, holds: [] })?, number, after, e)?.output)
        Ends(_) | Closes => Err(Gone)
        _ => return error(e.at, "I can't build a transaction that uses `${r.name}`.")
    }
    end = if next.is_ok() { { mints: [], left: after } } else { burnt(scene, r.kind, after) }
    rest = match r.next {
        Ends(Ok(to)) => [fund({ address: person(to)?, value: end.left, datum: Ok(tag), script: Err(NoScript) }).0]
        _ => []
    }
    paid = r.payments.map_with_index(|p, k| (p, k)).map_try(|(p, k)| {
        lines = p.lines.fold(Ledger.ada(provision), |v, l| {
            (policy, name) = asset_at(scene, l.asset.key)
            Ledger.set(v, policy, name, value(Rule.paid(k, l.asset)))
        })
        match p.made {
            Ok(c) => created_beside(scene, r.kind, input.ref, Interface.created(protocol, scope, c)?, number, lines, e)
            Err(_) => Ok({ address: person(p.to)?, value: lines, datum: Ok(tag), script: Err(NoScript) })
        }
    })?.concat(rest)
    everyone = each_paid(scene, if paid.is_empty() { Ok(tag) } else { Err(NoDatum) }, r.actions, |_, _| Ok(value("each paid"))) ? |_| { at: e.at, message: "I can't build what everyone gets." }
    place = |k| "payment ${k.to_str()}"
    numbers = case.redeemer.join_map(|part| match part {
        Number(name) => [(part, name)]
        Moved(name, k) => [(part, Rule.moved(name, k))]
        Paid(k) => [(part, Rule.owed(k))]
        _ => []
    }).map(|(part, name)| (part, Exactly(Data.I(value(name)))))
    outputs = paid.map_with_index(|_, k| (Output(Payment(k)), Position(place(k)))).append((Output(Payment(paid.len())), Position("each")))
    created = r.payments.map_with_index(|p, k| p.made.map_ok(|c| [{ label: "new", kind: c.kind, output: place(k), from: Ok(input.ref) }]) ?? []).join().append({ label: "state", kind: match r.next {
        Turns(c) => c.kind
        _ => r.kind
    }, output: "next state", from: Ok(input.ref) })
    others = paid.map_with_index(|o, k| (place(k), o)).concat(everyone.map(|o| ("each", o)))
    signed = witnesses(scene, { ..blank, others, published, live: created }, Anyone, case)
    beside = match (scene.beside, case_for(cases, [], Guided)) {
        (Ok(b), Ok((guide, _))) => [{ kind: b.kind, input: b.input, next: Err(Gone), case: guide, hints: [(OwnInput, Input(b.input.ref)), (WholeInput, Input(input.ref)), (WholeRedeemer, Turn(input.ref))] }]
        _ => []
    }
    hints = numbers.concat(given).concat(outputs).concat(signed.hints).concat([(OwnInput, Input(input.ref)), (Output(Next), Position("next state"))]).concat(beside.map(|b| (OtherInput, Input(b.input.ref))))
    states = [{ kind: r.kind, input, next, case: index, hints }].concat(beside)
    # One person gives and takes whatever makes the transaction balance.
    found = states.fold([], |v, s| Ledger.add(v, s.input.output.value))
    taken = others.map(|(_, o)| o.value).concat(next.map_ok(|o| [o.value]) ?? []).fold([], Ledger.add)
    minted = end.mints.fold([], |v, m| Ledger.add(v, Ledger.set([], hash_of(w, m.kind), m.name, m.amount)))
    Ok(gain({ ..signed.draft, states, mints: end.mints }, "someone", Ledger.add(Ledger.add(found, Ledger.negate(taken)), minted)))
}

# What a state mints when it is created: claims, and seals if others belong to it.
issued : Scene, Str -> List(List(U8))
issued = |scene, kind| {
    id = id_of(scene, kind)
    [id].concat(if state_of(scene.world, kind).map_ok(|s| s.sealed) ?? Bool.False { [[0].concat(id)] } else { [] })
}

# Mints what a new state holds of its own tokens. `position` is the output where it is.
minting : Scene, Draft, Interface.Created, Ledger.Output, List(Str), Hints, Ledger.Ref, Str, Syntax.Event -> Try(Draft, Syntax.Error)
minting = |scene, draft, c, output, names, chosen, seed, position, e| {
    w = scene.world
    s = state_of(w, c.state) ? |_| { at: e.at, message: "There is no state `${c.state}`." }
    if s.claim.is_err() or scene.live.map_ok(|l| l.kind) == Ok(c.state) {
        return Ok(draft)
    }
    cases = cases_of(w, c.state).mint
    (index, case) = case_for(cases, names, Acts) ? |_| { at: e.at, message: "Nothing creates a `${c.state}` like this." }
    (sealing, _) = case_for(cases, [], Seals) ?? (0, case)
    signed = witnesses(informed(scene, fields_of(w.iface, s, Model.variable(s.name), output)), draft, actors_of(e), case)
    hints = signed.hints.concat(chosen).concat([(SeedInput, Input(seed)), (Output(Next), Position(position))])
    id = id_of(scene, c.state)
    mints = issued(scene, c.state).map(|name| { kind: c.state, name, amount: Int.of(Model.whole_supply), case: if name == id { index } else { sealing }, hints })
    Ok({ ..signed.draft, mints: signed.draft.mints.concat(mints) })
}

# The slots for the fields of a new state, and who decides on its staking.
stored : Scene, Interface.Created, Numbers, Syntax.Event -> Try({ state : Interface.State, fields : List(Data), owner : Try(Ledger.Cred, [NoStake]) }, Syntax.Error)
stored = |scene, c, number, e| {
    broken = { at: e.at, message: "I can't build the new `${c.state}`." }
    state = state_of(scene.world, c.state) ? |_| broken
    fields = c.slots.map_try(|slot| match slot {
        Value(value) => resolve(scene, value)
        Sum(sum) => sum_at(sum, timely(number, e, End)).map_ok(|n| Data.I(n))
    }) ? |_| broken
    owner = match c.stake {
        Credential(name) => Ok(credential(data_at(scene, name) ? |_| broken))
        Inherit => (scene.live ? |_| broken).input.output.address.stake
        Pick => scene.picked
        Default => Err(NoStake)
    }
    Ok({ state, fields, owner })
}

# An output for everyone in the lists that some actions pay. `owed` tells how much one gets, from the scene
# where `each` is them.
each_paid : Scene, Try(Data, [NoDatum]), List(Str), (Scene, Interface.Amount -> Try(Int, [Absent])) -> Try(List(Ledger.Output), [Absent])
each_paid = |scene, datum, names, owed| scene.world.iface.actions.keep_if(|a| names.contains(a.name)).join_map(|a| a.pays_each).map_try(|p| {
    list = scene.known.find_first(|k| k.name == p.each) ? |_| Absent
    (type, items) = match (list.holds, list.data) {
        (Plain(ListOf(item)), Array(found)) => (item, found)
        _ => return Err(Absent)
    }
    items.map_try(|x| {
        one = informed(scene, element(scene.world.iface, type, "each", x))
        (output, _) = fund({ address: address_of(data_at(one, p.to)?), value: worth(one, p.asset, owed(one, p.amount)?), datum, script: Err(NoScript) })
        Ok(output)
    })
}).map_ok(List.join)

# A state that one of a certain kind creates beside it. If its datum doesn't start with something that tells
# it from others, it ends with the input that the state comes from.
created_beside : Scene, Str, Ledger.Ref, Interface.Created, Numbers, Ledger.Value, Syntax.Event -> Try(Ledger.Output, Syntax.Error)
created_beside = |scene, kind, ref, c, number, value, e| {
    { state, fields, owner } = stored(scene, c, number, e)?
    origin = Ledger.ref_data(ref)
    output = output_of(scene.world, state, id_of(scene, kind), if state.head.is_empty() { fields.append(origin) } else { fields }, owner, value)
    Ok(if state.head.is_empty() and fields.is_empty() and state.constructor.is_err() { { ..output, datum: Ok(origin) } } else { output })
}

# The output of a new state that starts from `value`, and what its creator gains.
born : Scene, Interface.Created, Numbers, Ledger.Value, Syntax.Event -> Try({ output : Ledger.Output, gained : Ledger.Value }, Syntax.Error)
born = |scene, c, number, value, e| {
    { state, fields, owner } = stored(scene, c, number, e)?
    holds = moved(scene, c.state, c.holds, number, e)?.value
    # A state that stays of the same kind keeps its identity and the claims it holds.
    continues = scene.live.map_ok(|l| l.kind) == Ok(c.state)
    reserve = if state.claim.is_ok() and !continues {
        issued(scene, c.state).fold([], |v, name| Ledger.add(v, Ledger.token(hash_of(scene.world, c.state), name, Model.whole_supply)))
    } else {
        []
    }
    bare = output_of(scene.world, state, id_of(scene, c.state), fields, owner, Ledger.add(Ledger.add(value, holds), reserve))
    (output, added) = if value.is_empty() { provide(bare, room_for(scene, c.assets)) } else { (bare, []) }
    Ok({ output, gained: Ledger.negate(Ledger.add(holds, added)) })
}

# An action that starts from nothing.
open : World, Draft, Syntax.Use, Str, Syntax.Event -> Try(Draft, Syntax.Error)
open = |w, d, u, name, e| {
    action = action_of(w, name, e.at)?
    if action.on.is_ok() {
        return error(e.at, "Say which state `${name}` acts on, as in `${u.who} ${name}(...) on label`.")
    }
    ref = wallet_ref(w, u.who)
    empty_scene = { ..scene_of(w, Err(Nothing), Err(Nothing), state_id(ref)), picked: picked(u) }
    args = arguments(empty_scene, action, u, e.at)?
    scene = informed(empty_scene, args.known)
    number = numbers_in(scene, args.numbers, args.numbers)
    against = objections(scene, actors_of(e), action, number, e)
    chosen = args.numbers.map(|(x, n)| (Number(x), Exactly(Data.I(n)))).concat(args.hints)
    action.creates.fold_try({ ..d, published: d.published.concat(args.published), objections: d.objections.concat(against) }, |before, c| {
        made = born(scene, c, number, [], e)?
        label = u.label ?? "unnamed"
        once = match state_of(w, c.state) {
            Ok({ claim: Ok(_), called: Ok(_), .. }) => [seed_of(c.state)]
            _ => []
        }
        needed = once.drop_if(|seed| w.spent.contains(seed))
        twice = if needed == once { [] } else { ["there is only one `${c.state}`"] }
        draft = minting(scene, before, c, made.output, [name], chosen, needed.first() ?? ref, label, e)?
        Ok(gain({
            ..draft,
            objections: draft.objections.concat(twice),
            others: draft.others.append((label, made.output)),
            seeds: draft.seeds.concat(needed.map(|seed| (u.who, seed))),
            live: draft.live.append({ label, kind: c.state, output: label, from: Err(Nobody) }),
        }, u.who, made.gained))
    })
}

# ---- transactions ----

purse : Int
purse = Int.of(50000000)

# Orders inputs and outputs, and turns names into positions.
assemble : World, Draft, Syntax.Event -> Try((Ledger.Tx, List(Str)), Syntax.Error)
assemble = |w, d, e| {
    # The price of naming someone who takes no part otherwise.
    present = d.others.map(|(_, o)| o.address).concat(d.gains.map(|(who, _)| wallet(who)))
    absent = Unique.of(d.shown).drop_if(|a| present.contains(a))
    small = Ledger.ada(1000000)
    wallets = d.gains.map_with_index(|(who, own_change), i| {
        change = if i == 0 { absent.fold(own_change, |v, _| Ledger.add(v, Ledger.negate(small))) } else { own_change }
        given = change.map(|(p, tokens)| (p, tokens.keep_if(|(_, n)| n.is_negative()))).drop_if(|(_, tokens)| tokens.is_empty())
        value = Ledger.add(Ledger.negate(given), Ledger.set([], [], [], purse))
        coins = |ref, amount| { ref, output: { address: wallet(who), value: amount, datum: Err(NoDatum), script: Err(NoScript) } }
        others = d.seeds.keep_if(|(x, _)| x == who).map(|(_, ref)| ref)
        {
            who,
            inputs: [coins(others.first() ?? wallet_ref(w, who), value)].concat(others.drop_first(1).map(|ref| coins(ref, small))),
            rest: others.drop_first(1).fold(Ledger.add(value, change), |v, _| Ledger.add(v, small)),
        }
    })
    ordered = Ledger.sorted({ ..Ledger.empty, inputs: d.states.map(|s| s.input).concat(wallets.join_map(|x| x.inputs)) }).inputs
    input_index = |ref| ordered.find_first_index(|i| i.ref == ref) ?? 0
    tagged = |name, o| match d.live.find_first(|l| l.output == name) {
        Ok({ kind, from: Ok(ref), .. }) => match state_of(w, kind).map_ok(|s| (s.constructor, s.head.find_first_index(|h| h == Tag))) {
            Ok((mark, Ok(i))) => { ..o, datum: Ok(data_of_slots(datum_slots(o).update(i, |_| Data.I(Int.of_u64(input_index(ref)))) ?? [], mark)) }
            _ => o
        }
        _ => o
    }
    # A new state comes after what continues the one that creates it.
    named_outputs = d.states.join_map(|s| s.next.map_ok(|o| [(next_of(w, s.input.ref), o)]) ?? [])
        .concat(d.others)
        .concat(wallets.map(|x| ("change ${x.who}", { address: wallet(x.who), value: x.rest, datum: Err(NoDatum), script: Err(NoScript) })))
        .concat(absent.map(|a| ("shown", { address: a, value: small, datum: Err(NoDatum), script: Err(NoScript) })))
        .map(|(name, o)| (name, tagged(name, o)))
    names = named_outputs.map(|(n, _)| n)
    kinds = Unique.of(d.states.map(|s| s.kind).concat(d.mints.map(|m| m.kind)))
    # States that belong to another one share its script.
    references = kinds.fold([], |all, k| if all.any(|x| hash_of(w, x) == hash_of(w, k)) { all } else { all.append(k) }).map(|k| {
        holder = { address: wallet("scripts"), value: Ledger.ada(20000000), datum: Err(NoDatum), script: Ok(code_of(w, k)) }
        { ref: { id: Blake2b.hash256("${k}'s script".to_utf8()), index: 0 }, output: holder }
    })
    read = Ledger.sorted({ ..Ledger.empty, references: references.concat(d.published) }).references
    minted = d.mints.fold([], |v, m| Ledger.add(v, Ledger.set([], hash_of(w, m.kind), m.name, m.amount)))
    window = e.window ?? { from: 0, until: 0 }
    if (d.timed.from or d.timed.until) and e.window.is_err() {
        return error(e.at, "This transaction needs a time, as in `at 1000 to 1100: ...`.")
    }
    signers = Ledger.sorted({ ..Ledger.empty, signers: d.signers }).signers
    draft = {
        ..Ledger.empty,
        inputs: ordered,
        references: read,
        outputs: named_outputs.map(|(_, o)| o),
        mint: minted,
        from: if d.timed.from { Ok(window.from) } else { Err(Unbounded) },
        until: if d.timed.until { Ok(window.until) } else { Err(Unbounded) },
        signers,
        fee: 200000,
    }
    position = |h| Int.of_u64(match h {
        Exactly(_) => 0
        Position(name) => names.find_first_index(|n| n == name) ?? 0
        Input(ref) => input_index(ref)
        # Redeemers for inputs come first, in the order of inputs.
        Turn(ref) => ordered.keep_if(|i| d.states.any(|s| s.input.ref == i.ref)).find_first_index(|i| i.ref == ref) ?? 0
        Published(ref) => read.find_first_index(|i| i.ref == ref) ?? 0
        Shown(address) => named_outputs.find_first_index(|(_, o)| o.address == address) ?? 0
        Signer(key) => signers.find_first_index(|k| k == key) ?? 0
    })
    fill : Interface.Case, Hints -> List(Data)
    fill = |case, hints| {
        found : Interface.Part -> Try(Hint, [NotFound])
        found = |part| hints.find_first(|(p, _)| p == part).map_ok(|(_, h)| h)
        place = |name| found(Output(name)).map_ok(position) ?? Int.zero
        case.redeemer.map(|part| match (part, found(part)) {
            (After(name, before), _) => if found(Output(name)).is_ok() { Data.I(Int.minus(Int.minus(place(name), place(before)), Int.one)) } else { Data.I(Int.zero) }
            (_, Ok(Exactly(x))) => x
            (_, Ok(h)) => Data.I(position(h))
            (_, Err(_)) => Data.I(Int.zero)
        })
    }
    plan = |cases, index, hints| cases.get(index).map_ok(|case| Lower.redeemer(cases.len(), index, fill(case, hints))) ?? Data.I(Int.zero)
    spends = d.states.map(|s| (Ledger.Purpose.Spend(s.input.ref), plan(cases_of(w, s.kind).spend, s.case, s.hints)))
    mints = kinds.keep_if(|k| d.mints.any(|m| m.kind == k)).map(|k| {
        own = d.mints.keep_if(|m| m.kind == k).sort_with(|a, b| Ledger.byte_order(a.name, b.name))
        index = minted.find_first_index(|(p, _)| p == hash_of(w, k)) ?? 0
        plans = own.map(|m| if m.amount.is_negative() { Data.I(Int.zero) } else { plan(cases_of(w, k).mint, m.case, m.hints) })
        (Ledger.Purpose.Mint(hash_of(w, k)), Data.Array([Data.I(Int.of_u64(index))].concat(plans)))
    })
    Ok((Ledger.sorted({ ..draft, redeemers: spends.concat(mints) }), names))
}

next_of : World, Ledger.Ref -> Str
next_of = |w, ref| "next ${w.live.find_first(|l| l.input.ref == ref).map_ok(|l| l.label) ?? ""}"

run : World, Draft, Ledger.Tx, Syntax.Event -> Play.Played
run = |w, d, tx, e| {
    kind_of = |purpose| match purpose {
        Spend(ref) => d.states.find_first(|s| s.input.ref == ref).map_ok(|s| s.kind) ?? ""
        Mint(policy) => w.iface.states.find_first(|s| hash_of(w, s.name) == policy).map_ok(|s| s.name) ?? ""
        Withdraw(_) => ""
    }
    runs = |t| t.redeemers.map(|(purpose, _)| {
        kind = kind_of(purpose)
        code = code_of(w, kind)
        program = Uplc.from_script(code) ?? Uplc.Error
        context = Ledger.context(t, purpose)
        { kind, purpose, code, context, outcome: Cek.run_script(program, context) }
    })
    units = |rs| rs.map(|r| { cpu: r.outcome.cost.cpu, mem: r.outcome.cost.mem })
    fee = Ledger.min_fee(tx, units(runs(tx)))
    # The first person who gains or gives pays the fee out of their change.
    payer = d.gains.first().map_ok(|(who, _)| wallet(who)) ?? wallet("")
    index = tx.outputs.find_last_index(|o| o.address == payer and o.datum.is_err()) ?? 0
    paid = { ..tx, fee, outputs: tx.outputs.update(index, |o| { ..o, value: Ledger.add(o.value, Ledger.ada(0 - fee.to_i128())) }) ?? tx.outputs }
    final = runs(paid)
    { at: e.at, rejected: e.rejected, objections: d.objections, tx: paid, runs: final, well_formed: [], fee, size: Ledger.size(paid, units(final)) }
}
