# Plays a journey: builds each transaction as a wallet would, runs the scripts, adds up the fees.

import Blake2b
import Cek
import Const
import Data
import Expr
import G1
import Gen
import Int
import Kind
import Ledger
import Lower
import Model
import Poly
import Ratio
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

    Played : { at : Syntax.Pos, rejected : Bool, tx : Ledger.Tx, runs : List(Play.Run), well_formed : List(Play.WellFormed), fee : U64, size : U64 }

    ## The slots of the parameters a journey gives.
    params : Syntax.Protocol, Syntax.Journey -> Try(List(Data), Syntax.Error)
    params = |source, journey| source.params.map_try(|p| match journey.givens.find_first(|g| g.name == p.name) {
        Ok(g) => slots(source, p.type, g.value, g.at)
        Err(_) => error(p.at, "The journey doesn't give `${p.name}`.")
    }).map_ok(|given| given.join().concat(seeds(source)))

    play : Syntax.Protocol, Model.Protocol, List(Data), List(Lower.Script), Syntax.Journey -> Try(List(Play.Played), Syntax.Error)
    play = |source, protocol, given, scripts, journey| {
        world = { source, protocol, given, scripts, live: [], spent: [], count: 0 }
        journey.events.fold_try((world, []), |(w, done), e| {
            (next, played) = event(w, e)?
            Ok((next, done.append(played)))
        }).map_ok(|(_, done)| done)
    }

    ## A transaction that uses a rule, with the numbers that a counterexample gives. The rest is made
    ## up: names of people and assets, and how much ada everyone has. What the scripts accept doesn't
    ## depend on what they cost, so these are the first ones.
    example : Syntax.Protocol, Tighten.Checked, Rule.Rule, List((Str, Int)) -> Try(Play.Played, Syntax.Error)
    example = |source, checked, r, numbers| {
        nowhere = { line: 1, col: 1 }
        value = |name| numbers.find_first(|(n, _)| n == name).map_ok(|(_, n)| n) ?? Int.zero
        deals = checked.protocol.deals.keep_if(|d| r.actions.contains(d.action))
        choice = deals.join_map(|d| d.choices).first() ?? "each"
        fill = |type, path| filled(source, type, path, choice, value)
        given = source.params.join_map(|p| fill(p.type, p.name)).concat(seeds(source))
        scripts = Lower.scripts(checked, given, Gen.draft)?
        world = { source, protocol: checked.protocol, given, scripts, live: [], spent: [], count: 0 }
        find_kind = |name| checked.protocol.kinds.find_first(|k| k.name == name).map_err(|_| { at: nowhere, message: "There is no state called `${name}`." })
        kind = find_kind(r.kind)?
        state = existing(world, kind, fill, value)
        beside = match r.side {
            Ok(member) => Ok({ kind: member, input: existing(world, find_kind(member)?, fill, value) })
            Err(_) => Err(Nothing)
        }
        inputs = deals.join_map(|d| d.inputs.drop_if(|p| p.type == Named("Int")).join_map(|p| fill(p.type, "${d.action}.${p.name}").map_with_index(|x, k| ("arg:${p.name}:${k.to_str()}", Const.CData(x)))))
        choices = deals.join_map(|d| d.choices.map(|c| ("hint:${c}", Const.CInt(Int.zero))))
        bare_scene = { world, live: Ok({ kind: kind.name, input: state }), beside, given: inputs.concat(choices).concat(deals.join_map(|d| picks(d, Err(NoStake)))), next_id: [] }
        informed = |earlier| { ..bare_scene, given: bare_scene.given.concat(earlier.map(seen)) }
        published = deals.join_map(|d| d.given).fold([], |earlier, g| earlier.append(match checked.protocol.kinds.find_first(|k| g.type == Named(k.name)) {
            Ok(k) => {
                read = existing(world, k, |type, path| fill(type, "${g.name}.${path.drop_prefix("${Model.variable(k.name)}.")}"), value)
                held = Ledger.set(read.output.value, bytes_at(informed(earlier), g.holder.policy), bytes_at(informed(earlier), g.holder.name), Int.of(Model.whole_supply))
                { name: g.name, input: { ref: { ..read.ref, index: 1 }, output: { ..read.output, value: held } } }
            }
            Err(_) => publish(informed(earlier), g.name, g.holder, fill(g.type, g.name))
        }))
        scene = informed(published)
        window = { from: value("now.from").to_u64() ?? 0, until: value("now.until").to_u64() ?? 0 }
        e = { at: nowhere, window: Ok(window), rejected: Bool.False, uses: [] }
        draft = by_rule(scene, kind, state, r, published, value, e)?
        live = [{ label: "state", kind: kind.name, input: state }].concat(match beside {
            Ok(b) => [{ label: "other", kind: b.kind, input: b.input }]
            Err(_) => []
        })
        (tx, _) = assemble({ ..world, live }, draft, e)?
        Ok(run({ ..world, live }, draft, tx, e))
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
    source : Syntax.Protocol,
    protocol : Model.Protocol,
    given : List(Data),
    scripts : List(Lower.Script),
    live : List({ label : Str, kind : Str, input : Ledger.Input }),
    spent : List(Ledger.Ref),
    # Transactions so far, which makes references differ.
    count : U64,
}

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
register : Str, Str -> List(Data)
register = |name, which| {
    base = G1.times(G1.generator, Int.from_bytes(Blake2b.hash256("${name} ${which}".to_utf8())))
    [base, G1.times(base, secret_of(name))].map(|point| Data.B(G1.compress(point)))
}

asset_of : Str -> (List(U8), List(U8))
asset_of = |name| if name == "ada" { ([], []) } else { (key_of("${name}'s policy"), name.to_utf8()) }

# Stores a literal the way a datum stores a value of the given type.
slots : Syntax.Protocol, Syntax.Type, Syntax.Literal, Syntax.Pos -> Try(List(Data), Syntax.Error)
slots = |source, type, value, at| {
    asset = |name| {
        (policy, token) = asset_of(name)
        [Data.B(policy), Data.B(token)]
    }
    match (type, value) {
        (ListOf(item), Many(items)) => {
            all = items.map_try(|x| slots(source, item, x, at).map_ok(|s| match s {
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
        (Named("Stealth"), Called(who, [])) => Ok(register(who, Str.inspect(at)))
        (Named("Asset"), Called(name, [])) => Ok(asset(name))
        (Named("Money"), Worth(n, _, name)) => Ok(asset(name).append(Data.I(n)))
        (Named("Price"), Worth(n, d, name)) => Ok(asset(name).append(Data.I(n)).append(Data.I(d)))
        (Named(record), Called(name, args)) if record == name => {
            fields = source.types.find_first(|t| t.name == name).map_ok(|t| t.fields) ?? []
            if fields.len() != args.len() {
                return error(at, "`${name}` has ${fields.len().to_str()} fields.")
            }
            List.map2(fields, args, |f, x| (f, x)).map_try(|(f, x)| slots(source, f.type, x, at)).map_ok(List.join)
        }
        _ => error(at, "This value doesn't have the expected type.")
    }
}

# ---- numbers ----

# A state as the transaction finds it, with the one that ends beside it, and the choices and
# arguments given to the actions.
Scene : { world : World, live : Try({ kind : Str, input : Ledger.Input }, [Nothing]), beside : Try({ kind : Str, input : Ledger.Input }, [Nothing]), given : List((Str, Const)), next_id : List(U8) }

data_list : List(Data) -> Const
data_list = |items| Const.CList(Kind.KData, items.map(|d| Const.CData(d)))

datum_slots : Ledger.Output -> List(Data)
datum_slots = |o| match o.datum {
    Ok(Array(items)) | Ok(Constr(_, items)) => items
    _ => []
}

find_script : World, Str -> Try(Lower.Script, [Missing])
find_script = |w, kind| w.scripts.find_first(|s| s.kind.name == kind).map_err(|_| Missing)

lookup : Scene, Str -> Try(Const, [Absent])
lookup = |scene, name| {
    after = |prefix| name.drop_prefix(prefix)
    (state, part) = match name.split_last(".") {
        Ok({ before, after: last }) => (before, last)
        Err(_) => (name, "")
    }
    named = |found| match found {
        Ok(l) if Model.variable(l.kind) == state => Ok(l.input.output)
        _ => Err(Absent)
    }
    if name.starts_with("param:") {
        slot = scene.world.given.get(U64.from_str(after("param:")) ?? 0) ? |_| Absent
        Ok(Const.CData(slot))
    } else if name.starts_with("hash:") {
        s = find_script(scene.world, after("hash:")) ? |_| Absent
        Ok(Const.CBytes(s.hash))
    } else if name.starts_with("script:") {
        s = find_script(scene.world, after("script:")) ? |_| Absent
        Ok(Const.CData(Ledger.Cred.to_data(Ledger.Cred.Script(s.hash))))
    } else if name.starts_with("hint:") or name.starts_with("arg:") or name.starts_with("fact:") or name == "item" {
        (_, given) = scene.given.find_first(|(n, _)| n == name) ? |_| Absent
        Ok(given)
    } else {
        output = match named(scene.live) {
            Ok(o) => o
            Err(_) => match named(scene.beside) {
                Ok(o) => o
                Err(_) => return if part == "id" { Ok(Const.CBytes(scene.next_id)) } else { Err(Absent) }
            }
        }
        match part {
            "staking" => Ok(Const.CData(Ledger.stake_data(output.address.stake)))
            "slots" => Ok(data_list(datum_slots(output)))
            "value" => Ok(Const.CValue(output.value))
            "id" => match datum_slots(output).first() {
                Ok(B(id)) => Ok(Const.CBytes(id))
                _ => Err(Absent)
            }
            _ => Err(Absent)
        }
    }
}

data_at : Scene, Expr -> Try(Data, [Absent])
data_at = |scene, e| match Expr.compute(e, |name| lookup(scene, name))? {
    CData(d) => Ok(d)
    _ => Err(Absent)
}

bytes_at : Scene, Expr -> List(U8)
bytes_at = |scene, e| match Expr.compute(e, |name| lookup(scene, name)) {
    Ok(CBytes(b)) => b
    _ => []
}

number_at : Scene, List(Model.Read), List((Str, Int)), Str -> Try(Int, [Absent])
number_at = |scene, reads, known, name| match known.find_first(|(n, _)| n == name) {
    Ok((_, n)) => Ok(n)
    # An action that is absent contributes nothing.
    Err(_) if name.starts_with("total ") => Ok(Int.zero)
    Err(_) => {
        r = reads.find_first(|x| x.name == name) ? |_| Absent
        match Expr.compute(r.expr, |n| lookup(scene, n))? {
            CInt(n) => Ok(n)
            _ => Err(Absent)
        }
    }
}

round : Ratio, Model.Rounding, (Str -> Try(Int, [Absent])) -> Try(Int, [Absent])
round = |r, way, number| {
    num = Poly.evaluate(r.num, number)?
    den = Poly.evaluate(r.den, number)?
    up = if way == Up { Int.minus(den, Int.one) } else { Int.zero }
    # Scripts refuse every amount where a divisor is not positive.
    Ok(Int.div_mod(Int.plus(num, up), den).map_ok(|(q, _)| q) ?? Int.zero)
}

# ---- drafts ----

# A transaction under construction. Positions are only known once all inputs are.
Draft : {
    # A state's input, with the output that continues it.
    states : List({ kind : Str, input : Ledger.Input, next : Try(Ledger.Output, [Gone]), case : U64, hints : List((Str, Hint)) }),
    others : List((Str, Ledger.Output)),
    mints : List({ kind : Str, name : List(U8), amount : Int, case : U64, hints : List((Str, Hint)) }),
    # What someone spends instead of their other coins.
    seeds : List((Str, Ledger.Ref)),
    # What each person gains, negative for what they give.
    gains : List((Str, Ledger.Value)),
    signers : List(List(U8)),
    published : List(Ledger.Input),
    # Those who must be paid something, because a new state names them.
    shown : List(Ledger.Address),
    timed : { from : Bool, until : Bool },
    # The states among the outputs, and the input that each comes from, if it is a state.
    live : List({ label : Str, kind : Str, output : Str, from : Try(Ledger.Ref, [Nobody]) }),
}

# `Position` of an output of the draft, by name, or of an input, or of the reference input that publishes a
# fact, or of the redeemer for an input. `Shown` is any output for someone.
Hint : [Exactly(Data), Position(Str), Input(Ledger.Ref), Published(Ledger.Ref), Turn(Ledger.Ref), Signer(List(U8)), Shown(Ledger.Address)]

gain : Draft, Str, Ledger.Value -> Draft
gain = |d, who, value| match d.gains.find_first_index(|(w, _)| w == who) {
    Ok(i) => { ..d, gains: d.gains.update(i, |(w, v)| (w, Ledger.add(v, value))) ?? [] }
    Err(_) => { ..d, gains: d.gains.append((who, value)) }
}

sign : Draft, List(U8) -> Draft
sign = |d, key| if d.signers.contains(key) { d } else { { ..d, signers: d.signers.append(key) } }

wallet_ref : World, Str -> Ledger.Ref
wallet_ref = |w, who| { id: Blake2b.hash256("${who}'s coins ${w.count.to_str()}".to_utf8()), index: 0 }

# The output that whoever creates the only state of a kind has to spend.
seed_of : Str -> Ledger.Ref
seed_of = |kind| { id: Blake2b.hash256("the seed of ${kind}".to_utf8()), index: 0 }

seeds : Syntax.Protocol -> List(Data)
seeds = |source| source.claims.keep_if(|c| c.called.is_ok()).map(|c| Ledger.ref_data(seed_of(c.of)))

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
room_for : Scene, List(Model.Asset) -> I128
room_for = |scene, assets| if assets.any(|a| bytes_at(scene, a.policy).is_empty()) { 0 } else { provision }

event : World, Syntax.Event -> Try((World, Play.Played), Syntax.Error)
event = |w, e| {
    blank = { states: [], others: [], mints: [], seeds: [], gains: [], signers: [], published: [], shown: [], timed: { from: Bool.False, until: Bool.False }, live: [] }
    # Uses of the same state share its input.
    groups = e.uses.fold([], |found, u| match (u.on, found.find_first_index(|g| g.on == u.on)) {
        (Ok(_), Ok(i)) => found.update(i, |g| { ..g, uses: g.uses.append(u) }) ?? found
        _ => found.append({ on: u.on, uses: [u] })
    })
    var $w = w
    draft = groups.fold_try(blank, |d, g| match g.on {
        Ok(label) => {
            live = w.live.find_first(|l| l.label == label) ? |_| { at: e.at, message: "There is no state labelled `${label}`." }
            spend(w, d, live, g.uses, e)
        }
        Err(_) => g.uses.fold_try(d, |acc, u| match u.what {
            Creates(kind, holding) => create(w, acc, u, kind, holding, e.at)
            Does(action) => open(w, acc, u, action, e)
        })
    })?
    $w = { ..w, count: w.count + 1 }
    (tx, outputs) = assemble(w, draft, e)?
    index_of = |l| outputs.find_first_index(|n| n == l.output) ?? 0
    bare = run(w, draft, tx, e)
    well_formed = draft.live.join_map(|l| match (find_script(w, l.kind).map_ok(|s| s.well_formed), bare.tx.outputs.get(index_of(l))) {
        (Ok(Ok(code)), Ok(output)) => [Play.well_formed(l.kind, code, Ledger.output_data(output))]
        _ => []
    })
    played = { ..bare, well_formed }
    if e.rejected or !Play.accepted(played) {
        return Ok((w, played))
    }
    id = Ledger.id(played.tx)
    born = draft.live.map(|l| {
        index = index_of(l)
        blank_output = { address: wallet(""), value: [], datum: Err(NoDatum), script: Err(NoScript) }
        { label: l.label, kind: l.kind, input: { ref: { id, index }, output: played.tx.outputs.get(index) ?? blank_output } }
    })
    spent = draft.states.map(|s| s.input.ref)
    kept = $w.live.drop_if(|l| spent.contains(l.input.ref))
    Ok(({ ..$w, live: kept.concat(born), spent: w.spent.concat(played.tx.inputs.map(|i| i.ref)) }, played))
}

# A state that nobody's script has to approve.
create : World, Draft, Syntax.Use, Str, List(Syntax.Literal), Syntax.Pos -> Try(Draft, Syntax.Error)
create = |w, d, u, variable, holding, at| {
    s = w.scripts.find_first(|x| Model.variable(x.kind.name) == variable) ? |_| { at, message: "There is no state called `${variable}`." }
    if s.kind.fields.len() != u.args.len() {
        return error(at, "`${s.kind.name}` has ${s.kind.fields.len().to_str()} fields.")
    }
    parts = List.map2(s.kind.fields, u.args, |f, x| (f, x)).map_try(|(f, x)| slots(w.source, f.type, x, at).map_ok(|stored| (f.name, stored)))?
    all = parts.drop_if(|(name, _)| Ok(name) == s.kind.owner).join_map(|(_, stored)| stored)
    owner = match parts.find_first(|(name, _)| Ok(name) == s.kind.owner) {
        Ok((_, [Constr(_, [B(h)])])) => Ok(Ledger.Cred.Key(h))
        _ => picked(u)
    }
    if u.staked.is_ok() and s.kind.stake != Model.staking_of(variable) {
        return error(at, "A `${variable}` is not `staked by anyone`, so nobody can be picked.")
    }
    value = holding.fold([], |v, h| match h {
        Worth(n, _, name) => {
            (policy, token) = asset_of(name)
            Ledger.add(v, Ledger.set([], policy, token, n))
        }
        _ => v
    })
    bare = { address: { pay: Ledger.Cred.Script(s.hash), stake: owner }, value, datum: Ok(datum_with(s.kind.head, [], all, s.kind.mark)), script: Err(NoScript) }
    scene = { world: w, live: Ok({ kind: s.kind.name, input: { ref: wallet_ref(w, u.who), output: bare } }), beside: Err(Nothing), given: [], next_id: [] }
    (output, _) = provide({ ..bare, address: { ..bare.address, stake: stake_at(scene, s.kind.stake) } }, room_for(scene, s.kind.holds.map(|h| h.asset)))
    name = u.label ?? "unnamed"
    Ok(gain({
        ..d,
        others: d.others.append((name, output)),
        live: d.live.append({ label: name, kind: s.kind.name, output: name, from: Err(Nobody) }),
    }, u.who, Ledger.negate(output.value)))
}

# Whose staking the creator of a state picks: nobody's, unless the journey says so.
picked : Syntax.Use -> Try(Ledger.Cred, [NoStake])
picked = |u| match u.staked {
    Ok(who) => wallet(who).stake
    Err(_) => Err(NoStake)
}

# What an action needs to know for the new states whose staking whoever acts picks.
picks : Model.Deal, Try(Ledger.Cred, [NoStake]) -> List((Str, Const))
picks = |deal, stake| deal.creates.concat(deal.payments.join_map(|p| p.made.map_ok(|c| [c]) ?? [])).join_map(|c| match c.stake {
    Free(name) => [(name, Const.CData(Ledger.stake_data(stake)))]
    _ => []
})

stake_at : Scene, Expr -> Try(Ledger.Cred, [NoStake])
stake_at = |scene, e| match data_at(scene, e) {
    Ok(Constr(0, [Constr(0, [Constr(tag, [B(h)])])])) => Ok(if tag == 0 { Ledger.Cred.Key(h) } else { Ledger.Cred.Script(h) })
    _ => Err(NoStake)
}

address_of : Data -> Ledger.Address
address_of = |d| {
    cred = |x| match x {
        Constr(0, [B(h)]) => Ledger.Cred.Key(h)
        Constr(_, [B(h)]) => Ledger.Cred.Script(h)
        _ => Ledger.Cred.Key([])
    }
    match d {
        Constr(_, [pay, Constr(0, [Constr(0, [stake])])]) => { pay: cred(pay), stake: Ok(cred(stake)) }
        Constr(_, [pay, _]) => { pay: cred(pay), stake: Err(NoStake) }
        _ => wallet("nobody")
    }
}

# What an action was given: amounts under the names its flows use, the rest as the script reads it.
Arguments : { numbers : List((Str, Int)), given : List((Str, Const)), published : List(Published) }

# A fact, and the reference input that states it.
Published : { name : Str, input : Ledger.Input }

publish : Scene, Str, Model.Asset, List(Data) -> Published
publish = |scene, name, holder, fields| {
    value = Ledger.set(Ledger.ada(provision), bytes_at(scene, holder.policy), bytes_at(scene, holder.name), Int.one)
    output = { address: wallet(name), value, datum: Ok(Data.Array(fields)), script: Err(NoScript) }
    { name, input: { ref: { id: Blake2b.hash256("${name} ${scene.world.count.to_str()}".to_utf8()), index: 0 }, output } }
}

# A published fact as scripts read it.
seen : Published -> (Str, Const)
seen = |p| match Ledger.output_data(p.input.output) {
    Constr(_, parts) => ("fact:${p.name}", data_list(parts))
    _ => ("fact:${p.name}", data_list([]))
}

arguments : Scene, Model.Deal, Syntax.Use, Syntax.Pos -> Try(Arguments, Syntax.Error)
arguments = |scene, deal, u, at| {
    w = scene.world
    if u.args.len() != deal.inputs.len() + deal.choices.len() {
        return error(at, "`${deal.action}` takes ${(deal.inputs.len() + deal.choices.len()).to_str()} arguments.")
    }
    start = { numbers: [], given: picks(deal, picked(u)), published: [] }
    if u.staked.is_ok() and start.given.is_empty() {
        return error(at, "`${deal.action}` creates no state that is `staked by anyone`, so nobody can be picked.")
    }
    inputs = List.map2(deal.inputs, u.args, |i, x| (i, x)).fold_try(start, |acc, (input, x)| match (input.type, x) {
        (Named("Int"), Count(n)) => Ok({ ..acc, numbers: acc.numbers.append(("${deal.action}.${input.name}", n)) })
        _ => {
            parts = slots(w.source, input.type, x, at)?
            Ok({ ..acc, given: acc.given.concat(parts.map_with_index(|d, k| ("arg:${input.name}:${k.to_str()}", Const.CData(d)))) })
        }
    })?
    choices = List.map2(deal.choices, u.args.drop_first(deal.inputs.len()), |c, x| match x {
        Count(n) => ("hint:${c}", Const.CInt(n))
        _ => ("hint:${c}", Const.CInt(Int.zero))
    })
    if u.facts.len() != deal.given.len() {
        return error(at, "`${deal.action}` relies on ${deal.given.len().to_str()} facts.")
    }
    published = List.map2(deal.given, u.facts, |g, x| (g, x)).fold_try([], |earlier, (g, x)| {
        informed = { ..scene, given: scene.given.concat(earlier.map(seen)) }
        match x {
            Called(label, []) if w.protocol.kinds.any(|k| g.type == Named(k.name)) => {
                read = w.live.find_first(|l| l.label == label) ? |_| { at, message: "There is no state labelled `${label}`." }
                Ok(earlier.append({ name: g.name, input: read.input }))
            }
            _ => Ok(earlier.append(publish(informed, g.name, g.holder, slots(w.source, g.type, x, at)?)))
        }
    })?
    Ok({ ..inputs, given: inputs.given.concat(choices).concat(published.map(seen)), published })
}

# What was given to an action, as the redeemer writes it.
exact : List((Str, Const)) -> List((Str, Hint))
exact = |given| given.map(|(name, part)| {
    plain = name.drop_prefix("hint:")
    match part {
        CInt(n) => (plain, Exactly(Data.I(n)))
        CData(x) => (plain, Exactly(x))
        _ => (plain, Exactly(Data.B([])))
    }
})

sources : List(Published) -> List((Str, Hint))
sources = |published| published.map(|p| ("ref:${p.name}", Published(p.input.ref)))

add_number : List((Str, Int)), Str, Int -> List((Str, Int))
add_number = |all, name, n| match all.find_first_index(|(x, _)| x == name) {
    Ok(i) => all.update(i, |(x, m)| (x, Int.plus(m, n))) ?? all
    Err(_) => all.append((name, n))
}

# The value of moves into and out of a state, and the rounded amounts by name.
moved : Scene, Str, List(Model.Move), (Str -> Try(Int, [Absent])), Syntax.Event -> Try({ value : Ledger.Value, rounded : List((Str, Int)) }, Syntax.Error)
moved = |scene, action, moves, number, e| {
    var $value = []
    var $rounded = []
    var $i = 0.U64
    for m in moves {
        n = due(m.amount, m.round, m.into, number, e) ? |_| { at: e.at, message: "I can't compute an amount of `${action}`." }
        signed = if m.into { n } else { n.negate() }
        $value = Ledger.add($value, Ledger.set([], bytes_at(scene, m.asset.policy), bytes_at(scene, m.asset.name), signed))
        $rounded = $rounded.append((Rule.moved(action, $i), n))
        $i = $i + 1
    }
    Ok({ value: $value, rounded: $rounded })
}

# An amount at one end of the interval in which a transaction is valid.
timely : (Str -> Try(Int, [Absent])), Syntax.Event, [Start, End] -> (Str -> Try(Int, [Absent]))
timely = |number, e, side| |name| match e.window {
    Ok(window) if name == "now" => Ok(Int.of_u64(if side == End { window.until } else { window.from }))
    _ => number(name)
}

# Time counts against whoever submits: they owe the most that is due in the interval, and are owed
# the least.
due : Ratio, Model.Rounding, Bool, (Str -> Try(Int, [Absent])), Syntax.Event -> Try(Int, [Absent])
due = |amount, way, owes, number, e| {
    start = round(amount, way, timely(number, e, Start))?
    end = round(amount, way, timely(number, e, End))?
    Ok(if Int.is_lt(start, end) == owes { end } else { start })
}

# Who can approve. A counterexample says what a rule allows, whoever has to approve it.
Actors : [Anyone, Only(List(Str))]

# All that act in a transaction sign it.
actors_of : Syntax.Event -> Actors
actors_of = |e| Only(e.uses.join_map(|u| [u.who].concat(u.others)))

# Signatures, address witnesses and interval bounds required by a spending or minting rule.
witnesses : Scene, Draft, Actors, List(Model.Fact) -> { draft : Draft, hints : List((Str, Hint)) }
witnesses = |scene, d, actors, facts| facts.map_with_index(|f, i| (f, i.to_str())).fold({ draft: d, hints: [] }, |acc, (f, i)| match f {
    AtLeastZero(p) | IsZero(p) => {
        t = acc.draft.timed
        timed = { from: t.from or Poly.mentions(p, "now.from"), until: t.until or Poly.mentions(p, "now.until") }
        { ..acc, draft: { ..acc.draft, timed } }
    }
    Approved(a) => approve(scene, acc, actors, a, "sign:${i}")
    Real(e, Address) => {
        someone = address_of(data_at(scene, e) ?? Data.B([]))
        { draft: { ..acc.draft, shown: acc.draft.shown.append(someone) }, hints: acc.hints.append(("paid:${i}", Shown(someone))) }
    }
    _ => acc
})

# The key whose signature is an approval, if someone who acts has it.
signer : Scene, Actors, Model.Approval -> Try(List(U8), [Absent])
signer = |scene, actors, a| {
    key = match a {
        Signature(e) => data_at(scene, e)?
        Credential(e) => match data_at(scene, e)? {
            Constr(0, [h]) => h
            _ => return Err(Absent)
        }
        _ => return Err(Absent)
    }
    match (key, actors) {
        (B(h), Anyone) => Ok(h)
        (B(h), Only(people)) if people.any(|who| key_of(who) == h) => Ok(h)
        _ => Err(Absent)
    }
}

approve : Scene, { draft : Draft, hints : List((Str, Hint)) }, Actors, Model.Approval, Str -> { draft : Draft, hints : List((Str, Hint)) }
approve = |scene, acc, actors, a, name| {
    match a {
        Signature(_) | Credential(_) => match signer(scene, actors, a) {
            Ok(h) => { draft: sign(acc.draft, h), hints: acc.hints.append((name, Signer(h))) }
            _ => acc
        }
        Secret(g, u) => {
            (base, public) = (bytes_at(scene, Expr.as_bytes(g)), bytes_at(scene, Expr.as_bytes(u)))
            point = G1.uncompress(base) ?? G1.generator
            knows = |who| G1.compress(G1.times(point, secret_of(who))) == public
            people = match actors {
                Anyone => ["someone"]
                Only(all) => all
            }
            who = people.find_first(knows) ?? (people.first() ?? "")
            # A key that nothing else uses signs, so the signature doesn't tell who it is.
            once = key_of("${who}'s key ${scene.world.count.to_str()}")
            nonce = Int.from_bytes(Blake2b.hash256("${who} ${Str.inspect(base)} ${Str.inspect(once)}".to_utf8()))
            challenge = Int.from_bytes(Blake2b.hash224(base.concat(G1.compress(G1.times(point, nonce))).concat(public).concat(once)))
            (_, answer) = Int.div_mod(Int.minus(nonce, Int.times(challenge, secret_of(who))), G1.order) ?? (Int.zero, Int.zero)
            proof = [("${name}:challenge", Exactly(Data.I(challenge))), ("${name}:answer", Exactly(Data.I(answer)))]
            { draft: sign(acc.draft, once), hints: acc.hints.append((name, Signer(once))).concat(proof) }
        }
        # The first members of a group who can sign act for it.
        OutOf(n, list, group) => {
            members = match Expr.compute(list, |x| lookup(scene, x)) {
                Ok(CList(_, items)) => items
                _ => []
            }
            member = |i| Model.Approval.member(Expr.Item(list, i), group)
            able = members.map_with_index(|_, i| i).keep_if(|i| signer(scene, actors, member(i)).is_ok())
            able.take_first(n).map_with_index(|i, k| (i, k.to_str())).fold(acc, |before, (i, k)| {
                one = approve(scene, before, actors, member(i), "${name}:${k}")
                { ..one, hints: one.hints.append(("${name}:who:${k}", Exactly(Data.I(Int.of_u64(i))))) }
            })
        }
    }
}

spend : World, Draft, { label : Str, kind : Str, input : Ledger.Input }, List(Syntax.Use), Syntax.Event -> Try(Draft, Syntax.Error)
spend = |w, d, live, uses, e| {
    script = find_script(w, live.kind) ? |_| { at: e.at, message: "There is no script for `${live.kind}`." }
    names = uses.map(|u| match u.what {
        Does(a) => a
        Creates(_, _) => ""
    })
    fits = |c| names.all(|n| c.rule.actions.contains(n))
    index = script.spends.find_first_index(fits) ? |_| { at: e.at, message: "`${names->Str.join_with("` and `")}` can't happen together on `${live.label}`." }
    case = script.spends.get(index) ? |_| { at: e.at, message: "no case" }
    seed_id = state_id(live.input.ref)
    other : Try({ label : Str, kind : Str, input : Ledger.Input }, [Nothing])
    other = match uses.first().map_ok(|u| u.beside) {
        Ok(Ok(label)) => Ok(w.live.find_first(|l| l.label == label) ? |_| { at: e.at, message: "There is no state labelled `${label}`." })
        _ => Err(Nothing)
    }
    beside = other.map_ok(|l| { kind: l.kind, input: l.input })
    base = { world: w, live: Ok({ kind: live.kind, input: live.input }), beside, given: [], next_id: seed_id }
    planned = uses.map_try(|u| {
        action = match u.what {
            Does(a) => a
            Creates(a, _) => a
        }
        deal = w.protocol.deals.find_first(|x| x.action == action) ? |_| { at: e.at, message: "There is no action `${action}`." }
        args = arguments(base, deal, u, e.at)?
        Ok({ u, deal, args })
    })?
    scene = { ..base, given: planned.join_map(|p| p.args.given) }
    totals = planned.join_map(|p| p.args.numbers).fold([], |all, (name, n)| add_number(add_number(all, name, n), "total ${name}", n))
    reads = planned.join_map(|p| p.deal.reads).concat(w.protocol.param_reads)
    var $value = live.input.output.value
    var $d = { ..d, published: d.published.concat(planned.join_map(|p| p.args.published.map(|x| x.input))) }
    var $amounts = totals
    var $payments = []
    for p in planned {
        number = |name| number_at(scene, reads, p.args.numbers.concat(totals), name)
        m = moved(scene, p.deal.action, p.deal.moves, number, e)?
        $value = Ledger.add($value, m.value)
        $d = gain($d, p.u.who, Ledger.negate(m.value))
        $amounts = m.rounded.fold($amounts, |all, (name, n)| add_number(all, name, n))
        var $j = 0.U64
        for q in p.deal.payments {
            n = due(q.amount, q.round, Bool.True, number, e) ? |_| { at: e.at, message: "I can't compute a payment of `${p.deal.action}`." }
            $amounts = add_number($amounts, Rule.owed($j), n)
            $j = $j + 1
            to = data_at(scene, q.to) ?? Data.B([])
            made : Try({ kind : Str, datum : Data, room : I128 }, [Nothing])
            made = match q.made {
                Ok(c) => {
                    Ok({ kind: c.kind, datum: datum_beside(scene, live.kind, live.input.ref, c, number, e)?, room: room_for(scene, c.assets.map(|a| a.asset)) })
                }
                Err(_) => Err(Nothing)
            }
            value = Ledger.set([], bytes_at(scene, q.asset.policy), bytes_at(scene, q.asset.name), n)
            $payments = match $payments.find_first_index(|x| x.whom == q.to and x.made == made and (made.is_ok() or x.asset == q.asset.key)) {
                Ok(i) => $payments.update(i, |x| { ..x, value: Ledger.add(x.value, value) }) ?? $payments
                Err(_) => $payments.append({ whom: q.to, asset: q.asset.key, to, value, made })
            }
        }
    }
    first_deal = planned.first() ? |_| { at: e.at, message: "nothing happens" }
    payer = uses.first().map_ok(|u| u.who) ?? ""
    # A new name is for the state that an action creates, or else for the one it leads to.
    new_label = uses.first().map_ok(|u| u.label) ?? Err(NoLabel)
    creates = $payments.any(|p| p.made.is_ok())
    tag = Ok(Ledger.ref_data(live.input.ref))
    chosen = $amounts.map(|(name, n)| (name, Exactly(Data.I(n)))).concat(exact(scene.given)).concat(planned.join_map(|p| sources(p.args.published)))
    var $hints = chosen
    var $k = 0.U64
    pay = |draft, k, to, value, datum, room| {
        (output, _) = provide({ address: address_of(to), value, datum, script: Err(NoScript) }, room)
        name = "pay:${k.to_str()} ${live.label}"
        { draft: { ..draft, others: draft.others.append((name, output)) }, hint: ("pay:${k.to_str()}", Position(name)), output }
    }
    for p in $payments {
        (datum, room) = match p.made {
            Ok(m) => (Ok(m.datum), m.room)
            Err(_) => (tag, 0)
        }
        paid = pay($d, $k, p.to, p.value, datum, room)
        $d = gain(paid.draft, payer, Ledger.negate(paid.output.value))
        match p.made {
            Ok(m) => {
                name = "pay:${$k.to_str()} ${live.label}"
                $d = { ..$d, live: $d.live.append({ label: new_label ?? "unnamed", kind: m.kind, output: name, from: Ok(live.input.ref) }) }
            }
            Err(_) => {}
        }
        $hints = $hints.append(paid.hint)
        $k = $k + 1
    }
    signed = witnesses(scene, $d, actors_of(e), case.rule.facts)
    $d = signed.draft
    $hints = $hints.concat(signed.hints)
    stays = |output| {
        next_label = if creates { live.label } else { new_label ?? live.label }
        { output, next_label }
    }
    keep = |draft, next, case_index, hints| {
        ..draft,
        states: draft.states.append({ kind: live.kind, input: live.input, next, case: case_index, hints }),
    }
    match other {
        Ok(l) => {
            guide = script.spends.find_first_index(|c| c.rule.name == Lower.guided) ?? 0
            hints = [("own", Input(l.input.ref)), ("whole", Input(live.input.ref)), ("turn", Turn(live.input.ref))]
            $d = gain({ ..$d, states: $d.states.append({ kind: l.kind, input: l.input, next: Err(Gone), case: guide, hints }) }, payer, l.input.output.value)
            $hints = $hints.append(("side", Input(l.input.ref)))
        }
        Err(_) => {}
    }
    # Everyone in a list comes after all other payments.
    ends_for_someone = match first_deal.deal.next {
        End(Ok(_)) => Bool.True
        _ => Bool.False
    }
    first_each = if ends_for_someone { $k + 1 } else { $k }
    everyone = each_paid(scene, if first_each == 0 { tag } else { Err(NoDatum) }, case.rule.facts, |one, each_reads, owed| {
        round(owed, Up, |name| number_at(one, reads.concat(each_reads), totals, name))
    }) ? |_| { at: e.at, message: "I can't compute what everyone gets." }
    to_each = |draft| everyone.fold(draft, |acc, output| {
        gain({ ..acc, others: acc.others.append(("each ${live.label}", output)) }, payer, Ledger.negate(output.value))
    })
    if !ends_for_someone {
        $d = to_each($d)
    }
    next_name = "next ${live.label}"
    all_hints = $hints.concat([("own", Input(live.input.ref)), ("next", Position(next_name))]).append(("pay:${first_each.to_str()}", Position("each ${live.label}")))
    # A state that ends takes the claims it still holds with it.
    id = bytes_at(scene, script.kind.id)
    unissued = if script.kind.claim.is_ok() { Ledger.amount($value, script.hash, id) } else { Int.zero }
    unclaimed = Ledger.set($value, script.hash, id, Int.zero)
    seal = script.kind.seal.map_ok(|a| bytes_at(scene, a.name)) ?? []
    seals = if seal.is_empty() { Int.zero } else { Ledger.amount($value, script.hash, seal) }
    left = if seals.is_zero() { unclaimed } else { Ledger.set(unclaimed, script.hash, seal, Int.zero) }
    burnt_seals = if seals.is_zero() { [] } else { [{ kind: live.kind, name: seal, amount: seals.negate(), case: 0, hints: [] }] }
    match first_deal.deal.next {
        End(_) if !unissued.is_zero() => {
            $d = { ..$d, mints: $d.mints.append({ kind: live.kind, name: id, amount: unissued.negate(), case: 0, hints: [] }).concat(burnt_seals) }
        }
        _ => {}
    }
    match first_deal.deal.next {
        Stay => {
            nothing_left = script.kind.holds.all(|h| Ledger.amount(left, bytes_at(scene, h.asset.policy), bytes_at(scene, h.asset.name)).is_zero())
            all_back = nothing_left and unissued == Int.of(Model.whole_supply)
            closing = script.spends.find_first_index(|c| fits(c) and c.rule.name.starts_with("last "))
            match closing {
                Ok(last) if all_back => {
                    burnt = { kind: live.kind, name: id, amount: Int.of(0 - Model.whole_supply), case: 0, hints: [] }
                    Ok(gain({ ..keep($d, Err(Gone), last, all_hints), mints: $d.mints.append(burnt).concat(burnt_seals) }, payer, left))
                }
                _ => {
                    next = stays({ ..live.input.output, value: $value })
                    kept = keep($d, Ok(next.output), index, all_hints)
                    Ok({ ..kept, live: kept.live.append({ label: next.next_label, kind: live.kind, output: next_name, from: Ok(live.input.ref) }) })
                }
            }
        }
        Become(c) => {
            number = |name| number_at(scene, reads, first_deal.args.numbers.concat(totals), name)
            made = born(scene, c, number, $value, e)?
            draft = gain($d, payer, made.gained)
            next = stays(made.output)
            kept = keep(draft, Ok(next.output), index, all_hints)
            birth = creation_case(w, c.kind, first_deal.deal.action)
            changed = { ..scene, live: Ok({ kind: c.kind, input: { ..live.input, output: made.output } }) }
            found = if c.claim.is_ok() and c.kind != live.kind {
                witnesses(changed, kept, actors_of(e), minted_facts(w, c.kind, birth))
            } else {
                { draft: kept, hints: [] }
            }
            minted = if c.claim.is_ok() and c.kind != live.kind {
                minting(w, c.kind, seed_id, birth, found.hints.concat(chosen).concat([("seed", Input(live.input.ref)), ("new", Position(next_name))]))
            } else {
                []
            }
            Ok({ ..found.draft, mints: kept.mints.concat(minted), live: kept.live.append({ label: next.next_label, kind: c.kind, output: next_name, from: Ok(live.input.ref) }) })
        }
        End(Err(_)) => Ok(gain(keep($d, Err(Gone), index, all_hints), payer, left))
        End(Ok(address)) => {
            to = data_at(scene, address) ?? Data.B([])
            name = "pay:${$k.to_str()} ${live.label}"
            (output, added) = fund({ address: address_of(to), value: left, datum: tag, script: Err(NoScript) })
            draft = gain({ ..$d, others: $d.others.append((name, output)) }, payer, Ledger.negate(added))
            Ok(keep(to_each(draft), Err(Gone), index, all_hints.append(("pay:${$k.to_str()}", Position(name)))))
        }
    }
}

# ---- counterexamples ----

# Slots of a value of some type, with numbers from a counterexample. A list has the element that an
# action chooses, or several people.
filled : Syntax.Protocol, Syntax.Type, Str, Str, (Str -> Int) -> List(Data)
filled = |source, type, path, choice, value| {
    number = |suffix| Data.I(value("${path}${suffix}"))
    asset = |suffix| {
        (policy, token) = asset_of("${path}${suffix}")
        [Data.B(policy), Data.B(token)]
    }
    match type {
        ListOf(item) => [Data.Array(if Syntax.Type.is_plain(item) {
            ["1", "2", "3"].join_map(|k| filled(source, item, "${path} ${k}", choice, value))
        } else {
            [Data.Array(filled(source, item, choice, choice, value))]
        })]
        Named("Fraction") | Named("Ratio") => [number(".num"), number(".den")]
        Named("Price") => asset(".asset").concat([number(".num"), number(".den")])
        Named("Money") => asset(".asset").append(number(".amount"))
        Named("Asset") => asset("")
        Named("Party") => [Ledger.address_data(wallet(path))]
        Named("Owner") => [Ledger.Cred.to_data(Ledger.Cred.Key(key_of(path)))]
        Named("Key") | Named("Bytes") => [Data.B(key_of(path))]
        Named("Stealth") => register("someone", path)
        Named(name) => match source.types.find_first(|t| t.name == name) {
            Ok(t) => t.fields.join_map(|f| filled(source, f.type, "${path}.${f.name}", choice, value))
            Err(_) => [number("")]
        }
    }
}

# A new datum. Its tag is only known once all inputs are.
datum_with : List(Model.Head), List(U8), List(Data), Try(U64, [NoMark]) -> Data
datum_with = |head, id, fields, mark| data_of_slots(head.map(|h| match h {
    Identity => Data.B(id)
    Tag => Data.I(Int.zero)
}).concat(fields), mark)

data_of_slots : List(Data), Try(U64, [NoMark]) -> Data
data_of_slots = |fields, mark| match mark {
    Ok(k) => Data.Constr(k, fields)
    Err(_) => Data.Array(fields)
}

# A state with the numbers of a counterexample.
existing : World, Model.Kind, (Syntax.Type, Str -> List(Data)), (Str -> Int) -> Ledger.Input
existing = |w, kind, fill, value| {
    own = Model.variable(kind.name)
    identity = Blake2b.hash224("the state".to_utf8())
    fields = kind.fields.drop_if(|f| Ok(f.name) == kind.owner).join_map(|f| fill(f.type, "${own}.${f.name}"))
    datum = datum_with(kind.head, identity, fields, kind.mark)
    hash = find_script(w, kind.name).map_ok(|s| s.hash) ?? []
    owner = kind.owner.map_ok(|f| Ledger.Cred.Key(key_of("${own}.${f}"))).map_err(|_| NoStake)
    empty = { address: { pay: Ledger.Cred.Script(hash), stake: owner }, value: [], datum: Ok(datum), script: Err(NoScript) }
    ref = { id: Blake2b.hash256(own.to_utf8()), index: 0 }
    scene = { world: w, live: Ok({ kind: kind.name, input: { ref, output: empty } }), beside: Err(Nothing), given: [], next_id: identity }
    id = bytes_at(scene, kind.id)
    held = kind.holds.fold(Ledger.ada(provision), |v, h| Ledger.set(v, bytes_at(scene, h.asset.policy), bytes_at(scene, h.asset.name), value("${own}.${h.label}")))
    claims = match kind.claim {
        Ok(c) => Ledger.set(held, hash, id, Int.minus(Int.of(Model.whole_supply), value("${c}.supply")))
        Err(_) => held
    }
    whole = match kind.of {
        Ok(name) => Ok(name)
        Err(_) => if kind.seal.is_ok() { Ok(kind.name) } else { Err(Free) }
    }
    sealed = match whole {
        Ok(name) => Ledger.set(claims, hash, [0].concat(id), value("${own}.seal of ${name}"))
        Err(_) => claims
    }
    { ref, output: { ..empty, address: { ..empty.address, stake: stake_at(scene, kind.stake) }, value: sealed } }
}

# A draft that does what a rule says, with the numbers of a counterexample.
by_rule : Scene, Model.Kind, Ledger.Input, Rule.Rule, List(Published), (Str -> Int), Syntax.Event -> Try(Draft, Syntax.Error)
by_rule = |scene, kind, state, r, published, value, e| {
    w = scene.world
    script = find_script(w, kind.name) ? |_| { at: e.at, message: "There is no script for `${kind.name}`." }
    # A promise may break in a part of what a case allows. The amounts of the other actions are zero.
    last = |x| x.name.starts_with("last ")
    covers = |c| c.rule.kind == r.kind and last(c.rule) == last(r) and r.actions.all(|a| c.rule.actions.contains(a))
    case = script.spends.find_first_index(covers) ?? 0
    hints = script.spends.get(case).map_ok(|c| c.rule.hints) ?? r.hints
    evaluate = |p| Poly.evaluate(Rule.through_finals(kind, r, p), |name| Ok(value(name))) ?? Int.zero
    number = |name| Ok(evaluate(Poly.named(name)))
    after = r.changes.fold(state.output.value, |v, c| {
        (policy, name) = (bytes_at(scene, c.asset.policy), bytes_at(scene, c.asset.name))
        Ledger.set(v, policy, name, Int.plus(Ledger.amount(v, policy, name), evaluate(c.amount)))
    })
    own_id = bytes_at(scene, kind.id)
    next = match r.next {
        Stays => Ok({ ..state.output, value: after })
        Turns(c) if c.claim.is_err() or c.kind == kind.name => {
            made = born(scene, { ..c, holds: [] }, number, after, e)?
            Ok(made.output)
        }
        Ends(_) | Closes => Err(Gone)
        _ => return error(e.at, "I can't build a transaction that uses `${r.name}`.")
    }
    ended = if next.is_ok() { [] } else { issued(kind, own_id).map(|name| (name, Ledger.amount(after, script.hash, name))).drop_if(|(_, n)| n.is_zero()) }
    rest = match r.next {
        Ends(Ok(address)) => {
            (output, _) = fund({
                address: address_of(data_at(scene, address) ?? Data.B([])),
                value: ended.fold(after, |v, (name, _)| Ledger.set(v, script.hash, name, Int.zero)),
                datum: Ok(Ledger.ref_data(state.ref)),
                script: Err(NoScript),
            })
            [("pay:${r.payments.len().to_str()}", output)]
        }
        _ => []
    }
    paid = r.payments.map_with_index(|p, k| (p, k)).map_try(|(p, k)| {
        lines = p.lines.fold(Ledger.ada(provision), |v, l| Ledger.set(v, bytes_at(scene, l.asset.policy), bytes_at(scene, l.asset.name), value(Rule.paid(k, l.asset))))
        datum = match p.made {
            Ok(c) => datum_beside(scene, kind.name, state.ref, c, number, e)?
            Err(_) => Ledger.ref_data(state.ref)
        }
        Ok(("pay:${k.to_str()}", { address: address_of(data_at(scene, p.to) ?? Data.B([])), value: lines, datum: Ok(datum), script: Err(NoScript) }))
    })?.concat(rest)
    everyone = each_paid(scene, if paid.is_empty() { Ok(Ledger.ref_data(state.ref)) } else { Err(NoDatum) }, r.facts, |_, _, _| Ok(value("each paid"))) ? |_| { at: e.at, message: "I can't build what everyone gets." }
    named = hints.map(|h| (h, Exactly(Data.I(value(h))))).concat(exact(scene.given)).concat(sources(published))
    placed = named.concat(paid.map(|(name, _)| (name, Position(name)))).append(("pay:${paid.len().to_str()}", Position("each"))).concat([("own", Input(state.ref)), ("next", Position("next state"))]).concat(match scene.beside {
        Ok(b) => [("side", Input(b.input.ref))]
        Err(_) => []
    })
    created = r.payments.map_with_index(|p, k| (p, k)).join_map(|(p, k)| match p.made {
        Ok(c) => [{ label: "new", kind: c.kind, output: "pay:${k.to_str()}", from: Ok(state.ref) }]
        Err(_) => []
    }).append({ label: "state", kind: match r.next {
        Turns(c) => c.kind
        _ => kind.name
    }, output: "next state", from: Ok(state.ref) })
    blank = { states: [], others: paid.concat(everyone.map(|o| ("each", o))), mints: [], seeds: [], gains: [], signers: [], published: published.map(|p| p.input), shown: [], timed: { from: Bool.False, until: Bool.False }, live: created }
    signed = witnesses(scene, blank, Anyone, r.facts)
    guide = script.spends.find_first_index(|c| c.rule.name == Lower.guided) ?? 0
    beside = match scene.beside {
        Ok(b) => [{ kind: b.kind, input: b.input, next: Err(Gone), case: guide, hints: [("own", Input(b.input.ref)), ("whole", Input(state.ref)), ("turn", Turn(state.ref))] }]
        Err(_) => []
    }
    states = [{ kind: kind.name, input: state, next, case, hints: placed.concat(signed.hints) }].concat(beside)
    mints = ended.map(|(name, held)| { kind: kind.name, name, amount: held.negate(), case: 0, hints: [] })
    # One person gives and takes whatever makes the transaction balance.
    given = states.fold([], |v, s| Ledger.add(v, s.input.output.value))
    taken = blank.others.map(|(_, o)| o.value).concat(match next {
        Ok(o) => [o.value]
        Err(_) => []
    }).fold([], Ledger.add)
    burnt = mints.fold([], |v, m| Ledger.add(v, Ledger.set([], script.hash, m.name, m.amount)))
    Ok(gain({ ..signed.draft, states, mints }, "someone", Ledger.add(Ledger.add(given, Ledger.negate(taken)), burnt)))
}

# The position of the creation rule for an action, or of the rule for states made by others.
creation_case : World, Str, Str -> U64
creation_case = |w, kind, action| {
    mints = find_script(w, kind).map_ok(|s| s.mints) ?? []
    mints.find_first_index(|c| c.rule.actions.contains(action)) ?? 0
}

minted_facts : World, Str, U64 -> List(Model.Fact)
minted_facts = |w, kind, case| find_script(w, kind).map_ok(|s| s.mints.get(case).map_ok(|m| m.rule.facts) ?? []) ?? []

# What a state mints when it is created: claims, and seals if others belong to it.
issued : Model.Kind, List(U8) -> List(List(U8))
issued = |kind, id| [id].concat(if kind.seal.is_ok() { [[0].concat(id)] } else { [] })

minting : World, Str, List(U8), U64, List((Str, Hint)) -> List({ kind : Str, name : List(U8), amount : Int, case : U64, hints : List((Str, Hint)) })
minting = |w, kind, id, case, hints| match find_script(w, kind) {
    Ok(s) => issued(s.kind, id).map(|name| {
        sealing = s.mints.find_first_index(|c| c.rule.name == Lower.sealed) ?? 0
        { kind, name, amount: Int.of(Model.whole_supply), case: if name == id { case } else { sealing }, hints }
    })
    Err(_) => []
}

# The fields of a new state, as its datum stores them.
stored : Scene, Model.Creation, (Str -> Try(Int, [Absent])), Syntax.Event -> Try(List(Data), Syntax.Error)
stored = |scene, c, number, e| c.slots.map_try(|s| match s {
    Stored(x) => data_at(scene, x)
    Computed(_, p) => Poly.evaluate(p, timely(number, e, End)).map_ok(|n| Data.I(n))
}).map_err(|_| { at: e.at, message: "I can't build the new `${c.kind}`." })

# An output for everyone in the lists that a rule pays. `owed` tells how much one gets, from the scene
# where they are the element, the numbers read from it, and what the rule says.
each_paid : Scene, Try(Data, [NoDatum]), List(Model.Fact), (Scene, List(Model.Read), Ratio -> Try(Int, [Absent])) -> Try(List(Ledger.Output), [Absent])
each_paid = |scene, datum, facts, owed| facts.map_try(|f| match f {
    Every({ list, reads, facts: [AtLeastZero(enough)], paid: Ok({ to, asset }) }) => {
        share = Poly.linear_in(enough, "each paid")
        due_to_one = Ratio.over(Ratio.of(Poly.negate(share.rest)), Ratio.of(share.factor))
        items = match Expr.compute(list, |name| lookup(scene, name))? {
            CList(_, found) => found
            _ => []
        }
        items.map_try(|x| {
            one = { ..scene, given: scene.given.append(("item", x)) }
            value = Ledger.set([], bytes_at(one, asset.policy), bytes_at(one, asset.name), owed(one, reads, due_to_one)?)
            (output, _) = fund({ address: address_of(data_at(one, to)?), value, datum, script: Err(NoScript) })
            Ok(output)
        })
    }
    _ => Ok([])
}).map_ok(List.join)

# The datum of a state that one of a certain kind creates beside it.
datum_beside : Scene, Str, Ledger.Ref, Model.Creation, (Str -> Try(Int, [Absent])), Syntax.Event -> Try(Data, Syntax.Error)
datum_beside = |scene, kind, ref, c, number, e| {
    parts = stored(scene, c, number, e)?
    Ok(if !c.head.is_empty() {
        datum_with(c.head, find_script(scene.world, kind).map_ok(|s| bytes_at(scene, s.kind.id)) ?? [], parts, c.mark)
    } else if parts.is_empty() and c.mark.is_err() {
        Ledger.ref_data(ref)
    } else {
        data_of_slots(parts.append(Ledger.ref_data(ref)), c.mark)
    })
}

# The output of a new state that starts from `value`, and what its creator gains.
born : Scene, Model.Creation, (Str -> Try(Int, [Absent])), Ledger.Value, Syntax.Event -> Try({ output : Ledger.Output, gained : Ledger.Value }, Syntax.Error)
born = |scene, c, number, value, e| {
    broken = { at: e.at, message: "I can't build the new `${c.kind}`." }
    script = find_script(scene.world, c.kind) ? |_| broken
    fields = stored(scene, c, number, e)?
    holds = moved(scene, c.kind, c.holds, number, e)?
    # A state that stays of the same kind keeps its identity and the claims it holds.
    continues = scene.live.map_ok(|l| l.kind == c.kind) ?? Bool.False
    id = bytes_at(scene, script.kind.id)
    reserve = if c.claim.is_ok() and !continues {
        issued(script.kind, id).fold([], |v, name| Ledger.add(v, Ledger.token(script.hash, name, Model.whole_supply)))
    } else {
        []
    }
    bare = {
        address: { pay: Ledger.Cred.Script(script.hash), stake: stake_at(scene, c.stake) },
        value: Ledger.add(Ledger.add(value, holds.value), reserve),
        datum: Ok(datum_with(c.head, id, fields, c.mark)),
        script: Err(NoScript),
    }
    if value.is_empty() {
        (output, added) = provide(bare, room_for(scene, c.assets.map(|a| a.asset)))
        Ok({ output, gained: Ledger.negate(Ledger.add(holds.value, added)) })
    } else {
        Ok({ output: bare, gained: Ledger.negate(holds.value) })
    }
}

# An action that starts from nothing.
open : World, Draft, Syntax.Use, Str, Syntax.Event -> Try(Draft, Syntax.Error)
open = |w, d, u, action, e| {
    at = e.at
    deal = w.protocol.deals.find_first(|x| x.action == action) ? |_| { at, message: "There is no action `${action}`." }
    if deal.state.is_ok() {
        return error(at, "Say which state `${action}` acts on, as in `${u.who} ${action}(...) on label`.")
    }
    ref = wallet_ref(w, u.who)
    empty_scene = { world: w, live: Err(Nothing), beside: Err(Nothing), given: [], next_id: state_id(ref) }
    args = arguments(empty_scene, deal, u, at)?
    scene = { ..empty_scene, given: args.given }
    number = |name| number_at(scene, deal.reads.concat(w.protocol.param_reads), args.numbers, name)
    chosen = args.numbers.map(|(name, n)| (name, Exactly(Data.I(n)))).concat(exact(args.given)).concat(sources(args.published))
    deal.creates.fold_try({ ..d, published: d.published.concat(args.published.map(|p| p.input)) }, |before, c| {
        made = born(scene, c, number, [], e)?
        name = u.label ?? "unnamed"
        case = creation_case(w, c.kind, action)
        signed = witnesses(scene, before, actors_of(e), minted_facts(w, c.kind, case))
        draft = signed.draft
        script = find_script(w, c.kind) ? |_| { at, message: "There is no script for `${c.kind}`." }
        seed = seed_of(c.kind)
        needed = if script.kind.seed.is_ok() and !w.spent.contains(seed) { [(u.who, seed)] } else { [] }
        minted = if c.claim.is_ok() {
            from = if needed.is_empty() { ref } else { seed }
            minting(w, c.kind, bytes_at(scene, script.kind.id), case, signed.hints.concat(chosen).concat([("seed", Input(from)), ("new", Position(name))]))
        } else {
            []
        }
        Ok(gain({
            ..draft,
            others: draft.others.append((name, made.output)),
            mints: draft.mints.concat(minted),
            seeds: draft.seeds.concat(needed),
            live: draft.live.append({ label: name, kind: c.kind, output: name, from: Err(Nobody) }),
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
        coins = |ref, held| { ref, output: { address: wallet(who), value: held, datum: Err(NoDatum), script: Err(NoScript) } }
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
        Ok({ kind, from: Ok(ref), .. }) => match find_script(w, kind).map_ok(|s| (s.kind.mark, s.kind.head.find_first_index(|h| h == Tag))) {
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
    needed = kinds.map(|k| find_script(w, k)).fold([], |all, s| match s {
        Ok(x) if !all.any(|y| y.hash == x.hash) => all.append(x)
        _ => all
    })
    references = needed.map(|s| {
        holder = { address: wallet("scripts"), value: Ledger.ada(20000000), datum: Err(NoDatum), script: Ok(s.code) }
        { ref: { id: Blake2b.hash256("${s.kind.name}'s script".to_utf8()), index: 0 }, output: holder }
    })
    read = Ledger.sorted({ ..Ledger.empty, references: references.concat(d.published) }).references
    minted = d.mints.fold([], |v, m| {
        policy = find_script(w, m.kind).map_ok(|s| s.hash) ?? []
        Ledger.add(v, Ledger.set([], policy, m.name, m.amount))
    })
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
    fill : Lower.Case, List((Str, Hint)) -> List(Data)
    fill = |case, hints| case.hints.map(|name| match hints.find_first(|(n, _)| n == name) {
        Ok((_, Exactly(x))) => x
        # A payment is counted from the output before it.
        Ok((_, h)) if name.starts_with("pay:") and (name != "pay:0" or Lower.is_after_next(case.rule)) => {
            k = U64.from_str(name.drop_prefix("pay:")) ?? 0
            last = if k == 0 { "next" } else { "pay:${(k - 1).to_str()}" }
            before = hints.find_first(|(n, _)| n == last).map_ok(|(_, x)| position(x)) ?? Int.zero
            Data.I(Int.minus(Int.minus(position(h), before), Int.one))
        }
        Ok((_, h)) => Data.I(position(h))
        Err(_) => Data.I(Int.zero)
    })
    plan = |cases, index, hints| match cases.get(index) {
        Ok(case) => Lower.redeemer(cases, index, fill(case, hints))
        Err(_) => Data.I(Int.zero)
    }
    cases_of = |kind| match find_script(w, kind) {
        Ok(s) => s
        Err(_) => {
            crash "no script"
        }
    }
    spends = d.states.map(|s| (Ledger.Purpose.Spend(s.input.ref), plan(cases_of(s.kind).spends, s.case, s.hints)))
    mints = kinds.keep_if(|k| d.mints.any(|m| m.kind == k)).map(|k| {
        s = cases_of(k)
        own = d.mints.keep_if(|m| m.kind == k).sort_with(|a, b| Ledger.byte_order(a.name, b.name))
        index = minted.find_first_index(|(p, _)| p == s.hash) ?? 0
        plans = own.map(|m| if m.amount.is_negative() { Data.I(Int.zero) } else { plan(s.mints, m.case, m.hints) })
        (Ledger.Purpose.Mint(s.hash), Data.Array([Data.I(Int.of_u64(index))].concat(plans)))
    })
    Ok((Ledger.sorted({ ..draft, redeemers: spends.concat(mints) }), names))
}

next_of : World, Ledger.Ref -> Str
next_of = |w, ref| "next ${w.live.find_first(|l| l.input.ref == ref).map_ok(|l| l.label) ?? ""}"

run : World, Draft, Ledger.Tx, Syntax.Event -> Play.Played
run = |w, d, tx, e| {
    kind_of = |purpose| match purpose {
        Spend(ref) => d.states.find_first(|s| s.input.ref == ref).map_ok(|s| s.kind) ?? ""
        Mint(policy) => w.scripts.find_first(|s| s.hash == policy).map_ok(|s| s.kind.name) ?? ""
        Withdraw(_) => ""
    }
    runs = |t| t.redeemers.map(|(purpose, _)| {
        kind = kind_of(purpose)
        code = find_script(w, kind).map_ok(|s| s.code) ?? []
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
    { at: e.at, rejected: e.rejected, tx: paid, runs: final, well_formed: [], fee, size: Ledger.size(paid, units(final)) }
}
