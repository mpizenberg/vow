app [main!] { pf: platform "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst" }

import pf.OsStr
import pf.Path
import pf.Stderr
import pf.Stdout
import Attack
import Blueprint
import Cache
import Cek
import Data
import Elab
import Hex
import Int
import Interface
import Ledger
import Lower
import Model
import Parser
import Play
import Poly
import Promise
import Rule
import Syntax
import Tighten
import Uplc

main! = |args| {
    outcome = match args {
        ["rules", file] => {
            source = read!(file)?
            rules(source).map_err(|e| (file.display(), e))
        }
        ["check", file] => {
            source = read!(file)?
            check(source).map_err(|e| (file.display(), e))
        }
        # The scripts that accept a transaction which breaks a promise, in the input format of
        # `measure`.
        ["counterexample", file, promise] => {
            source = read!(file)?
            counterexample(source, promise.display()).map_err(|e| (file.display(), e))
        }
        ["play", file, story] => played!(file, story, [], |ours, _| report(ours))?
        # The same journey with scripts from an Aiken blueprint, whose validators are named after
        # the kinds of states. Every altered transaction must get the same verdict from both.
        ["versus", file, story, blueprint] => {
            text = blueprint!(blueprint, file)?
            played!(file, story, [text], |ours, others| others.map(|theirs| "${attack(ours, stem(file), text)}\n${versus(costs(ours), costs(theirs))}")->Str.join_with("\n"))?
        }
        [command, file] if command == "build" or command == "interface" => {
            source = read!(file)?
            build!(source, if command == "build" { Blueprint } else { Interface }).map_err(|e| (file.display(), e))
        }
        # What the scripts let an attacker change, to be reviewed by a person.
        ["accepted", file, story] => played!(file, story, [], |ours, _| {
            ours.done.map(|p| {
                found = Attack.disagreements(p, |_, code| code)
                "line ${p.at.line.to_str()}\n  ${found.accepted->Str.join_with("\n  ")}"
            })->Str.join_with("\n")
        })?
        # Every script execution of a journey and of the attacks on it: what `measure` should answer,
        # a tab, and its input.
        ["runs", file, story] => played!(file, story, [], |ours, _| attacked(ours.done).join_map(executions).map(|r| "${answer(r.outcome)}\t${run(r)}")->Str.join_with("\n"))?
        _ => {
            Stderr.line!("Usage: vow check PROTOCOL, vow play PROTOCOL JOURNEY, vow build PROTOCOL. docs/reference.md lists all commands.") ? |_| Exit(2)
            return Err(Exit(2))
        }
    }
    match outcome {
        Ok(text) => Stdout.line!(text).map_err(|_| Exit(3))
        Err((path, e)) => {
            Stderr.line!("${path}:${e.at.line.to_str()}:${e.at.col.to_str()}: ${e.message}") ? |_| Exit(3)
            Err(Exit(1))
        }
    }
}

read! : OsStr => Try(Str, [Exit(I32)])
read! = |file| match Path.read_utf8!(Path.from_os_str(file)) {
    Ok(text) => Ok(text)
    Err(_) => {
        Stderr.line!("I can't read ${file.display()}.") ? |_| Exit(3)
        Err(Exit(1))
    }
}

# An Aiken blueprint with a validator for each state of a protocol.
blueprint! : OsStr, OsStr => Try(Str, [Exit(I32)])
blueprint! = |path, file| {
    text = read!(path)?
    states = Parser.parse(read!(file)?).map_ok(|p| p.states.map(|s| s.name)) ?? []
    match states.find_first(|s| section(s, stem(file), text).is_err()) {
        Ok(s) => {
            Stderr.line!("${path.display()} has no validator `${title(s, stem(file))}`.") ? |_| Exit(3)
            Err(Exit(1))
        }
        Err(_) => Ok(text)
    }
}

# A journey with some scripts, before and after they get their arguments.
Version : { open : List(Lower.Script), validators : List(Blueprint.Validator), scripts : List(Play.Script), done : List(Play.Played) }

# What to show of a journey with our scripts, and with those of each blueprint.
played! : OsStr, OsStr, List(Str), (Version, List(Version) -> a) => Try(Try(a, (Str, Syntax.Error)), [Exit(I32)])
played! = |file, story, blueprints, show| {
    source = read!(file)?
    journey_text = read!(story)?
    in_source = |r| r.map_err(|e| (file.display(), e))
    in_story = |r| r.map_err(|e| (story.display(), e))
    go! = || {
        syntax = in_source(Parser.parse(source))?
        protocol = in_source(Elab.protocol(syntax))?
        journey = in_story(Parser.journey(journey_text))?
        checked = in_source(Tighten.checked(protocol))?
        compiled = in_source(Cache.compiled!(checked))?
        version = |open| {
            iface = in_source(Interface.of(syntax, checked.protocol, { ..compiled, scripts: open }))?
            { scripts, done } = in_story(Play.play(iface, journey))?
            Ok({ open, validators: Blueprint.validators(syntax, checked, open), scripts, done })
        }
        ours = version(compiled.scripts)?
        var $others = []
        for text in blueprints {
            $others = $others.append(version(compiled.scripts.map(|s| { ..s, program: replaced(s, stem(file), text, compiled.scripts) }))?)
        }
        Ok(show(ours, $others))
    }
    Ok(go!())
}

check : Str -> Try(Str, Syntax.Error)
check = |source| {
    syntax = Parser.parse(source)?
    checked = Tighten.checked(Elab.protocol(syntax)?)?
    judged = Promise.judge(syntax, checked)?
    evidence = |numbers, rule| match (numbers, rule) {
        ([], Ok(_)) => " I found no transaction that breaks it, so it may still be true."
        ([_, ..], Ok(r)) if breaking(syntax, checked, r, numbers).is_ok() => " `vow counterexample` gives a transaction that does it."
        _ => ""
    }
    conditions = checked.protocol.param_rules.map(|c| c.says)
    Ok(judged.map(|v| match v.verdict {
        Proved => "${v.name}: proved"
        ProvedFor(kind) => "${v.name}: proved for every well-formed `${kind}`"
        Assumed(text) => "${v.name}: assumed, ${text}"
        Broken(place, numbers, rule) => {
            shown = if numbers.is_empty() { "" } else { ", for example with ${story(numbers)}" }
            "${v.name}: NOT PROVED for ${place}${shown}.${evidence(numbers, rule)}"
        }
        Recounted(place, numbers, rule) => "${v.name}: NOT PROVED for ${place}.${evidence(numbers, Ok(rule))}"
    }).concat(if conditions.is_empty() { [] } else { ["The scripts of `${syntax.name}` only work if ${conditions->Str.join_with(" and ")}."] })->Str.join_with("\n"))
}

# Numbers of a counterexample, in the words of the source.
story : List((Str, Int)) -> Str
story = |numbers| {
    find = |name| numbers.find_first(|(n, _)| n == name).map_ok(|(_, x)| x)
    told = numbers.join_map(|(n, x)| match n.split_on(":") {
        # The interval in which the transaction is valid is told at the end.
        [name] if ["final ", "now.", "pay#"].any(|p| name.starts_with(p)) or name.contains("seal of ") => []
        # A rounded amount that an action moves, which the source gives no name.
        [name] if name.contains("#") => ["`${name.split_on("#").first() ?? name}` moving ${x.to_str()}"]
        [name] => match find("final ${name}") {
            Ok(y) => ["${name} going from ${x.to_str()} to ${y.to_str()}"]
            Err(_) => ["${name} = ${x.to_str()}"]
        }
        ["paid", _, name] => ["a payment of ${x.to_str()} ${name}"]
        _ => []
    })
    moment = match (find("now.from"), find("now.until")) {
        (Ok(from), Ok(until)) => ["a transaction valid from ${from.to_str()} to ${until.to_str()}"]
        _ => []
    }
    told.concat(moment)->Str.join_with(", ")
}

counterexample : Str, Str -> Try(Str, Syntax.Error)
counterexample = |source, promise| {
    syntax = Parser.parse(source)?
    checked = Tighten.checked(Elab.protocol(syntax)?)?
    at = { line: 1, col: 1 }
    judged = Promise.judge(syntax, checked)?.find_first(|v| v.name == promise) ? |_| { at, message: "There is no promise `${promise}`." }
    match judged.verdict {
        Broken(_, [_, ..] as numbers, Ok(rule)) | Recounted(_, numbers, rule) => breaking(syntax, checked, rule, numbers).map_ok(|p| executions(p).map(run)->Str.join_with("\n"))
        _ => Err(NoExample)
    }.map_err(|_| { at, message: "I have no transaction that breaks `${promise}`." })
}

# A transaction that breaks a promise. The numbers of an example don't say who takes part, and what
# `Play.example` makes up may not be accepted.
breaking : Syntax.Protocol, Tighten.Checked, Rule.Rule, List((Str, Int)) -> Try(Play.Played, [NoExample])
breaking = |syntax, checked, rule, numbers| match Play.example(syntax, checked, rule, numbers) {
    Ok(p) if Play.accepted(p) => Ok(p)
    _ => Err(NoExample)
}

build! : Str, [Blueprint, Interface] => Try(Str, Syntax.Error)
build! = |source, output| {
    syntax = Parser.parse(source)?
    checked = Tighten.checked(Elab.protocol(syntax)?)?
    compiled = Cache.compiled!(checked)?
    match output {
        Blueprint => Blueprint.show(syntax, checked, compiled)
        Interface => Interface.of(syntax, checked.protocol, compiled)
    }
}

rules : Str -> Try(Str, Syntax.Error)
rules = |source| {
    checked = Tighten.checked(Elab.protocol(Parser.parse(source)?)?)?
    Ok(checked.spends.concat(checked.creates).map(|r| show_rule(checked.protocol, r))->Str.join_with("\n\n"))
}

show_rule : Model.Protocol, Rule.Rule -> Str
show_rule = |protocol, r| {
    names = protocol.names.concat(protocol.deals.keep_if(|d| r.actions.contains(d.action)).join_map(|d| d.names))
    line = |l| "${l.asset.key}: ${l.amount.to_str()}"
    ["${r.kind}: ${r.name}", if r.hints.is_empty() { "  no hints" } else { "  hints ${r.hints->Str.join_with(", ")}" }]
        .concat(r.facts.map(|f| "  fact ${Model.Fact.to_str(f, names)}"))
        .concat(r.changes.map(|c| "  change ${line(c)}"))
        .concat(match r.next {
            Turns(c) => ["  becomes ${c.kind}"].concat(c.slots.join_map(|s| match s {
                Computed(name, value) if value != Poly.named(name) => ["  sets ${name}: ${value.to_str()}"]
                _ => []
            }))
            Ends(Ok(to)) => ["  pays rest to ${Model.called(names, to)}"]
            _ => []
        })
        .concat(r.payments.map(|p| "  pays ${p.lines.map(line)->Str.join_with(", ")} to ${match p.made {
            Ok(c) => "new ${c.kind}"
            Err(_) => Model.called(names, p.to)
        }}"))
        ->Str.join_with("\n")
}

# Plays a journey with scripts that nothing makes cheaper.
replayed : Str, Str -> Try(List(Play.Played), Syntax.Error)
replayed = |source, events| {
    syntax = Parser.parse(source)?
    checked = Tighten.checked(Elab.protocol(syntax)?)?
    journey = Parser.journey(events)?
    text = Interface.of(syntax, checked.protocol, Lower.draft(checked)?)?
    Play.play(text, journey).map_ok(|played| played.done)
}

# Who else has to approve is said in the words of the source.
expect check("protocol P(boss: Owner)\n\nstate Box(friend: Owner, keepers: List<Key>)\n\nopen(guest: Owner) by friend, boss, guest, 2 of keepers\n  box -> anywhere : rest\n\npromise alone: friend can open\n") == Ok("alone: NOT PROVED for open also needs the approval of boss and open.guest and 2 of box.keepers.")

# A counterexample has values that the source allows, or there is none.
expect {
    shown = |params, rest, fields, made, rule| check(
        \\protocol P(a: Asset${params})${rest}
        \\
        \\type Cut(to: Party, part: Fraction)
        \\
        \\state Box(${fields}) holds a${rule}
        \\claim share of Box
        \\
        \\state Other holds a
        \\
        \\open(n) by anyone
        \\  anywhere -> new box(${made}) : n a
        \\  box -> anywhere : n share
        \\
        \\add(n) by anyone
        \\  anywhere -> box : n a
        \\  box -> anywhere : n share
        \\
        \\take by 4 of keepers
        \\  other -> anywhere : rest
        \\
        \\promise fair: never lowers box.a / share.supply
    ).map_ok(|text| text.contains("`vow counterexample`"))
    others = ", keepers: List<Key>, cuts: List<Cut>, an_asset_with_quite_a_long_name: Asset"
    shown(others, "", "name: Bytes", "a.name", "") == Ok(Bool.True)
        and shown("${others}, text: Bytes", " where text == \"GOLD\"", "name: Bytes", "a.name", "") == Ok(Bool.False)
        and shown(others, "", "name: Bytes", "\"GOLD\"", "\n  where name == \"GOLD\"") == Ok(Bool.False)
}

# What proofs take for granted about parameters, whoever says it, is checked where they get their values.
expect {
    source =
        \\protocol Bank(a: Asset, b: Asset, name: Bytes, keepers: List<Key>, fee: Fraction, part: Int, whole: Int)
        \\  where part <= whole,
        \\    part >= 1
        \\
        \\state Pot(owner: Owner) holds a, b
        \\
        \\claim share of Pot as name
        \\
        \\take(n) by 2 of keepers
        \\  pot -> anywhere : n * fee * pot.a / part a, rounding for pot
        \\
        \\shut by owner
        \\  pot -> anywhere : rest
        \\
        \\promise mine: owner can shut
    good = [("a", "Gold"), ("b", "Usd"), ("name", "\"share\""), ("keepers", "[alice, bob]"), ("fee", "1/2"), ("part", "2"), ("whole", "3")]
    given = |name, value| good.map(|(n, v)| "given ${n} = ${if n == name { value } else { v }}")->Str.join_with("\n")
    says = |name, value, line, condition| replayed(source, given(name, value)).map_ok(List.len) == Err({ at: { line, col: 1 }, message: "The scripts of `Bank` only work if ${condition}." })
    fraction = "`fee` is a valid `Fraction`, from 0 to 1"
    replayed(source, given("", "")).is_ok()
        and ["0/0", "3/0", "5/2"].all(|fee| says("fee", fee, 5, fraction))
        and ["0/1", "1/1"].all(|fee| replayed(source, given("fee", fee)).is_ok())
        and says("b", "Gold", 2, "`a` is not `b`")
        and says("name", "\"\"", 3, "`name` has 1 to 31 bytes")
        and says("name", "\"a name of thirty-two bytes, or so\"", 3, "`name` has 1 to 31 bytes")
        and says("keepers", "[alice]", 4, "`keepers` has at least 2 members")
        and says("part", "0", 6, "`part >= 1`")
        and says("part", "4", 7, "`part <= whole`")
        and check(source) == Ok("mine: proved\nThe scripts of `Bank` only work if `part <= whole` and `part >= 1` and `a` is not `b` and `name` has 1 to 31 bytes and `keepers` has at least 2 members.")
}

# Whoever deploys scripts needs their conditions, whatever is proved.
expect check("protocol P(n: Int) where n >= 1\n\nstate Box\n\nopen by anyone\n  box -> anywhere : rest\n") == Ok("The scripts of `P` only work if `n >= 1`.")

expect ["", "a name of thirty-two bytes, or so"].all(|name| check("protocol P\n\nstate Box holds ada\nclaim key of Box as \"${name}\"\n") == Err({ at: { line: 4, col: 1 }, message: "The name of `key` should have 1 to 31 bytes." }))

expect check("protocol P(n: Int) where total go.m >= n\n\nstate Box\n\ngo(m) by anyone\n  box -> anywhere : m ada\n") == Err({ at: { line: 1, col: 37 }, message: "The conditions of a protocol can only be about its parameters." })

# A person who must get the rest is part of what a script checks.
expect rules("protocol P\n\nstate Deal(buyer: Party, seller: Owner)\n\nrefund by seller\n  deal -> buyer : rest\n") == Ok("Deal: refund\n  no hints\n  fact approved by deal.seller\n  pays rest to deal.buyer")

expect {
    source =
        \\protocol Shop(empty: Bytes)
        \\
        \\type Menu(prices: List<Money>)
        \\
        \\state Box(seller: Party, menu: Menu, label: Bytes, count: Int)
        \\  holds ada, staked by anyone
        \\
        \\add(m) by anyone
        \\  anywhere -> box : m ada
        \\  box becomes box(label: "", count: count + m)
        \\  require final box.ada <= 6000000
        \\  require final count == count + m
        \\
        \\buy(options: List<Money>, p in menu.prices, q in options) by anyone
        \\  require label == ""
        \\  anywhere -> seller : p
        \\  anywhere -> seller : q
        \\  box -> anywhere : rest

    events =
        \\given empty = "x"
        \\alice creates box(alice, Menu([5 Gold]), "start", 0) staked by bob holding 4000000 ada as b
        \\rejected: alice add(2000001) on b
        \\alice add(2000000) on b
        \\bob buy([2 Silver, 3 Iron], 0, 1) on b

    replayed(source, events).map_ok(|done| done.len() == 4 and done.all(|p| Play.accepted(p) != p.rejected and p.objections.is_empty() != p.rejected)) == Ok(Bool.True)
}

# Parts of a parameter are known. Those who pay themselves can't be robbed of their own change, even
# where their wallet is the first input, as in the last transaction.
expect {
    source =
        \\protocol Stamp(boss: Owner)
        \\
        \\state Box(seller: Party, stamp: Bytes)
        \\  holds ada
        \\
        \\approve() by boss
        \\  anywhere -> seller : 2000000 ada
        \\  box becomes box(stamp: boss.hash)

    events =
        \\given boss = zed
        \\zed creates box(zed, "") holding 4000000 ada as b
        \\rejected: alice approve() on b
        \\zed approve() on b
        \\zed approve() on b

    replayed(source, events).map_ok(|done| done.len() == 4 and done.all(|p| Play.accepted(p) != p.rejected and (p.rejected or Attack.thefts(p).is_empty()))) == Ok(Bool.True)
}

# An action is never mistaken for a case that the compiler adds.
expect replayed("protocol P\n\nstate Box(who: Party)\n  holds ada\n\nseal() by who\n  box -> who : rest\n", "alice creates box(alice) holding 4000000 ada as b\nalice seal() on b\n").map_ok(|done| done.all(Play.accepted)) == Ok(Bool.True)

report : Version -> Str
report = |{ open, validators, scripts, done }| {
    sizes = scripts.map(|s| "${s.name} ${grouped(s.code.len())} bytes")->Str.join_with(", ")
    hash_of = |state| open.find_first(|s| s.kind.name == state).map_ok(|s| hash_in(scripts, s.kind.script)) ?? []
    lines = done.map(|p| {
        cpu = p.runs.fold(0, |n, r| n + r.outcome.cost.cpu)
        mem = p.runs.fold(0, |n, r| n + r.outcome.cost.mem)
        refused = Play.refusals(p)
        malformed = Play.malformed(p)
        verdict = if Play.accepted(p) {
            if p.rejected { "  UNEXPECTED: accepted" } else { "" }
        } else {
            prefix = if p.rejected { "" } else { "UNEXPECTED: " }
            by = if refused.is_empty() { "" } else { " by ${refused->Str.join_with(", ")}" }
            "  ${prefix}rejected${by}${malformed.map(|name| ": ${name} is not well-formed")->Str.join_with("")}"
        }
        unfit = if refused.is_empty() and !malformed.is_empty() and !p.runs.is_empty() { "  UNEXPECTED: leaves a state that is not well-formed" } else { "" }
        fooled = p.well_formed.join_map(|w| Attack.impostors(w.context, open.find_first(|s| s.kind.name == w.kind).map_ok(|s| s.kind.head.len()) ?? 0).keep_if(|x| Play.well_formed(w.kind, w.code, x.data).outcome.result.is_ok()).map(|x| "  UNEXPECTED: ${w.kind} is well-formed with ${x.what}"))->Str.join_with("")
        in_company = Play.judge(p, Attack.in_company(p.tx), |_, code| code)
        disturbed = if Play.accepted({ ..p, runs: in_company }) == Play.accepted(p) { "" } else { "  UNEXPECTED: another verdict when other contracts take part" }
        forged = Attack.forgeries(p.tx).keep_if(|v| Play.accepted({ ..p, runs: Play.judge(p, v.tx, |_, code| code) })).map(|v| "  UNEXPECTED: accepts ${v.what}")->Str.join_with("")
        surprising = if Play.accepted(p) { Blueprint.surprises(validators, hash_of, p.tx).map(|what| "  UNEXPECTED: `vow build` describes ${what} differently")->Str.join_with("") } else { "" }
        foreseen = if Play.accepted(p) == (p.objections.is_empty() and malformed.is_empty()) { "" } else { "  UNEXPECTED: `vow interface` tells another verdict (${p.objections->Str.join_with(", ")})" }
        stolen = if Play.accepted(p) { Attack.thefts(p).map(|what| "  UNEXPECTED: ${what} can be stolen")->Str.join_with("") } else { "" }
        "line ${p.at.line.to_str()}: fee ${grouped(p.fee)}, ${grouped(p.size)} bytes, cpu ${grouped(cpu)}, mem ${grouped(mem)}${verdict}${unfit}${fooled}${disturbed}${forged}${stolen}${surprising}${foreseen}"
    })
    # A case that no transaction takes may never have worked.
    unused = open.keep_if(|s| s.kind.script == s.kind.name).join_map(|s| {
        code = scripts.find_first(|x| x.name == s.kind.name).map_ok(|x| x.code).map_err(|_| Missing)
        taken = done.keep_if(|p| Play.accepted(p)).join_map(|p| p.runs.keep_if(|r| Ok(r.code) == code).join_map(|r| match (r.purpose, p.tx.redeemers.find_first(|(q, _)| q == r.purpose)) {
            (Mint(_), Ok((_, Array(plans)))) => plans.drop_first(1).map(|plan| (Bool.True, plan))
            (_, Ok((_, redeemer))) => [(Bool.False, redeemer)]
            _ => []
        }))
        never = |cases, minting| cases.map_with_index(|c, i| (c, i)).keep_if(|(_, i)| !taken.any(|(m, data)| m == minting and (cases.len() == 1 or match data {
            Constr(tag, _) => tag == i
            _ => Bool.False
        }))).map(|(c, _)| "  NEVER USED: ${s.kind.name} ${Lower.label(c.origin)}")
        never(s.spends, Bool.False).concat(never(s.mints, Bool.True))
    })
    [sizes].concat(lines).concat(unused).append("total fee ${grouped(done.fold(0, |n, p| n + paid_fee(p)))}")->Str.join_with("\n")
}

# A number as journeys can write it, such as `1_000_000`.
grouped : U64 -> Str
grouped = |n| {
    digits = n.to_str().to_utf8()
    Str.from_utf8_lossy(digits.map_with_index(|d, i| if i > 0 and (digits.len() - i) % 3 == 0 { ['_', d] } else { [d] }).join())
}

expect [0, 999, 1000, 12345678].map(grouped) == ["0", "999", "1_000", "12_345_678"]

# Each transaction, followed by its altered versions.
attacked : List(Play.Played) -> List(Play.Played)
attacked = |done| done.join_map(|p| [p].concat(Attack.variants(p.tx).map(|v| {
    { ..p, tx: v.tx, well_formed: [], runs: Play.judge(p, v.tx, |_, code| code) }
})))

Execution : { code : List(U8), context : Data, outcome : Cek.Outcome }

executions : Play.Played -> List(Execution)
executions = |p| p.runs.map(|{ code, context, outcome, .. }| { code, context, outcome }).concat(p.well_formed.map(|{ code, context, outcome, .. }| { code, context, outcome }))

run : Execution -> Str
run = |r| "${Hex.encode(r.code)} ${Hex.encode(r.context.to_cbor())}"

answer : Cek.Outcome -> Str
answer = |outcome| match outcome.result {
    Ok(_) => "ok ${outcome.cost.cpu.to_str()} ${outcome.cost.mem.to_str()}"
    Err(_) => "fail"
}

attack : Version, Str, Str -> Str
attack = |{ open, scripts, done, .. }, name, blueprint| {
    # The other scripts believe they are ours, so that both see the same transactions.
    other = |kind, code| match open.find_first(|s| s.kind.name == kind) {
        Ok(s) => {
            theirs = replaced(s, name, blueprint, open)
            Uplc.applied(theirs.code, theirs.arguments.map(|a| match a {
                HashOf(script) => Data.B(hash_in(scripts, script))
                _ => Data.B([])
            }))
        }
        Err(_) => code
    }
    results = done.map(|p| { line: p.at.line, found: Attack.disagreements(p, other) })
    results.map(|r| {
        "line ${r.line.to_str()}: ${r.found.tried.to_str()} attacks, ${r.found.accepted.len().to_str()} accepted, ${r.found.different.len().to_str()} disagreements${r.found.different.take_first(5).map(|d| "\n  ${d}")->Str.join_with("")}"
    })->Str.join_with("\n")
}

# `protocols/vault.vow` gives `vault`.
stem : OsStr -> Str
stem = |file| (file.display().split_on("/").last() ?? "").split_on(".").first() ?? ""

title : Str, Str -> Str
title = |state, protocol| "${protocol}.${Model.variable(state)}.else"

section : Str, Str, Str -> Try(Str, [NotFound])
section = |state, protocol, blueprint| blueprint.split_first("\"${title(state, protocol)}\"").map_ok(|x| x.after)

hash_in : List(Play.Script), Str -> List(U8)
hash_in = |scripts, name| scripts.find_first(|s| s.name == name).map_ok(|s| s.hash) ?? []

# The validator with the same name. Its parameter `loan_hash` is the hash of the validator `loan`.
replaced : Lower.Script, Str, Str, List(Lower.Script) -> Lower.Program
replaced = |s, protocol, blueprint, all| {
    before_code = (section(s.kind.name, protocol, blueprint) ?? "").split_first("\"compiledCode\": \"").map_ok(|x| x) ?? { before: "", after: "" }
    declared = before_code.before.split_first("\"parameters\"").map_ok(|x| x.after.split_on("\"title\": \"").drop_first(1).map(|t| t.split_on("\"").first() ?? "")) ?? []
    code = Hex.decode(before_code.after.split_on("\"").first() ?? "") ?? []
    { arguments: declared.map(|name| HashOf(all.find_first(|o| "${Model.variable(o.kind.name)}_hash" == name).map_ok(|o| o.kind.name) ?? name)), code }
}

# Nobody pays for a transaction that is meant to be refused.
paid_fee : Play.Played -> U64
paid_fee = |p| if p.rejected { 0 } else { p.fee }

Cost : { line : U64, ok : Bool, fee : U64, cpu : U64, mem : U64 }

# What each transaction of a journey costs, and the size of all scripts.
Costs : { steps : List(Cost), bytes : U64 }

costs : Version -> Costs
costs = |{ scripts, done, .. }| {
    steps: done.map(|p| {
        paid = if p.rejected { [] } else { p.runs }
        {
            line: p.at.line,
            ok: Play.accepted(p) == !p.rejected,
            fee: paid_fee(p),
            cpu: paid.fold(0, |n, r| n + r.outcome.cost.cpu),
            mem: paid.fold(0, |n, r| n + r.outcome.cost.mem),
        }
    }),
    bytes: scripts.fold(0, |n, s| n + s.code.len()),
}

versus : Costs, Costs -> Str
versus = |ours, theirs| {
    side = |c| "${grouped(c.fee)}${if c.ok { "" } else { " (WRONG)" }} (cpu ${grouped(c.cpu)}, mem ${grouped(c.mem)})"
    row = |a, b| "line ${a.line.to_str()}: vow ${side(a)}  aiken ${side(b)}${if a.fee > b.fee { "  MORE" } else { "" }}"
    total = |all| {
        sum = |f| all.steps.fold(0.U64, |n, c| n + f(c)).to_str()
        "${sum(|c| c.fee)} ${sum(|c| c.cpu)} ${sum(|c| c.mem)} ${all.bytes.to_str()}"
    }
    List.map2(ours.steps, theirs.steps, row).append("total ${total(ours)} ${total(theirs)}")->Str.join_with("\n")
}
