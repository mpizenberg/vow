app [main!] { pf: platform "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst" }

import pf.OsStr
import pf.Path
import pf.Stderr
import pf.Stdout
import Attack
import Cek
import Const
import Data
import Elab
import Hex
import Int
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
        ["play", file, story] => played!(file, story, [], report)?
        # The same journey with scripts from an Aiken blueprint, whose validators are named after
        # the kinds of states.
        ["versus", file, story, blueprint] => {
            text = blueprint!(blueprint, file)?
            ours = played!(file, story, [], |scripts, done| costs(scripts, done))?
            theirs = played!(file, story, [text], |scripts, done| costs(scripts, done))?
            match (ours, theirs) {
                (Ok(a), Ok(b)) => Ok(versus(a, b))
                (Err(e), _) | (_, Err(e)) => Err(e)
            }
        }
        # The scripts, with the parameters that a journey gives.
        ["build", file, story] => {
            source = read!(file)?
            journey_text = read!(story)?
            build(source, journey_text).map_err(|e| (file.display(), e))
        }
        # Every altered transaction must get the same verdict from both versions.
        ["attack", file, story, blueprint] => {
            text = blueprint!(blueprint, file)?
            played!(file, story, [], |scripts, done| attack(scripts, done, stem(file), text))?
        }
        # What the scripts let an attacker change, to be reviewed by a person.
        ["accepted", file, story] => played!(file, story, [], |_, done| {
            done.map(|p| {
                found = Attack.disagreements(p, |_, code| code)
                "line ${p.at.line.to_str()}\n  ${found.accepted->Str.join_with("\n  ")}"
            })->Str.join_with("\n")
        })?
        # Every script execution of a journey and of the attacks on it, in the input format of
        # `measure`, and what `measure` should answer.
        ["runs", file, story] => played!(file, story, [], |_, done| runs(attacked(done)))?
        ["verdicts", file, story] => played!(file, story, [], |_, done| verdicts(attacked(done)))?
        _ => {
            Stderr.line!("Usage: vow check PROTOCOL, vow play PROTOCOL JOURNEY, vow build PROTOCOL JOURNEY. docs/reference.md lists all commands.") ? |_| Exit(2)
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

played! : OsStr, OsStr, List(Str), (List(Lower.Script), List(Play.Played) -> a) => Try(Try(a, (Str, Syntax.Error)), [Exit(I32)])
played! = |file, story, blueprint, show| {
    source = read!(file)?
    journey_text = read!(story)?
    in_source = |r| r.map_err(|e| (file.display(), e))
    in_story = |r| r.map_err(|e| (story.display(), e))
    go = || {
        syntax = in_source(Parser.parse(source))?
        protocol = in_source(Elab.protocol(syntax))?
        journey = in_story(Parser.journey(journey_text))?
        params = in_story(Play.params(syntax, journey))?
        compiled = in_source(Lower.scripts(in_source(Tighten.checked(protocol))?, params))?
        scripts = blueprint.fold(compiled, |all, text| all.fold([], |before, s| before.append(replaced(s, stem(file), text, before))))
        done = in_story(Play.play(syntax, protocol, params, scripts, journey))?
        Ok(show(scripts, done))
    }
    Ok(go())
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
    Ok(judged.map(|v| match v.verdict {
        Proved => "${v.name}: proved"
        ProvedFor(kind) => "${v.name}: proved for every `${kind}` that passes its test"
        Assumed(text) => "${v.name}: assumed, ${text}"
        Broken(place, numbers, rule) => {
            shown = if numbers.is_empty() { "" } else { ", for example with ${story(numbers)}" }
            "${v.name}: NOT PROVED for ${place}${shown}.${evidence(numbers, rule)}"
        }
        Recounted(place, numbers, rule) => "${v.name}: NOT PROVED for ${place}.${evidence(numbers, Ok(rule))}"
    })->Str.join_with("\n"))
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
        Broken(_, [_, ..] as numbers, Ok(rule)) | Recounted(_, numbers, rule) => breaking(syntax, checked, rule, numbers).map_ok(|p| runs([p]))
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

build : Str, Str -> Try(Str, Syntax.Error)
build = |source, journey_text| {
    syntax = Parser.parse(source)?
    checked = Tighten.checked(Elab.protocol(syntax)?)?
    params = Play.params(syntax, Parser.journey(journey_text)?)?
    manifest(syntax, checked, Lower.scripts(checked, params)?)
}

rules : Str -> Try(Str, Syntax.Error)
rules = |source| {
    checked = Tighten.checked(Elab.protocol(Parser.parse(source)?)?)?
    Ok(checked.spends.concat(checked.creates).map(|r| show_rule(checked.protocol, r))->Str.join_with("\n\n"))
}

# Everything a transaction builder needs, and what is known about the protocol.
manifest : Syntax.Protocol, Tighten.Checked, List(Lower.Script) -> Try(Str, Syntax.Error)
manifest = |syntax, checked, scripts| {
    judged = Promise.judge(syntax, checked)?
    text = |t| "\"${t.replace_each("\\", "\\\\").replace_each("\"", "\\\"")}\""
    object = |fields| "{ ${fields.map(|(k, v)| "${text(k)}: ${v}")->Str.join_with(", ")} }"
    cases = |list| list_of(list.map_with_index(|c, i| object([
        ("action", text(c.rule.name)),
        ("tag", if list.len() == 1 { "null" } else { i.to_str() }),
        ("redeemer", list_of(c.hints.map(|h| text(hint_meaning(h))), 0)),
    ])), 8)
    script = |s| object([
        ("states", list_of(scripts.keep_if(|t| t.hash == s.hash).map(|t| text(t.kind.name)), 0)),
        ("hash", text(Hex.encode(s.hash))),
        ("code", text(Hex.encode(s.code))),
        ("spend", cases(s.spends)),
        ("mint", cases(s.mints)),
    ])
    # Programs to run on an output, as a script sees it, before using it.
    tests = scripts.join_map(|s| s.test.map_ok(|code| [object([("state", text(s.kind.name)), ("code", text(Hex.encode(code)))])]) ?? [])
    promise = |v| object(match v.verdict {
        Proved => [("name", text(v.name)), ("status", text("proved"))]
        ProvedFor(kind) => [("name", text(v.name)), ("status", text("proved")), ("for", text("every `${kind}` that passes its test"))]
        Assumed(why) => [("name", text(v.name)), ("status", text("assumed")), ("because", text(why))]
        Broken(place, _, _) | Recounted(place, _, _) => [("name", text(v.name)), ("status", text("not proved")), ("breaks", text(place))]
    })
    Ok(
        \\{
        \\  "protocol": ${text(syntax.name)},
        \\  "plutus": "V3, protocol version 11",
        \\  "scripts": ${list_of(distinct(scripts).map(script), 4)},
        \\  "tests": ${list_of(tests, 4)},
        \\  "promises": ${list_of(judged.map(promise), 4)},
        \\  "assumptions": ${list_of(assumptions(syntax, checked).map(text), 4)}
        \\}
    )
}

# States that belong to another one share its script.
distinct : List(Lower.Script) -> List(Lower.Script)
distinct = |scripts| scripts.fold([], |all, s| if all.any(|t| t.hash == s.hash) { all } else { all.append(s) })

list_of : List(Str), U64 -> Str
list_of = |items, indent| {
    line = "\n${Str.repeat(" ", indent)}"
    if indent == 0 or items.is_empty() { "[${items->Str.join_with(", ")}]" } else { "[${line}${items->Str.join_with(",${line}")}\n${Str.repeat(" ", indent - 2)}]" }
}

# What no script of the protocol can check.
assumptions : Syntax.Protocol, Tighten.Checked -> List(Str)
assumptions = |syntax, checked| {
    pays = checked.spends.any(|r| !r.payments.is_empty())
    facts = syntax.actions.join_map(|a| a.body.join_map(|s| match s.what {
        Given(name, _, from) => ["`${a.name}` believes what the holder of `${from.show()}` publishes as `${name}`"]
        _ => []
    }))
    shared = if pays { ["Another contract in the same transaction may count a payment of this protocol as its own"] } else { [] }
    # No script runs when these are created.
    unchecked = checked.protocol.kinds.drop_if(Tighten.is_checked).map(|k| if Tighten.test(checked.protocol, k).is_ok() {
        "Anyone can lock assets in a new `${k.name}` with any fields, so whoever uses one runs its test first"
    } else {
        "Whoever locks assets in a new `${k.name}` chooses fields that make sense, because nothing checks them"
    })
    shared.concat(["The issuers of the assets don't freeze or seize them"]).concat(unchecked).concat(facts)
}

hint_meaning : Str -> Str
hint_meaning = |hint| match hint.split_on(":") {
    ["own"] => "input of the state"
    ["next"] => "output that continues the state"
    ["side"] => "input of the other state that ends"
    ["whole"] => "input of the state it belongs to"
    ["turn"] => "redeemer of the state it belongs to"
    ["seed"] => "input that makes the new state unique"
    ["new"] => "output of the new state"
    ["sign", _] => "signature, or withdrawal of the script that approves"
    ["sign", _, "who", _] => "member of the group"
    ["sign", _, "challenge"] => "challenge of the proof, a hash of the points, the nonce and the signer"
    ["sign", _, "answer"] => "answer of the proof: the nonce minus the challenge times the secret"
    ["sign", _, _] => "signature of the member"
    ["pay", k] => "output of payment ${k}"
    ["paid", _] => "any output for someone that a new state names"
    ["ref", name] => "reference input that states `${name}`"
    ["arg", name, _] => "value of `${name}`"
    _ => "value of `${hint}`"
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

# A person who must get the rest is part of what a script checks.
expect rules("protocol P\n\nstate Deal(buyer: Party, seller: Owner)\n\nrefund by seller\n  deal -> buyer : rest\n") == Ok("Deal: refund\n  no hints\n  fact approved by deal.seller\n  pays rest to deal.buyer")

report : List(Lower.Script), List(Play.Played) -> Str
report = |scripts, done| {
    sizes = scripts.map(|s| "${s.kind.name} ${grouped(s.code.len())} bytes")->Str.join_with(", ")
    lines = done.map(|p| {
        cpu = p.runs.fold(0, |n, r| n + r.outcome.cost.cpu)
        mem = p.runs.fold(0, |n, r| n + r.outcome.cost.mem)
        failed = Play.refusals(p)
        verdict = if failed.is_empty() {
            if p.rejected { "  UNEXPECTED: accepted" } else { "" }
        } else {
            prefix = if p.rejected { "" } else { "UNEXPECTED: " }
            "  ${prefix}rejected by ${failed->Str.join_with(", ")}"
        }
        unfit = if !failed.is_empty() and !p.runs.is_empty() and Play.accepted({ ..p, tests: [] }) { "  UNEXPECTED: leaves a state that fails its test" } else { "" }
        fooled = p.tests.join_map(|t| Attack.impostors(t.context, scripts.find_first(|s| s.kind.name == t.kind).map_ok(|s| s.kind.head.len()) ?? 0).keep_if(|x| Play.test(t.kind, t.code, x.data).outcome.result.is_ok()).map(|x| "  UNEXPECTED: the test of ${t.kind} accepts ${x.what}"))->Str.join_with("")
        in_company = Play.judge(p, Attack.in_company(p.tx), |_, code| code)
        disturbed = if Play.accepted({ ..p, runs: in_company }) == Play.accepted(p) { "" } else { "  UNEXPECTED: another verdict when other contracts take part" }
        forged = Attack.forgeries(p.tx).keep_if(|v| Play.accepted({ ..p, runs: Play.judge(p, v.tx, |_, code| code) })).map(|v| "  UNEXPECTED: accepts ${v.what}")->Str.join_with("")
        stolen = if Play.accepted(p) { Attack.thefts(p).map(|what| "  UNEXPECTED: ${what} can be stolen")->Str.join_with("") } else { "" }
        "line ${p.at.line.to_str()}: fee ${grouped(p.fee)}, ${grouped(p.size)} bytes, cpu ${grouped(cpu)}, mem ${grouped(mem)}${verdict}${unfit}${fooled}${disturbed}${forged}${stolen}"
    })
    # A case that no transaction takes may never have worked.
    unused = distinct(scripts).join_map(|s| {
        taken = done.keep_if(|p| Play.accepted(p)).join_map(|p| p.runs.keep_if(|r| r.code == s.code).join_map(|r| match (r.purpose, p.tx.redeemers.find_first(|(q, _)| q == r.purpose)) {
            (Mint(_), Ok((_, Array(plans)))) => plans.drop_first(1).map(|plan| (Bool.True, plan))
            (_, Ok((_, redeemer))) => [(Bool.False, redeemer)]
            _ => []
        }))
        never = |cases, minting| cases.map_with_index(|c, i| (c, i)).keep_if(|(_, i)| !taken.any(|(m, data)| m == minting and (cases.len() == 1 or match data {
            Constr(tag, _) => tag == i
            _ => Bool.False
        }))).map(|(c, _)| "  NEVER USED: ${s.kind.name} ${c.rule.name}")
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
    { ..p, tx: v.tx, tests: [], runs: Play.judge(p, v.tx, |_, code| code) }
})))

executions : Play.Played -> List({ code : List(U8), context : Data, outcome : Cek.Outcome })
executions = |p| p.runs.map(|{ code, context, outcome, .. }| { code, context, outcome }).concat(p.tests.map(|{ code, context, outcome, .. }| { code, context, outcome }))

runs : List(Play.Played) -> Str
runs = |done| done.join_map(|p| executions(p).map(|r| "${Hex.encode(r.code)} ${Hex.encode(r.context.to_cbor())}"))->Str.join_with("\n")

verdicts : List(Play.Played) -> Str
verdicts = |done| done.join_map(|p| executions(p).map(|r| match r.outcome.result {
    Ok(_) => "ok ${r.outcome.cost.cpu.to_str()} ${r.outcome.cost.mem.to_str()}"
    Err(_) => "fail"
}))->Str.join_with("\n")

attack : List(Lower.Script), List(Play.Played), Str, Str -> Str
attack = |scripts, done, name, blueprint| {
    # The other scripts believe they are ours, so that both see the same transactions.
    other = |kind, code| scripts.find_first(|s| s.kind.name == kind).map_ok(|s| replaced(s, name, blueprint, scripts.drop_if(|t| t.kind.name == s.kind.name)).code) ?? code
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

# The validator with the same name, applied to its parameters.
replaced : Lower.Script, Str, Str, List(Lower.Script) -> Lower.Script
replaced = |s, protocol, blueprint, others| {
    before_code = (section(s.kind.name, protocol, blueprint) ?? "").split_first("\"compiledCode\": \"").map_ok(|x| x) ?? { before: "", after: "" }
    declared = before_code.before.split_first("\"parameters\"").map_ok(|x| x.after.split_on("\"title\": \"").drop_first(1).map(|t| t.split_on("\"").first() ?? "")) ?? []
    code = Hex.decode(before_code.after.split_on("\"").first() ?? "") ?? []
    linked({ ..s, code }, declared, others)
}

# Gives a validator its parameters: `loan_hash` is the hash of the validator `loan`.
linked : Lower.Script, List(Str), List(Lower.Script) -> Lower.Script
linked = |s, declared, others| {
    given = declared.map(|name| Data.B(others.find_first(|o| "${Model.variable(o.kind.name)}_hash" == name).map_ok(|o| o.hash) ?? []))
    program = Uplc.from_script(s.code) ?? Uplc.Error
    applied = given.fold(program, |t, d| Uplc.App(t, Uplc.Const(Const.CData(d))))
    code = Uplc.to_script(applied)
    { ..s, code, hash: Uplc.script_hash(code) }
}

# Nobody pays for a transaction that is meant to be refused.
paid_fee : Play.Played -> U64
paid_fee = |p| if p.rejected { 0 } else { p.fee }

Cost : { line : U64, ok : Bool, fee : U64, cpu : U64, mem : U64 }

# What each transaction of a journey costs, and the size of all scripts.
Costs : { steps : List(Cost), bytes : U64 }

costs : List(Lower.Script), List(Play.Played) -> Costs
costs = |scripts, done| {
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
    bytes: distinct(scripts).fold(0, |n, s| n + s.code.len()),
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
