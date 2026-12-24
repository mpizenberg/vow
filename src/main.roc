app [main!] { pf: platform "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst" }

import pf.OsStr
import pf.Path
import pf.Stderr
import pf.Stdout
import Attack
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
            text = read!(blueprint)?
            ours = played!(file, story, [], |_, scripts, done| costs(scripts, done))?
            theirs = played!(file, story, [text], |_, scripts, done| costs(scripts, done))?
            match (ours, theirs) {
                (Ok(a), Ok(b)) => Ok(versus(a, b))
                (Err(e), _) | (_, Err(e)) => Err(e)
            }
        }
        # The redeemers that each script takes.
        ["layout", file, story] => played!(file, story, [], layout)?
        # Every altered transaction must get the same verdict from both versions.
        ["attack", file, story, blueprint] => {
            text = read!(blueprint)?
            played!(file, story, [], |params, scripts, done| attack(params, scripts, done, stem(file), text))?
        }
        # What the scripts let an attacker change, to be reviewed by a person.
        ["accepted", file, story] => played!(file, story, [], |_, _, done| {
            done.map(|p| {
                found = Attack.disagreements(p, |_, code| code)
                "line ${p.at.line.to_str()}\n  ${found.accepted->Str.join_with("\n  ")}"
            })->Str.join_with("\n")
        })?
        # Every script execution, in the input format of `measure`, and what `measure` should answer.
        ["runs", file, story] => played!(file, story, [], runs)?
        ["verdicts", file, story] => played!(file, story, [], verdicts)?
        _ => {
            Stderr.line!("usage: vow check PROTOCOL | vow play PROTOCOL JOURNEY") ? |_| Exit(2)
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

played! : OsStr, OsStr, List(Str), (List(Data), List(Lower.Script), List(Play.Played) -> a) => Try(Try(a, (Str, Syntax.Error)), [Exit(I32)])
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
        scripts = blueprint.fold(compiled, |all, text| all.fold([], |before, s| before.append(replaced(s, stem(file), text, params, before))))
        done = in_story(Play.play(syntax, protocol, params, scripts, journey))?
        Ok(show(params, scripts, done))
    }
    Ok(go())
}

check : Str -> Try(Str, Syntax.Error)
check = |source| {
    syntax = Parser.parse(source)?
    judged = Promise.judge(syntax, Tighten.checked(Elab.protocol(syntax)?)?)?
    Ok(judged.map(|v| match v.verdict {
        Proved => "${v.name}: proved"
        Assumed(text) => "${v.name}: assumed, ${text}"
        Broken(place, numbers, rule) => {
            replay = if numbers.is_empty() or rule.is_err() { "" } else { " `vow counterexample` gives a transaction that does it." }
            "${v.name}: NOT PROVED for ${place}${if numbers.is_empty() { "" } else { ", for example with ${story(numbers)}." }}${replay}"
        }
    })->Str.join_with("\n"))
}

# Numbers of a counterexample, in the words of the source.
story : List((Str, Int)) -> Str
story = |numbers| {
    after = |name| numbers.find_first(|(n, _)| n == "final ${name}").map_ok(|(_, x)| x)
    told = numbers.drop_if(|(n, _)| n.starts_with("final ") or n.contains("seal of ")).map(|(n, x)| match after(n) {
        Ok(y) => "${n} going from ${x.to_str()} to ${y.to_str()}"
        Err(_) => "${n} = ${x.to_str()}"
    })
    told->Str.join_with(", ")
}

counterexample : Str, Str -> Try(Str, Syntax.Error)
counterexample = |source, promise| {
    syntax = Parser.parse(source)?
    checked = Tighten.checked(Elab.protocol(syntax)?)?
    at = { line: 1, col: 1 }
    judged = Promise.judge(syntax, checked)?.find_first(|v| v.name == promise) ? |_| { at, message: "There is no promise `${promise}`." }
    match judged.verdict {
        Broken(_, [_, ..] as numbers, Ok(rule)) => Ok(runs([], [], [Play.example(syntax, checked, rule, numbers)?]))
        _ => Err({ at, message: "I have no transaction that breaks `${promise}`." })
    }
}

rules : Str -> Try(Str, Syntax.Error)
rules = |source| {
    checked = Tighten.checked(Elab.protocol(Parser.parse(source)?)?)?
    Ok(checked.spends.concat(checked.creates).map(show_rule)->Str.join_with("\n\n"))
}

# Scripts with the redeemers they take.
layout : List(Data), List(Lower.Script), List(Play.Played) -> Str
layout = |_, scripts, _| scripts.map(|s| {
    cases = |list| list.map(|c| "  ${c.rule.name}: [${c.hints->Str.join_with(", ")}]\n")->Str.join_with("")
    "${s.kind.name} ${Hex.encode(s.hash)}\n${cases(s.spends)}${if s.mints.is_empty() { "" } else { " mint\n${cases(s.mints)}" }}"
})->Str.join_with("\n")

show_rule : Rule.Rule -> Str
show_rule = |r| {
    line = |l| "${l.asset.key}: ${l.amount.to_str()}"
    ["${r.kind}: ${r.name}", "  hints ${r.hints->Str.join_with(", ")}"]
        .concat(r.facts.map(|f| "  fact ${Model.Fact.to_str(f)}"))
        .concat(r.changes.map(|c| "  change ${line(c)}"))
        .concat(r.payments.map(|p| "  pays ${p.lines.map(line)->Str.join_with(", ")}"))
        ->Str.join_with("\n")
}

report : List(Data), List(Lower.Script), List(Play.Played) -> Str
report = |_, scripts, done| {
    sizes = scripts.map(|s| "${s.kind.name} ${s.code.len().to_str()} bytes")->Str.join_with(", ")
    lines = done.map(|p| {
        cpu = p.runs.fold(0, |n, r| n + r.outcome.cost.cpu)
        mem = p.runs.fold(0, |n, r| n + r.outcome.cost.mem)
        verdict = if Play.accepted(p) == !p.rejected { "" } else { "  UNEXPECTED: ${p.runs.map(|r| "${r.kind} ${Str.inspect(r.outcome.result)}")->Str.join_with(", ")}" }
        "line ${p.at.line.to_str()}: fee ${p.fee.to_str()}, ${p.size.to_str()} bytes, cpu ${cpu.to_str()}, mem ${mem.to_str()}${verdict}"
    })
    [sizes].concat(lines).append("total fee ${done.fold(0, |n, p| n + p.fee).to_str()}")->Str.join_with("\n")
}

runs : List(Data), List(Lower.Script), List(Play.Played) -> Str
runs = |_, _, done| done.join_map(|p| p.runs.map(|r| "${Hex.encode(r.code)} ${Hex.encode(r.context.to_cbor())}"))->Str.join_with("\n")

verdicts : List(Data), List(Lower.Script), List(Play.Played) -> Str
verdicts = |_, _, done| done.join_map(|p| p.runs.map(|r| match r.outcome.result {
    Ok(_) => "ok ${r.outcome.cost.cpu.to_str()} ${r.outcome.cost.mem.to_str()}"
    Err(_) => "fail"
}))->Str.join_with("\n")

attack : List(Data), List(Lower.Script), List(Play.Played), Str, Str -> Str
attack = |params, scripts, done, name, blueprint| {
    # The other scripts believe they are ours, so that both see the same transactions.
    other = |kind, code| scripts.find_first(|s| s.kind.name == kind).map_ok(|s| replaced(s, name, blueprint, params, scripts.drop_if(|t| t.kind.name == s.kind.name)).code) ?? code
    results = done.map(|p| { line: p.at.line, found: Attack.disagreements(p, other) })
    results.map(|r| {
        "line ${r.line.to_str()}: ${r.found.tried.to_str()} attacks, ${r.found.accepted.len().to_str()} accepted, ${r.found.different.len().to_str()} disagreements${r.found.different.take_first(5).map(|d| "\n  ${d}")->Str.join_with("")}"
    })->Str.join_with("\n")
}

# `protocols/vault.vow` gives `vault`.
stem : OsStr -> Str
stem = |file| (file.display().split_on("/").last() ?? "").split_on(".").first() ?? ""

# The validator with the same name, applied to its parameters.
replaced : Lower.Script, Str, Str, List(Data), List(Lower.Script) -> Lower.Script
replaced = |s, protocol, blueprint, params, others| {
    section = blueprint.split_first("\"${protocol}.${Model.variable(s.kind.name)}.spend\"").map_ok(|x| x.after) ?? ""
    before_code = section.split_first("\"compiledCode\": \"").map_ok(|x| x) ?? { before: "", after: "" }
    declared = before_code.before.split_first("\"parameters\"").map_ok(|x| x.after.split_on("\"title\": \"").drop_first(1).map(|t| t.split_on("\"").first() ?? "")) ?? []
    code = Hex.decode(before_code.after.split_on("\"").first() ?? "") ?? []
    linked({ ..s, code }, declared, params, others)
}

# Gives a validator its parameters: `loan_hash` is the hash of the validator `loan`, and others are
# those of the protocol, in order.
linked : Lower.Script, List(Str), List(Data), List(Lower.Script) -> Lower.Script
linked = |s, declared, params, others| {
    given = declared.map_with_index(|name, i| match others.find_first(|o| "${Model.variable(o.kind.name)}_hash" == name) {
        Ok(o) => Data.B(o.hash)
        Err(_) => params.get(i) ?? Data.B([])
    })
    program = Uplc.from_script(s.code) ?? Uplc.Error
    applied = given.fold(program, |t, d| Uplc.App(t, Uplc.Const(Const.CData(d))))
    code = Uplc.to_script(applied)
    { ..s, code, hash: Uplc.script_hash(code) }
}

Cost : { line : U64, ok : Bool, fee : U64, cpu : U64, mem : U64 }

# What each transaction of a journey costs, and the size of all scripts.
Costs : { steps : List(Cost), bytes : U64 }

costs : List(Lower.Script), List(Play.Played) -> Costs
costs = |scripts, done| {
    # States that belong to another one share its script.
    codes = scripts.map(|s| s.code).fold([], |all, c| if all.contains(c) { all } else { all.append(c) })
    {
        steps: done.map(|p| {
            line: p.at.line,
            ok: Play.accepted(p) == !p.rejected,
            fee: p.fee,
            cpu: p.runs.fold(0, |n, r| n + r.outcome.cost.cpu),
            mem: p.runs.fold(0, |n, r| n + r.outcome.cost.mem),
        }),
        bytes: codes.fold(0, |n, c| n + c.len()),
    }
}

versus : Costs, Costs -> Str
versus = |ours, theirs| {
    side = |c| "${c.fee.to_str()}${if c.ok { "" } else { " (WRONG)" }} (cpu ${c.cpu.to_str()}, mem ${c.mem.to_str()})"
    row = |a, b| "line ${a.line.to_str()}: vow ${side(a)}  aiken ${side(b)}${if a.fee > b.fee { "  MORE" } else { "" }}"
    total = |all| {
        sum = |f| all.steps.fold(0.U64, |n, c| n + f(c)).to_str()
        "${sum(|c| c.fee)} ${sum(|c| c.cpu)} ${sum(|c| c.mem)} ${all.bytes.to_str()}"
    }
    List.map2(ours.steps, theirs.steps, row).append("total ${total(ours)} ${total(theirs)}")->Str.join_with("\n")
}
