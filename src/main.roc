app [main!] { pf: platform "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst" }

import pf.OsStr
import pf.Path
import pf.Stderr
import pf.Stdout
import Attack
import Command
import Const
import Data
import Hex
import Ledger
import Lower
import Model
import Parser
import Play
import Syntax
import Uplc

main! = |args| {
    outcome = match args {
        ["rules", file] => {
            source = read!(file)?
            Command.rules(source).map_err(|e| (file.display(), e))
        }
        ["check", file] => {
            source = read!(file)?
            Command.check(source).map_err(|e| (file.display(), e))
        }
        # The scripts that accept a transaction which breaks a promise, in the input format of
        # `measure`.
        ["counterexample", file, promise] => {
            source = read!(file)?
            Command.counterexample(source, promise.display()).map_err(|e| (file.display(), e))
        }
        ["play", file, story] => played!(file, story, [], Command.report)?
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
            Command.build(source, journey_text).map_err(|e| (file.display(), e))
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
        ["runs", file, story] => played!(file, story, [], |_, done| Command.runs(attacked(done)))?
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
    change = |scripts| blueprint.fold(scripts, |all, text| all.fold([], |before, s| before.append(replaced(s, stem(file), text, before))))
    Ok(Command.played(source, journey_text, change, show).map_err(|wrong| match wrong {
        InProtocol(e) => (file.display(), e)
        InJourney(e) => (story.display(), e)
    }))
}

# Each transaction, followed by its altered versions.
attacked : List(Play.Played) -> List(Play.Played)
attacked = |done| done.join_map(|p| [p].concat(Attack.variants(p.tx).map(|v| {
    { ..p, tx: v.tx, tests: [], runs: Play.judge(p, v.tx, |_, code| code) }
})))

verdicts : List(Play.Played) -> Str
verdicts = |done| done.join_map(|p| Command.executions(p).map(|r| match r.outcome.result {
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
            fee: Command.paid_fee(p),
            cpu: paid.fold(0, |n, r| n + r.outcome.cost.cpu),
            mem: paid.fold(0, |n, r| n + r.outcome.cost.mem),
        }
    }),
    bytes: Command.distinct(scripts).fold(0, |n, s| n + s.code.len()),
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
