app [main!] { pf: platform "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst" }

import pf.OsStr
import pf.Path
import pf.Stderr
import pf.Stdout
import Data
import Elab
import Hex
import Ledger
import Lower
import Model
import Parser
import Play
import Rule
import Syntax

main! = |args| {
    outcome = match args {
        ["rules", file] => {
            source = read!(file)?
            rules(source).map_err(|e| (file.display(), e))
        }
        ["play", file, story] => played!(file, story, report)?
        # Every script execution, in the input format of `measure`, with the verdict it should give.
        ["runs", file, story] => played!(file, story, runs)?
        _ => {
            Stderr.line!("usage: vow rules PROTOCOL | vow play PROTOCOL JOURNEY | vow runs PROTOCOL JOURNEY") ? |_| Exit(2)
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

played! : OsStr, OsStr, (List(Lower.Script), List(Play.Played) -> Str) => Try(Try(Str, (Str, Syntax.Error)), [Exit(I32)])
played! = |file, story, show| {
    source = read!(file)?
    journey_text = read!(story)?
    in_source = |r| r.map_err(|e| (file.display(), e))
    in_story = |r| r.map_err(|e| (story.display(), e))
    go = || {
        syntax = in_source(Parser.parse(source))?
        protocol = in_source(Elab.protocol(syntax))?
        journey = in_story(Parser.journey(journey_text))?
        params = in_story(Play.params(syntax, journey))?
        scripts = in_source(Lower.scripts(protocol, params))?
        done = in_story(Play.play(syntax, protocol, params, scripts, journey))?
        Ok(show(scripts, done))
    }
    Ok(go())
}

rules : Str -> Try(Str, Syntax.Error)
rules = |source| {
    protocol = Elab.protocol(Parser.parse(source)?)?
    all = protocol.kinds.map_try(|k| {
        spent = Rule.spending(protocol, k)?
        made = Rule.creating(protocol, k)?
        Ok(spent.concat(made))
    })?
    Ok(all.join().map(show_rule)->Str.join_with("\n\n"))
}

show_rule : Rule.Rule -> Str
show_rule = |r| {
    line = |l| "${l.asset.key}: ${l.amount.to_str()}"
    ["${r.kind}: ${r.name}", "  hints ${r.hints->Str.join_with(", ")}"]
        .concat(r.facts.map(|f| "  fact ${Model.Fact.to_str(f)}"))
        .concat(r.changes.map(|c| "  change ${line(c)}"))
        .concat(r.payments.map(|p| "  pays ${p.lines.map(line)->Str.join_with(", ")}"))
        ->Str.join_with("\n")
}

report : List(Lower.Script), List(Play.Played) -> Str
report = |scripts, done| {
    sizes = scripts.map(|s| "${s.kind.name} ${s.code.len().to_str()} bytes")->Str.join_with(", ")
    lines = done.map(|p| {
        cpu = p.runs.fold(0, |n, r| n + r.outcome.cost.cpu)
        mem = p.runs.fold(0, |n, r| n + r.outcome.cost.mem)
        verdict = if Play.accepted(p) == !p.rejected { "" } else { "  UNEXPECTED: ${p.runs.map(|r| "${r.kind} ${Str.inspect(r.outcome.result)}")->Str.join_with(", ")}" }
        "line ${p.at.line.to_str()}: fee ${p.fee.to_str()}, ${p.size.to_str()} bytes, cpu ${cpu.to_str()}, mem ${mem.to_str()}${verdict}"
    })
    [sizes].concat(lines).append("total fee ${done.fold(0, |n, p| n + p.fee).to_str()}")->Str.join_with("\n")
}

runs : List(Lower.Script), List(Play.Played) -> Str
runs = |_, done| done.join_map(|p| p.runs.map(|r| "${Hex.encode(r.code)} ${Hex.encode(r.context.to_cbor())}"))->Str.join_with("\n")
