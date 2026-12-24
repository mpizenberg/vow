app [main!] { pf: platform "https://github.com/roc-lang/basic-cli/releases/download/0.29.0/9WyaGWRAjfxQYBS6Q1BkXR3F1mauDvLUzQDaQmLVAWWC.tar.zst" }

import pf.Path
import pf.Stdout
import Data
import Elab
import Lower
import Uplc
import Model
import Parser
import Rule
import Syntax

main! = |args| match args {
    ["scripts", file] => {
        source = Path.read_utf8!(Path.from_os_str(file)) ? |_| Failed("I can't read ${file.display()}.")
        text = scripts(source) ? |e| Failed("${file.display()}:${e.at.line.to_str()}:${e.at.col.to_str()}: ${e.message}")
        Stdout.line!(text) ? |_| Failed("I can't print.")
        Ok({})
    }
    ["rules", file] => {
        path = file.display()
        source = Path.read_utf8!(Path.from_os_str(file)) ? |_| Failed("I can't read ${path}.")
        text = rules(source) ? |e| Failed("${path}:${e.at.line.to_str()}:${e.at.col.to_str()}: ${e.message}")
        Stdout.line!(text) ? |_| Failed("I can't print.")
        Ok({})
    }
    _ => Err(Failed("usage: vow rules FILE"))
}

rules : Str -> Try(Str, Syntax.Error)
rules = |source| {
    protocol = Elab.protocol(Parser.parse(source)?)?
    all = protocol.kinds.map_try(|k| {
        spent = Rule.spending(protocol, k)?
        made = Rule.creating(protocol, k)?
        Ok(spent.concat(made))
    })?
    Ok(all.join().map(show)->Str.join_with("\n\n"))
}

show : Rule.Rule -> Str
show = |r| {
    line = |l| "${l.asset.key}: ${l.amount.to_str()}"
    ["${r.kind}: ${r.name}", "  hints ${r.hints->Str.join_with(", ")}"]
        .concat(r.facts.map(|f| "  fact ${Model.Fact.to_str(f)}"))
        .concat(r.changes.map(|c| "  change ${line(c)}"))
        .concat(r.payments.map(|p| "  pays ${p.lines.map(line)->Str.join_with(", ")}"))
        ->Str.join_with("\n")
}

scripts : Str -> Try(Str, Syntax.Error)
scripts = |source| {
    protocol = Elab.protocol(Parser.parse(source)?)?
    params = List.repeat(Data.B([1, 2, 3]), 4).concat([Data.int(3), Data.int(1000)])
    all = Lower.scripts(protocol, params)?
    Ok(all.map(|s| {
        cases = |list| list.map(|c| "  ${c.rule.name} [${c.hints->Str.join_with(", ")}]")->Str.join_with("\n")
        text = Uplc.from_script(s.code).map_ok(Uplc.to_text) ?? ""
        "${s.kind.name}: ${s.code.len().to_str()} bytes\n${cases(s.spends)}\n${cases(s.mints)}\n${text}"
    })->Str.join_with("\n\n"))
}
