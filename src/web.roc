app [main!] { pf: platform "../web/platform/main.roc" }

# The commands for a web page: a command and its texts, each after a line `=====`. The first line of the
# answer is `ok`, or says which text is wrong and where.

import Command

main! : Str => Str
main! = |request| match request.split_on("\n=====\n") {
    ["check", protocol] => answer(Command.check(protocol).map_err(|e| InProtocol(e)))
    ["rules", protocol] => answer(Command.rules(protocol).map_err(|e| InProtocol(e)))
    ["build", protocol, journey] => answer(Command.build(protocol, journey).map_err(|e| InProtocol(e)))
    ["play", protocol, journey] => answer(Command.played(protocol, journey, |scripts| scripts, Command.report))
    _ => {
        crash "The page sent something else than a command and its texts."
    }
}

answer : Try(Str, Command.Wrong) -> Str
answer = |outcome| match outcome {
    Ok(text) => "ok\n${text}"
    Err(InProtocol(e)) => "protocol ${place(e)}"
    Err(InJourney(e)) => "journey ${place(e)}"
}

place = |e| "${e.at.line.to_str()} ${e.at.col.to_str()}\n${e.message}"
