# Reads Vow source into a syntax tree.

import Int
import Lexer
import Syntax

Parser :: [].{
    parse : Str -> Try(Syntax.Protocol, Syntax.Error)
    parse = |source| {
        all = Lexer.blocks(Lexer.tokens(source)?)
        header = all.first().map_ok(|b| b.head.concat(b.body.join())) ?? []
        (_, c1) = word(start(header), "protocol")?
        (name, c2) = name_token(c1, "the protocol's name")?
        (params, c3) = if peek(c2) == "(" { fields(c2)? } else { ([], c2) }
        (rules, c4) = if peek(c3) == "where" { clause_list(skip(c3))? } else { ([], c3) }
        done(c4)?
        blank = { name, params, rules, types: [], states: [], claims: [], lets: [], actions: [], promises: [] }
        all.drop_first(1).fold_try(blank, declaration)
    }

    journey : Str -> Try(Syntax.Journey, Syntax.Error)
    journey = |source| {
        lines = Lexer.blocks(Lexer.tokens(source)?).map(|b| start(b.head.concat(b.body.join())))
        lines.fold_try({ givens: [], events: [] }, |j, c| if peek(c) == "given" {
            (name, c1) = name_token(skip(c), "a parameter")?
            (_, c2) = word(c1, "=")?
            (value, end) = literal(c2)?
            done(end)?
            Ok({ ..j, givens: j.givens.append({ name, value, at: token(c).at }) })
        } else {
            e = event(c)?
            Ok({ ..j, events: j.events.append(e) })
        })
    }
}

Cursor : { tokens : List(Lexer.Token), next : U64 }

Got(a) : Try((a, Cursor), Syntax.Error)

start : List(Lexer.Token) -> Cursor
start = |tokens| { tokens, next: 0 }

token : Cursor -> Lexer.Token
token = |c| match c.tokens.get(c.next) {
    Ok(t) => t
    Err(_) => {
        at = match c.tokens.last() {
            Ok(t) => { ..t.at, col: t.at.col + t.text.count_utf8_bytes() }
            Err(_) => { line: 1, col: 1 }
        }
        { kind: End, text: "", at, starts_line: Bool.False }
    }
}

peek : Cursor -> Str
peek = |c| token(c).text

skip : Cursor -> Cursor
skip = |c| { ..c, next: c.next + 1 }

fail : Cursor, Str -> Try(_, Syntax.Error)
fail = |c, message| Err({ at: token(c).at, message })

# Consumes an exact word or symbol.
word : Cursor, Str -> Got({})
word = |c, text| if peek(c) == text {
    Ok(({}, skip(c)))
} else {
    found = if peek(c) == "" { "the line ends" } else { "I found `${peek(c)}`" }
    fail(c, "I expected `${text}` here, but ${found}.")
}

done : Cursor -> Try({}, Syntax.Error)
done = |c| if token(c).kind == End { Ok({}) } else { fail(c, "I don't understand `${peek(c)}` here.") }

name_token : Cursor, Str -> Got(Str)
name_token = |c, what| if token(c).kind == Word { Ok((peek(c), skip(c))) } else { fail(c, "I expected ${what} here.") }

number_token : Cursor -> Got(Int)
number_token = |c| {
    text = peek(c).replace_each("_", "")
    if token(c).kind == Number {
        n = Int.from_digits(text) ? |_| { at: token(c).at, message: "This number is malformed." }
        Ok((n, skip(c)))
    } else {
        fail(c, "I expected a number here.")
    }
}

separated : Cursor, (Cursor -> Got(a)) -> Got(List(a))
separated = |c, item| separated_by(c, ",", item)

separated_by : Cursor, Str, (Cursor -> Got(a)) -> Got(List(a))
separated_by = |c, between, item| {
    (first, after) = item(c)?
    var $items = [first]
    var $c = after
    while peek($c) == between {
        (next, end) = item(skip($c))?
        $items = $items.append(next)
        $c = end
    }
    Ok(($items, $c))
}

parenthesized : Cursor, (Cursor -> Got(a)) -> Got(List(a))
parenthesized = |c, item| {
    (_, c1) = word(c, "(")?
    if peek(c1) == ")" {
        return Ok(([], skip(c1)))
    }
    (items, c2) = separated(c1, item)?
    (_, c3) = word(c2, ")")?
    Ok((items, c3))
}

# ---- declarations ----

declaration : Syntax.Protocol, Lexer.Block -> Try(Syntax.Protocol, Syntax.Error)
declaration = |p, block| {
    # Only an action is made of statements. Everything else reads as one line.
    whole = start(block.head.concat(block.body.join()))
    c = skip(whole)
    at = token(whole).at
    match peek(whole) {
        "state" => {
            s = state(c, at)?
            Ok({ ..p, states: p.states.append(s) })
        }
        "claim" => {
            (name, c1) = name_token(c, "the claim's name")?
            (_, c2) = word(c1, "of")?
            (of, c3) = name_token(c2, "a state")?
            (called, c4) = if peek(c3) == "as" {
                (e, end) = exp(skip(c3))?
                (Ok(e), end)
            } else {
                (Err(Hashed), c3)
            }
            done(c4)?
            Ok({ ..p, claims: p.claims.append({ name, of, called, at }) })
        }
        "type" => {
            (name, c1) = name_token(c, "the type's name")?
            (parts, c2) = fields(c1)?
            done(c2)?
            Ok({ ..p, types: p.types.append({ name, fields: parts, at }) })
        }
        "let" => {
            (name, c1) = name_token(c, "a name")?
            (params, c2) = if peek(c1) == "(" { parenthesized(c1, |x| name_token(x, "a name"))? } else { ([], c1) }
            (_, c3) = word(c2, "=")?
            (body, c4) = exp(c3)?
            done(c4)?
            Ok({ ..p, lets: p.lets.append({ name, params, body, at }) })
        }
        "promise" => {
            (name, c1) = name_token(c, "the promise's name")?
            (_, c2) = word(c1, ":")?
            claim = vow(c2)?
            Ok({ ..p, promises: p.promises.append({ name, claim, at }) })
        }
        _ => {
            a = action(block, at)?
            Ok({ ..p, actions: p.actions.append(a) })
        }
    }
}

fields : Cursor -> Got(List(Syntax.Param))
fields = |c| parenthesized(c, field)

field : Cursor -> Got(Syntax.Param)
field = |c| {
    (name, c1) = name_token(c, "a name")?
    (_, c2) = word(c1, ":")?
    (type, c3) = type_exp(c2)?
    Ok(({ name, type, at: token(c).at }, c3))
}

type_exp : Cursor -> Got(Syntax.Type)
type_exp = |c| {
    (name, c1) = name_token(c, "a type")?
    if name != "List" {
        return Ok((Syntax.Type.Named(name), c1))
    }
    (_, c2) = word(c1, "<")?
    (item, c3) = type_exp(c2)?
    (_, c4) = word(c3, ">")?
    Ok((Syntax.Type.ListOf(item), c4))
}

state : Cursor, Syntax.Pos -> Try(Syntax.State, Syntax.Error)
state = |c, at| {
    (name, c1) = name_token(c, "the state's name")?
    (parts, c2) = if peek(c1) == "(" { fields(c1)? } else { ([], c1) }
    var $s = { name, fields: parts, holds: [], staked: Nobody, of: Err(Free), invariants: [], at }
    var $c = c2
    while token($c).kind != End {
        clause = if peek($c) == "," { skip($c) } else { $c }
        match peek(clause) {
            "holds" => {
                (items, end) = clause_list(skip(clause))?
                $s = { ..$s, holds: $s.holds.concat(items) }
                $c = end
            }
            "of" if $s.of.is_ok() => return fail(clause, "A state can only belong to one other.")
            "staked" if $s.staked != Nobody => return fail(clause, "Only one party can decide on the staking of a state.")
            "of" => {
                (whole, end) = name_token(skip(clause), "a state")?
                $s = { ..$s, of: Ok(whole) }
                $c = end
            }
            "staked" => {
                (_, c3) = word(skip(clause), "by")?
                (who, end) = name_token(c3, "a field or `anyone`")?
                $s = { ..$s, staked: if who == "anyone" { Anyone } else { By(who) } }
                $c = end
            }
            "where" => {
                (items, end) = clause_list(skip(clause))?
                $s = { ..$s, invariants: $s.invariants.concat(items) }
                $c = end
            }
            _ => return fail(clause, "I expected `of`, `holds`, `staked by` or `where` here.")
        }
    }
    Ok($s)
}

# Expressions up to the next clause of a declaration.
clause_list : Cursor -> Got(List(Syntax.Exp))
clause_list = |c| {
    (first, after) = exp(c)?
    var $items = [first]
    var $c = after
    while peek($c) == "," and !clause_words.contains(peek(skip($c))) {
        (next, end) = exp(skip($c))?
        $items = $items.append(next)
        $c = end
    }
    Ok(($items, $c))
}

clause_words : List(Str)
clause_words = ["holds", "staked", "where", "before", "after", "alone", "rounding", "by"]

vow : Cursor -> Try(Syntax.Vow, Syntax.Error)
vow = |c| {
    finish = |(value, end)| {
        done(end)?
        Ok(value)
    }
    match peek(c) {
        "keeps" => {
            (e, end) = exp(skip(c))?
            finish((Keeps(e), end))
        }
        "assumes" => finish((Assumes(unquoted(skip(c))), skip(skip(c))))
        "never" => {
            if peek(skip(c)) == "lowers" {
                (e, end) = exp(skip(skip(c)))?
                return finish((OnlyLower([], e), end))
            }
            (a, c1) = name_token(skip(c), "an action")?
            (_, c2) = word(c1, "with")?
            (b, end) = name_token(c2, "an action")?
            finish((NeverBoth(a, b), end))
        }
        "only" => {
            (names, c1) = separated(skip(c), |x| name_token(x, "an action"))?
            (e, end) = exp(skip(c1))?
            match peek(c1) {
                "lower" | "lowers" => finish((OnlyLower(names, e), end))
                "move" | "moves" => finish((OnlyMove(names, e), end))
                _ => fail(c1, "I expected `lower` or `move` here.")
            }
        }
        name if peek(skip(c)) == "->" => {
            (who, c1) = path(skip(skip(c)))?
            (amount, c2) = amount_after(c1)?
            (each, end) = each_of(c2)?
            finish((Pays(name, who, amount, each), end))
        }
        _ => {
            (who, c1) = exp(c)?
            (_, c2) = word(c1, "can")?
            (name, c3) = name_token(c2, "an action")?
            (args, c4) = if peek(c3) == "(" { parenthesized(c3, exp)? } else { ([], c3) }
            if peek(c4) == "when" {
                (conditions, end) = separated(skip(c4), exp)?
                finish((Can(who, name, args, conditions), end))
            } else {
                finish((Can(who, name, args, []), c4))
            }
        }
    }
}

# ---- actions ----

action : Lexer.Block, Syntax.Pos -> Try(Syntax.Action, Syntax.Error)
action = |block, at| {
    c = start(block.head)
    (name, c1) = name_token(c, "a declaration")?
    var $a = { name, params: [], choices: [], by: [], before: [], after: [], alone: Bool.False, body: [], at }
    var $c = c1
    if peek(c1) == "(" {
        (params, end) = parenthesized(c1, |x| match peek(skip(x)) {
            "in" => {
                (choice, z) = pick(x)?
                Ok((Choice(choice), z))
            }
            ":" => {
                (f, z) = field(x)?
                Ok((Given(f), z))
            }
            _ => {
                (n, z) = name_token(x, "a name")?
                Ok((Given({ name: n, type: Syntax.Type.Named("Int"), at: token(x).at }), z))
            }
        })?
        for p in params {
            $a = match p {
                Choice(choice) => { ..$a, choices: $a.choices.append(choice) }
                Given(f) => { ..$a, params: $a.params.append(f) }
            }
        }
        $c = end
    }
    (_, c2) = word($c, "by")?
    (by, c3) = clause_list(c2)?
    $a = { ..$a, by }
    $c = c3
    while token($c).kind != End {
        clause = if peek($c) == "," { skip($c) } else { $c }
        match peek(clause) {
            "before" => {
                (items, end) = clause_list(skip(clause))?
                $a = { ..$a, before: $a.before.concat(items) }
                $c = end
            }
            "after" => {
                (items, end) = clause_list(skip(clause))?
                $a = { ..$a, after: $a.after.concat(items) }
                $c = end
            }
            "alone" => {
                $a = { ..$a, alone: Bool.True }
                $c = skip(clause)
            }
            _ => return fail(clause, "I expected `before`, `after` or `alone` here.")
        }
    }
    body = block.body.map_try(statement)?
    Ok({ ..$a, body })
}

statement : List(Lexer.Token) -> Try(Syntax.Statement, Syntax.Error)
statement = |line| {
    c = start(line)
    at = token(c).at
    ok = |(what, end)| {
        done(end)?
        Ok({ what, at })
    }
    match peek(c) {
        "require" => {
            (e, end) = exp(skip(c))?
            ok((Require(e), end))
        }
        "let" => {
            (name, c1) = name_token(skip(c), "a name")?
            (_, c2) = word(c1, "=")?
            (e, end) = exp(c2)?
            ok((Define(name, e), end))
        }
        "given" => {
            (name, c1) = name_token(skip(c), "a name")?
            (_, c2) = word(c1, ":")?
            (type, c3) = type_exp(c2)?
            (_, c4) = word(c3, "from")?
            (source, end) = exp(c4)?
            ok((Given(name, type, source), end))
        }
        _ => {
            second = peek(skip(c))
            if second == "becomes" {
                (kind, c1) = name_token(skip(skip(c)), "a state")?
                (args, end) = parenthesized(c1, arg)?
                ok((Becomes(peek(c), kind, args), end))
            } else {
                (f, end) = flow(c)?
                ok((Flow(f), end))
            }
        }
    }
}

arg : Cursor -> Got(Syntax.Arg)
arg = |c| if peek(skip(c)) == ":" {
    (name, c1) = name_token(c, "a field")?
    (value, end) = exp(skip(c1))?
    Ok(({ name: Ok(name), value }, end))
} else {
    (value, end) = exp(c)?
    Ok(({ name: Err(Positional), value }, end))
}

pick : Cursor -> Got(Syntax.Pick)
pick = |c| {
    (name, c1) = name_token(c, "a name")?
    (_, c2) = word(c1, "in")?
    (from, end) = exp(c2)?
    Ok(({ name, from }, end))
}

# `, each p in payouts`, if it is there.
each_of : Cursor -> Got(Try(Syntax.Pick, [Once]))
each_of = |c| if peek(c) == "," and peek(skip(c)) == "each" {
    (choice, end) = pick(skip(skip(c)))?
    Ok((Ok(choice), end))
} else {
    Ok((Err(Once), c))
}

flow : Cursor -> Got({ from : Syntax.End, to : Syntax.End, amount : Syntax.Amount, each : Try(Syntax.Pick, [Once]), favors : Try(Str, [Exact]) })
flow = |c| {
    (from, c1) = end_point(c)?
    (_, c2) = word(c1, "->")?
    (to, c3) = end_point(c2)?
    (amount, c4) = amount_after(c3)?
    (each, c5) = each_of(c4)?
    if peek(c5) == "," {
        (_, c6) = word(skip(c5), "rounding")?
        (_, c7) = word(c6, "for")?
        (who, end) = path(c7)?
        Ok(({ from, to, amount, each, favors: Ok(Syntax.Exp.show(who)) }, end))
    } else {
        Ok(({ from, to, amount, each, favors: Err(Exact) }, c5))
    }
}

amount_after : Cursor -> Got(Syntax.Amount)
amount_after = |c| {
    (_, start_amount) = word(c, ":")?
    if peek(start_amount) == "rest" {
        return Ok((Rest, skip(start_amount)))
    }
    (n, x) = exp(start_amount)?
    if token(x).kind == Word {
        (asset, y) = path(x)?
        Ok((Of(n, asset), y))
    } else {
        Ok((Whole(n), x))
    }
}

end_point : Cursor -> Got(Syntax.End)
end_point = |c| if peek(c) == "new" {
    (kind, c1) = name_token(skip(c), "a state")?
    (args, end) = if peek(c1) == "(" { parenthesized(c1, arg)? } else { ([], c1) }
    Ok((New(kind, args), end))
} else {
    (who, end) = path(c)?
    Ok((Party(who), end))
}

# ---- expressions, loosest operators first ----

exp : Cursor -> Got(Syntax.Exp)
exp = |c| binary(c, ["or"], |c1| binary(c1, ["and"], negation))

negation : Cursor -> Got(Syntax.Exp)
negation = |c| if peek(c) == "not" {
    (e, end) = negation(skip(c))?
    Ok((Syntax.Exp.Not(e), end))
} else {
    binary(c, ["==", "!=", "<=", ">=", "<", ">"], |c1| binary(c1, ["+", "-"], |c2| binary(c2, ["*", "/"], prefixed)))
}

binary : Cursor, List(Str), (Cursor -> Got(Syntax.Exp)) -> Got(Syntax.Exp)
binary = |c, operators, operand| {
    (first, after) = operand(c)?
    var $e = first
    var $c = after
    while operators.contains(peek($c)) and token($c).kind != Text {
        at = token($c).at
        op = peek($c)
        (right, end) = operand(skip($c))?
        $e = Syntax.Exp.Binary(op, $e, right, at)
        $c = end
    }
    Ok(($e, $c))
}

prefixed : Cursor -> Got(Syntax.Exp)
prefixed = |c| {
    at = token(c).at
    match peek(c) {
        "total" => {
            (e, end) = path(skip(c))?
            Ok((Syntax.Exp.Total(e, at), end))
        }
        "final" => {
            (e, end) = path(skip(c))?
            Ok((Syntax.Exp.Final(e, at), end))
        }
        "time" => {
            (_, c1) = word(skip(c), "since")?
            (e, end) = path(c1)?
            Ok((Syntax.Exp.Since(e, at), end))
        }
        "(" => {
            (e, c1) = exp(skip(c))?
            (_, end) = word(c1, ")")?
            dots(e, end)
        }
        _ => {
            if token(c).kind == Number {
                (n, c1) = number_token(c)?
                if peek(c1) == "of" {
                    count = n.to_u64() ? |_| { at, message: "This approval count is too large." }
                    if count == 0 { return fail(c, "Ask for at least one approval, or write `by anyone`.") }
                    if peek(skip(c1)) != "[" {
                        (group, end) = path(skip(c1))?
                        return Ok((Syntax.Exp.Listed(count, group, at), end))
                    }
                    (members, c3) = separated(skip(skip(c1)), path)?
                    (_, end) = word(c3, "]")?
                    if count > members.len() { return fail(c, "This group has too few members to approve.") }
                    return Ok((Syntax.Exp.Quorum(count, members, at), end))
                }
                Ok((Syntax.Exp.Number(n), c1))
            } else if token(c).kind == Text {
                Ok((Syntax.Exp.Text(unquoted(c)), skip(c)))
            } else {
                path(c)
            }
        }
    }
}

unquoted : Cursor -> Str
unquoted = |c| peek(c).drop_prefix("\"").drop_suffix("\"")

# A name, a call, or fields reached with dots.
path : Cursor -> Got(Syntax.Exp)
path = |c| {
    at = token(c).at
    (name, c1) = name_token(c, "an expression")?
    if peek(c1) == "(" {
        (args, end) = parenthesized(c1, exp)?
        dots(Syntax.Exp.Apply(name, args, at), end)
    } else {
        dots(Syntax.Exp.Name(name, at), c1)
    }
}

dots : Syntax.Exp, Cursor -> Got(Syntax.Exp)
dots = |inner, c| {
    var $e = inner
    var $c = c
    while peek($c) == "." {
        (f, end) = name_token(skip($c), "a field")?
        $e = Syntax.Exp.Dot($e, f, token(skip($c)).at)
        $c = end
    }
    Ok(($e, $c))
}

# ---- journeys ----

event : Cursor -> Try(Syntax.Event, Syntax.Error)
event = |c| {
    at = token(c).at
    rejected = peek(c) == "rejected"
    c1 = if rejected { skip(c) } else { c }
    (window, c2) = if peek(c1) == "at" {
        (from, x) = number_token(skip(c1))?
        (_, y) = word(x, "to")?
        (until, z) = number_token(y)?
        (_, end) = word(z, ":")?
        too_big = { at, message: "This time is too large for a journey." }
        span = { from: from.to_u64() ? |_| too_big, until: until.to_u64() ? |_| too_big }
        if span.from >= span.until { return fail(c1, "The validity interval must start before it ends.") }
        (Ok(span), end)
    } else {
        (Err(Anytime), if rejected and peek(c1) == ":" { skip(c1) } else { c1 })
    }
    (uses, c3) = separated(c2, use)?
    done(c3)?
    Ok({ at, window, rejected, uses })
}

use : Cursor -> Got(Syntax.Use)
use = |c| {
    (people, c1) = separated_by(c, "and", |x| name_token(x, "who acts"))?
    (verb, c2) = name_token(c1, "an action")?
    (what, c3) = if verb == "creates" { name_token(c2, "a state")? } else { (verb, c2) }
    (args, c4) = if peek(c3) == "(" { parenthesized(c3, literal)? } else { ([], c3) }
    (staked, c10) = if peek(c4) == "staked" { label(skip(c4), "by")? } else { (Err(NoLabel), c4) }
    (holding, c5) = if peek(c10) == "holding" { separated_by(skip(c10), "and", literal)? } else { ([], c10) }
    (on, c9) = label(c5, "on")?
    (beside, c6) = label(c9, "with")?
    (facts, c8) = if peek(c6) == "given" { separated_by(skip(c6), "and", literal)? } else { ([], c6) }
    (new, c7) = label(c8, "as")?
    Ok(({ who: people.first() ?? "", others: people.drop_first(1), what: if verb == "creates" { Creates(what, holding) } else { Does(what) }, args, facts, staked, on, beside, label: new }, c7))
}

label : Cursor, Str -> Got(Try(Str, [NoLabel]))
label = |c, keyword| if peek(c) == keyword {
    (name, end) = name_token(skip(c), "a label")?
    Ok((Ok(name), end))
} else {
    Ok((Err(NoLabel), c))
}

literal : Cursor -> Got(Syntax.Literal)
literal = |c| if peek(c) == "[" {
    if peek(skip(c)) == "]" {
        return Ok((Syntax.Literal.Many([]), skip(skip(c))))
    }
    (items, c1) = separated(skip(c), literal)?
    (_, end) = word(c1, "]")?
    Ok((Syntax.Literal.Many(items), end))
} else if token(c).kind == Number {
    (n, c1) = number_token(c)?
    (d, c2) = if peek(c1) == "/" { number_token(skip(c1))? } else { (Int.one, c1) }
    if token(c2).kind == Word and !["on", "as", "and", "given", "with"].contains(peek(c2)) {
        Ok((Syntax.Literal.Worth(n, d, peek(c2)), skip(c2)))
    } else {
        Ok((if d == Int.one { Syntax.Literal.Count(n) } else { Syntax.Literal.Part(n, d) }, c2))
    }
} else if token(c).kind == Text {
    Ok((Syntax.Literal.Text(unquoted(c)), skip(c)))
} else {
    (name, c1) = name_token(c, "a value")?
    (args, end) = if peek(c1) == "(" { parenthesized(c1, literal)? } else { ([], c1) }
    Ok((Syntax.Literal.Called(name, args), end))
}

expect {
    source =
        \\protocol Vault(asset: Asset)
        \\
        \\state Pool holds asset
        \\claim share of Pool
        \\
        \\deposit(n) by anyone, before pool.end
        \\  anywhere -> pool : n asset
        \\  pool -> anywhere : n * share.supply / pool.asset share, rounding for pool
        \\
        \\promise fair: never lowers pool.asset / share.supply
        \\promise exit: anyone can redeem(s) when s * pool.asset >= share.supply
    match Parser.parse(source) {
        Ok(p) => p.actions.len() == 1 and p.promises.len() == 2 and p.states.len() == 1 and p.actions.map(|a| a.body.len()) == [2]
        Err(_) => Bool.False
    }
}

expect match Parser.parse("protocol P\nstate S holds a b") {
    Err(e) => e == { at: { line: 2, col: 17 }, message: "I expected `of`, `holds`, `staked by` or `where` here." }
    Ok(_) => Bool.False
}

expect ["5 to 5", "6 to 5", "0 to 18446744073709551616"].all(|span| Parser.journey("at ${span}: bob open() on gift").is_err())

expect match Parser.parse("protocol P\nstate S(a: Int, b: Int)\n  where a <= 1\n  where b <= 1") {
    Ok(p) => p.states.map(|s| s.invariants.len()) == [2]
    Err(_) => Bool.False
}
