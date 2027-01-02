# Splits Vow source into tokens, then into declarations by indentation.

import Syntax

Lexer :: [].{
    Token : { kind : [Word, Number, Symbol, Text, End], text : Str, at : Syntax.Pos, starts_line : Bool }

    # A declaration: its first line, and the statements indented below it. Deeper lines continue
    # the statement above them.
    Block : { head : List(Lexer.Token), body : List(List(Lexer.Token)) }

    tokens : Str -> Try(List(Lexer.Token), Syntax.Error)
    tokens = |source| {
        bytes = source.to_utf8()
        var $out = []
        var $i = 0
        var $line = 1
        var $line_start = 0
        var $fresh = Bool.True
        while $i < bytes.len() {
            c = bytes.get($i) ?? 0
            at = { line: $line, col: $i - $line_start + 1 }
            if c == '\n' {
                $line = $line + 1
                $line_start = $i + 1
                $fresh = Bool.True
                $i = $i + 1
            } else if c == ' ' or c == '\r' {
                $i = $i + 1
            } else if c == '#' {
                $i = scan(bytes, $i, |x| x != '\n')
            } else {
                (kind, end) = if is_letter(c) {
                    (Word, scan(bytes, $i, |x| is_letter(x) or is_digit(x)))
                } else if is_digit(c) {
                    (Number, scan(bytes, $i, |x| is_digit(x) or x == '_'))
                } else if c == '"' {
                    close = scan(bytes, $i + 1, |x| x != '"' and x >= ' ')
                    if bytes.get(close) != Ok('"') {
                        return Err({ at, message: "This text needs a closing `\"` on the same line, and no tab or other control character before it." })
                    }
                    (Text, close + 1)
                } else {
                    pair = bytes.sublist({ start: $i, len: 2 })
                    long = ["->", "<=", ">=", "==", "!=", ":="].any(|s| s.to_utf8() == pair)
                    if !long and !"()[]{},:.=<>+-*/".to_utf8().contains(c) {
                        return Err({ at, message: "I don't know this character." })
                    }
                    (Symbol, $i + (if long { 2 } else { 1 }))
                }
                text = Str.from_utf8_lossy(bytes.sublist({ start: $i, len: end - $i }))
                $out = $out.append({ kind, text, at, starts_line: $fresh })
                $fresh = Bool.False
                $i = end
            }
        }
        Ok($out)
    }

    blocks : List(Lexer.Token) -> List(Lexer.Block)
    blocks = |all| {
        margin = all.first().map_ok(|t| t.at.col) ?? 1
        split_at(all, margin).map(|chunk| {
            line = chunk.first().map_ok(|t| t.at.line) ?? 0
            head = chunk.take_first(chunk.find_first_index(|t| t.at.line != line) ?? chunk.len())
            rest = chunk.drop_first(head.len())
            indent = rest.first().map_ok(|t| t.at.col) ?? 0
            { head, body: split_at(rest, indent) }
        })
    }
}

# Starts a new group at every line that begins at or left of the given column.
split_at : List(Lexer.Token), U64 -> List(List(Lexer.Token))
split_at = |all, margin| {
    var $groups = []
    var $current = []
    for t in all {
        if t.starts_line and t.at.col <= margin and !$current.is_empty() {
            $groups = $groups.append($current)
            $current = []
        }
        $current = $current.append(t)
    }
    if $current.is_empty() { $groups } else { $groups.append($current) }
}

scan : List(U8), U64, (U8 -> Bool) -> U64
scan = |bytes, start, accepts| {
    var $i = start
    while $i < bytes.len() and accepts(bytes.get($i) ?? 0) {
        $i = $i + 1
    }
    $i
}

is_letter : U8 -> Bool
is_letter = |c| (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_'

is_digit : U8 -> Bool
is_digit = |c| c >= '0' and c <= '9'

expect {
    source = "state A holds x\n\nact(n) by b\n  p -> q : n x,\n    rounding for p\n  q -> p : 1_0 y\n"
    match Lexer.tokens(source) {
        Ok(all) => Lexer.blocks(all).map(|b| (b.head.len(), b.body.map(List.len))) == [(4, []), (6, [10, 6])]
        Err(_) => Bool.False
    }
}

# What people write in a text can be shown anywhere, as it is.
expect {
    accepts = |text| Lexer.tokens(text).is_ok()
    accepts("a \"b c é\"\n") and !["a \"b", "a \"b\nc\"", "a \"b\tc\"", "a \"b\u(1)c\""].any(accepts)
}
