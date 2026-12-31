app [target] { star: platform "https://github.com/lukewilliamboswell/roc-star/releases/download/0.11.0/CYVGuRE8tBu5sCEK7mb8oXMksFtoehJiGtaqVx4FagCc.tar.zst" }

# Random tests of the parts that a bug would hurt most. `verify` runs them.

import star.Fuzz
import star.Star
import "../protocols/exchange.vow" as exchange : Str
import Cek
import Const
import Data
import Elab
import Example
import Expr
import Gen
import Int
import Parser
import Poly
import Prim
import Proof
import Tighten
import Uplc
import Validate

target = Star.suite([formulas, sources, proofs, arithmetic, encodings])

# ---- choices ----

on_bytes = |{ name, examples, test }| Fuzz.target_with({ name, examples, generator: Fuzz.raw_bytes, test, show: |bytes| Str.inspect(bytes) })

# The bytes of a test decide everything in it, one after the other.
Bytes : List(U8)

pick : Bytes, U64 -> (U64, Bytes)
pick = |bytes, n| match bytes {
    [b, .. as rest] => (b.to_u64() % n, rest)
    [] => (0, [])
}

several : Bytes, U64, (Bytes -> (a, Bytes)) -> (List(a), Bytes)
several = |bytes, n, one| {
    var $left = bytes
    var $found = []
    var $i = 0
    while $i < n {
        (x, rest) = one($left)
        $found = $found.append(x)
        $left = rest
        $i = $i + 1
    }
    ($found, $left)
}

small : Bytes -> (I128, Bytes)
small = |bytes| {
    (n, rest) = pick(bytes, 7)
    (n.to_i128() - 1, rest)
}

# ---- compiled formulas ----

# A context has a constructor, some numbers and a map, any of which a formula may read too far.
random_context : Bytes -> (Data, Bytes)
random_context = |bytes| {
    number = |b| {
        (n, rest) = small(b)
        (Data.int(n), rest)
    }
    entry = |b| {
        (two, rest) = several(b, 2, number)
        ((two.get(0) ?? Data.int(0), two.get(1) ?? Data.int(0)), rest)
    }
    (tag, r1) = pick(bytes, 3)
    (count, r2) = pick(r1, 6)
    (slots, r3) = several(r2, count, number)
    (size, r4) = pick(r3, 3)
    (entries, r5) = several(r4, size, entry)
    (Data.Constr(tag, [Data.Array(slots), Data.Map(entries)]), r5)
}

slots_of_context : Expr
slots_of_context = Expr.as_list(Expr.field(Expr.Context, 0))

random_number : Bytes, U64, Bool -> (Expr, Bytes)
random_number = |bytes, depth, looping| {
    (kind, rest) = pick(bytes, if depth == 0 { 3 } else { 6 })
    match kind {
        0 => {
            (n, after) = small(rest)
            (Expr.int(n), after)
        }
        1 | 2 => {
            (k, after) = pick(rest, 6)
            (if looping and k == 0 { Expr.as_int(Expr.Fst(Expr.Free("item"))) } else if looping and k == 1 { Expr.as_int(Expr.Free("plan")) } else { Expr.as_int(Expr.Item(slots_of_context, k)) }, after)
        }
        _ => {
            (a, r1) = random_number(rest, depth - 1, looping)
            (b, r2) = random_number(r1, depth - 1, looping)
            (Expr.call(if kind == 3 { Prim.add } else if kind == 4 { Prim.subtract } else { Prim.multiply }, [a, b]), r2)
        }
    }
}

random_formula : Bytes, U64, Bool -> (Expr.Formula, Bytes)
random_formula = |bytes, depth, looping| {
    (kind, rest) = pick(bytes, if depth == 0 { 3 } else { 8 })
    match kind {
        0 | 1 | 2 => {
            (a, r1) = random_number(rest, 2, looping)
            (b, r2) = random_number(r1, 1, looping)
            (if kind == 0 { Expr.same_int(a, b) } else if kind == 1 { Expr.at_most(a, b) } else { Expr.same_data(Expr.from_int(a), Expr.from_int(b)) }, r2)
        }
        3 | 4 => {
            (n, r1) = pick(rest, 4)
            (parts, r2) = several(r1, n, |b| random_formula(b, depth - 1, looping))
            (Expr.Formula.All(parts), r2)
        }
        5 | 6 => {
            (on, r1) = random_number(rest, 1, looping)
            (n, r2) = pick(r1, 3)
            (branches, r3) = several(r2, n + 2, |b| random_formula(b, depth - 1, looping))
            (Expr.Formula.Switch(if kind == 5 { Expr.tag(Expr.Context) } else { on }, branches), r3)
        }
        _ => if looping {
            (Expr.Formula.Reject, rest)
        } else {
            (body, r1) = random_formula(rest, depth - 1, Bool.True)
            (Expr.Formula.Each(Expr.as_map(Expr.field(Expr.Context, 1)), slots_of_context, body), r1)
        }
    }
}

# The script of a formula accepts what the formula accepts, and validation agrees.
formulas = on_bytes({
    name: "formulas",
    examples: [
        Fuzz.example({ name: "only constants", revision: "1", make: || [0, 0, 0, 0xdd] }),
        Fuzz.example({ name: "branches", revision: "1", make: || [5, 0, 2, 1, 3, 1, 2, 2, 0, 1, 1, 0, 4, 1, 3, 1, 2, 2, 0, 1, 1, 0, 1, 5, 1, 2, 3, 4, 5, 2, 1, 1, 2, 2] }),
    ],
    test: |bytes| {
        (formula, r1) = random_formula(bytes, 3, Bool.False)
        settled = Expr.settled(formula)
        script = Uplc.to_script(Gen.script([Expr.Context], settled))
        if !Validate.same([Expr.Context], settled, script) {
            crash "validation refuses the script of ${Str.inspect(formula)}"
        }
        (contexts, _) = several(r1, 4, random_context)
        for context in contexts {
            meant = Expr.holds(formula, |name| if name == "context" { Ok(Const.CData(context)) } else { Err(Absent) })
            done = match Uplc.from_script(script) {
                Ok(term) => Cek.run_script(term, context).result.is_ok()
                Err(_) => Bool.False
            }
            if meant != done {
                crash "the script gives ${Str.inspect(done)} for ${Str.inspect(formula)} on ${Data.to_str(context)}"
            }
        }
        Fuzz.keep
    },
})

# ---- the front end ----

# Whatever happens to a source, the compiler gives a result or a message.
sources = on_bytes({
    name: "sources",
    examples: [Fuzz.example({ name: "a digit", revision: "1", make: || [40, 1, 53] })],
    test: |bytes| {
        source = exchange.to_utf8()
        var $text = source
        for edit in bytes.chunks_of(4).take_first(4) {
            at = (edit.get(0) ?? 0).to_u64() * 7 + (edit.get(1) ?? 0).to_u64()
            cut = (edit.get(2) ?? 0).to_u64() % 12
            put = (edit.get(3) ?? 32) % 95 + 32
            $text = $text.take_first(at).append(put).concat($text.drop_first(at + cut))
        }
        match Str.from_utf8($text) {
            Ok(text) => match Parser.parse(text) {
                Ok(syntax) => match Elab.protocol(syntax) {
                    Ok(protocol) => {
                        _ = Tighten.checked(protocol)
                        Fuzz.keep
                    }
                    Err(_) => Fuzz.keep
                }
                Err(_) => Fuzz.keep
            }
            Err(_) => Fuzz.reject
        }
    },
}).with_budget([MaxInstructions(100_000_000_000)])

# ---- proofs ----

random_poly : Bytes -> (Poly, Bytes)
random_poly = |bytes| {
    term = |b| {
        (n, r1) = small(b)
        (x, r2) = pick(r1, 4)
        (y, r3) = pick(r2, 4)
        variable = |k| if k == 0 { Poly.of(1) } else { Poly.named("x${k.to_str()}") }
        (Poly.times(Poly.of(n), Poly.times(variable(x), variable(y))), r3)
    }
    (terms, rest) = several(bytes, 3, term)
    (terms.fold(Poly.zero, Poly.plus), rest)
}

# What is proved holds for every number tried, and every counterexample is one.
proofs = on_bytes({
    name: "proofs",
    examples: [Fuzz.example({ name: "a product", revision: "1", make: || [2, 1, 2, 1, 0, 0, 1, 0, 0, 2, 1, 2, 2, 1, 0, 1, 0, 0, 3, 4, 5] })],
    test: |bytes| {
        (hypotheses, r1) = several(bytes, 2, random_poly)
        (goal, r2) = random_poly(r1)
        value = |p, numbers| Poly.evaluate(p, |name| numbers.find_first(|(n, _)| n == name).map_ok(|(_, x)| x)) ?? Int.zero
        holds = |p, numbers| !value(p, numbers).is_negative()
        match Proof.find(hypotheses, goal, 3) {
            Ok(proof) => {
                if !Proof.check(hypotheses, goal, proof) {
                    crash "the checker refuses the proof"
                }
                (tries, _) = several(r2, 6, |b| several(b, 3, |c| pick(c, 9)))
                for numbers in tries {
                    named = numbers.map_with_index(|n, i| ("x${(i + 1).to_str()}", Int.of_u64(n)))
                    if hypotheses.all(|h| holds(h, named)) and !holds(goal, named) {
                        crash "proved, but false for ${Str.inspect(numbers)}"
                    }
                }
                Fuzz.keep
            }
            Err(_) => {
                numbers = Example.find(hypotheses, [goal], 200)
                all = ["x1", "x2", "x3"].map(|x| (x, numbers.find_first(|(n, _)| n == x).map_ok(|(_, k)| k) ?? Int.zero))
                if !numbers.is_empty() and (holds(goal, all) or hypotheses.any(|h| !holds(h, all))) {
                    crash "not a counterexample"
                }
                Fuzz.keep
            }
        }
    },
})

# ---- numbers and encodings ----

arithmetic = Fuzz.target_with({
    name: "arithmetic",
    examples: [Fuzz.example({ name: "a carry", revision: "1", make: || { a: -4294967296, b: 4294967295 } })],
    generator: { a: Fuzz.i64, b: Fuzz.i64 }.Fuzz,
    test: |{ a, b }| {
        (x, y) = (a.to_i128(), b.to_i128())
        (p, q) = (Int.of(x), Int.of(y))
        # Four times 64 bits, to leave the range where `Int` can use machine numbers.
        big = Int.times(Int.times(p, q), Int.times(p, q))
        same = |found, expected| found == Int.of(expected)
        (quotient, remainder) = Int.div_mod(big, q) ?? (Int.zero, Int.zero)
        fine = same(Int.plus(p, q), x + y)
            and same(Int.minus(p, q), x - y)
            and same(Int.times(p, q), x * y)
            and Int.is_lt(p, q) == (x < y)
            and Int.from_digits(p.abs().to_str()) == Ok(p.abs())
            and (y == 0 or (Int.plus(Int.times(quotient, q), remainder) == big and Int.is_lt(remainder.abs(), q.abs())))
        if fine { Fuzz.keep } else { crash "wrong arithmetic" }
    },
    show: |x| Str.inspect(x),
})

random_data : Bytes, U64 -> (Data, Bytes)
random_data = |bytes, depth| {
    (kind, rest) = pick(bytes, if depth == 0 { 2 } else { 5 })
    (n, r1) = pick(rest, 200)
    inner = |b| random_data(b, depth - 1)
    match kind {
        0 => (Data.I(Int.times(Int.of(n.to_i128() - 100), Int.of(18446744073709551557))), r1)
        1 => (Data.B(List.repeat(7, n)), r1)
        2 => {
            (items, r2) = several(r1, n % 4, inner)
            (Data.Array(items), r2)
        }
        3 => {
            (items, r2) = several(r1, n % 4, inner)
            (Data.Constr(n, items), r2)
        }
        _ => {
            (items, r2) = several(r1, n % 3, |b| {
                (k, after) = inner(b)
                (v, last) = inner(after)
                ((k, v), last)
            })
            (Data.Map(items), r2)
        }
    }
}

encodings = on_bytes({
    name: "encodings",
    examples: [Fuzz.example({ name: "nested", revision: "1", make: || [4, 2, 1, 65, 3, 130, 0, 7, 1, 0, 2, 3, 0, 1] })],
    test: |bytes| {
        (data, _) = random_data(bytes, 4)
        if Data.from_cbor(data.to_cbor()) != Ok(data) {
            crash "${Data.to_str(data)} changes when written and read again"
        }
        # Any bytes are read or refused.
        _ = Data.from_cbor(bytes)
        _ = Uplc.from_script(bytes)
        Fuzz.keep
    },
})
