# What someone needs to use the scripts, in the format that Cardano tools share (CIP-57).

import Data
import Hex
import Int
import Ledger
import Lower
import Model
import Promise
import Rule
import Syntax
import Tighten
import Uplc

Blueprint :: [].{
    # How to use the script of a state to spend it, or as a policy. `well_formed` is the program that
    # recognizes such a state, and `Mint` has what the redeemer contains for each token.
    Validator : { name : Str, state : Str, program : Lower.Program, redeemer : Field, use : [Spend({ datum : Field, well_formed : Try(Lower.Program, [CannotTell]) }), Mint(Field)] }

    validators : Syntax.Protocol, Tighten.Checked, List(Lower.Script) -> List(Blueprint.Validator)
    validators = |syntax, { protocol, .. }, scripts| {
        validator = |s, purpose, redeemer, use| { name: "${Model.variable(syntax.name)}.${Model.variable(s.kind.name)}.${purpose}", state: s.kind.name, program: s.program, redeemer, use }
        spend = |s| {
            wanted = |origin| match origin {
                Action(r) => r.kind == s.kind.name
                Guided => s.kind.of.is_ok()
                Seals => Bool.False
            }
            validator(s, "spend", redeemer_of(syntax, protocol, s.spends, wanted), Spend({ datum: datum_of(syntax, protocol, s.kind), well_formed: s.well_formed }))
        }
        mint = |s| {
            plan = { ..redeemer_of(syntax, protocol, s.mints, |_| Bool.True), title: "${Model.variable(s.kind.name)}/Create" }
            about = "the position of this policy in what is minted, then for each of its tokens, in order, `${plan.title}`, or anything if it is burned"
            validator(s, "mint", { title: "", about, schema: Every(Refers("Data")) }, Mint(plan))
        }
        scripts.map(spend).concat(scripts.drop_if(|s| s.mints.is_empty()).map(mint))
    }

    ## Datums and redeemers of a transaction that are not as described, given the hash of the script of each state.
    surprises : List(Blueprint.Validator), (Str -> List(U8)), Ledger.Tx -> List(Str)
    surprises = |all, hash_of, tx| {
        described = |hash, fits_in| {
            own = all.keep_if(|v| hash_of(v.state) == hash)
            own.is_empty() or own.any(fits_in)
        }
        datums = tx.outputs.drop_if(|o| match (o.address.pay, o.datum) {
            (Script(hash), Ok(d)) => described(hash, |v| match v.use {
                Spend({ datum, .. }) => fits(d, datum.schema)
                Mint(_) => Bool.False
            })
            _ => Bool.True
        }).map(|_| "a datum")
        redeemers = tx.redeemers.drop_if(|(purpose, d)| match purpose {
            Spend(ref) => tx.inputs.keep_if(|i| i.ref == ref).all(|i| described(i.output.address.pay.hash(), |v| match v.use {
                Spend(_) => fits(d, v.redeemer.schema)
                Mint(_) => Bool.False
            }))
            Mint(hash) => described(hash, |v| match (v.use, d) {
                (Mint(plan), Array([I(_), .. as plans])) => plans.all(|p| p == Data.I(Int.zero) or fits(p, plan.schema))
                _ => Bool.False
            })
            Withdraw(_) => Bool.True
        }).map(|_| "a redeemer")
        datums.concat(redeemers)
    }

    show : Syntax.Protocol, Tighten.Checked, Lower.Compiled -> Try(Str, Syntax.Error)
    show = |syntax, checked, { scripts, conditions }| {
        judged = Promise.judge(syntax, checked)?
        all = Blueprint.validators(syntax, checked, scripts)
        shown = all.map(|v| show_validator(syntax, v))
        checks = conditions.map(|c| object([("title", text(c.says))].concat(show_program(syntax, c.program))))
        define = |f| (f.title, show_field({ ..f, title: "" }))
        plans = all.join_map(|v| match v.use {
            Mint(plan) => [define(plan)]
            Spend(_) => []
        })
        # Each definition only uses those before it.
        used = definitions.fold_rev(plans, |d, later| if shown.concat(checks).concat(later.map(|(_, schema)| schema)).any(|t| t.contains(text(pointer(d.title)))) { [define(d)].concat(later) } else { later })
        Ok(object([
            ("preamble", object([
                ("title", text(syntax.name)),
                ("description", text("Needs protocol version 11")),
                # A protocol has no version, but tools expect one.
                ("version", text("0.0.0")),
                ("plutusVersion", text("v3")),
            ])),
            ("validators", array(shown)),
            ("conditions", array(checks)),
            ("definitions", object(used)),
            ("promises", array(judged.map(show_promise))),
            ("assumptions", array(assumptions(syntax, checked).map(text))),
        ]))
    }
}

# `Every` is a list of any length, `Slots` one with exactly these items, and `OneOf` has constructors with their numbers.
Schema := [Integer, Bytes, Anything, Refers(Str), Every(Schema), Slots(List(Field)), OneOf(List({ name : Str, index : U64, fields : List(Field) }))]

# A piece of data, with what a reader should know about it.
Field : { title : Str, about : Str, schema : Schema }

field : Str, Str -> Field
field = |title, name| { title, about: "", schema: Refers(name) }

fits : Data, Schema -> Bool
fits = |data, schema| {
    each = |items, fields| items.len() == fields.len() and List.map2(items, fields, |d, f| fits(d, f.schema)).all(|x| x)
    match (schema, data) {
        (Anything, _) | (Integer, I(_)) | (Bytes, B(_)) => Bool.True
        (Refers(name), _) => definitions.any(|d| d.title == name and fits(data, d.schema))
        (Every(item), Array(items)) => items.all(|d| fits(d, item))
        (Slots(fields), Array(items)) => each(items, fields)
        (OneOf(all), Constr(tag, items)) => all.any(|c| c.index == tag and each(items, c.fields))
        _ => Bool.False
    }
}

# Named as Aiken names them, so that tools recognize them.
definitions : List(Field)
definitions = {
    one = |name, fields| OneOf([{ name, index: 0, fields }])
    either = |name, fields, other, others| OneOf([{ name, index: 0, fields }, { name: other, index: 1, fields: others }])
    [
        { title: "Int", about: "", schema: Integer },
        { title: "ByteArray", about: "", schema: Bytes },
        { title: "Time", about: "a moment, in milliseconds", schema: Integer },
        { title: "Duration", about: "in milliseconds", schema: Integer },
        { title: "VerificationKeyHash", about: "", schema: Bytes },
        { title: "Data", about: "anything", schema: Anything },
        { title: "cardano/address/Credential", about: "", schema: either("VerificationKey", [field("hash", "ByteArray")], "Script", [field("hash", "ByteArray")]) },
        { title: "cardano/address/StakeCredential", about: "", schema: either("Inline", [field("", "cardano/address/Credential")], "Pointer", [field("slot", "Int"), field("transaction", "Int"), field("certificate", "Int")]) },
        { title: "Option<cardano/address/StakeCredential>", about: "", schema: either("Some", [field("", "cardano/address/StakeCredential")], "None", []) },
        { title: "cardano/address/Address", about: "", schema: one("Address", [field("payment", "cardano/address/Credential"), field("staking", "Option<cardano/address/StakeCredential>")]) },
        { title: "cardano/transaction/OutputReference", about: "", schema: one("OutputReference", [field("transaction_id", "ByteArray"), field("output_index", "Int")]) },
    ]
}

# ---- datums ----

# How a value is stored. Records and amounts take several slots.
slots : Syntax.Protocol, Syntax.Type, Str -> List(Field)
slots = |source, type, path| {
    at = |suffix| if path.is_empty() { suffix } else { "${path}_${suffix}" }
    asset = [field(at("policy"), "ByteArray"), field(at("name"), "ByteArray")]
    ratio = [field(at("num"), "Int"), field(at("den"), "Int")]
    match type {
        ListOf(item) => {
            parts = slots(source, item, "")
            [{ title: path, about: "", schema: Every(match parts {
                [one] if Syntax.Type.is_plain(item) => one.schema
                _ => Slots(parts)
            }) }]
        }
        Named("Int") | Named("Time") | Named("Duration") => [field(path, Syntax.Type.to_str(type))]
        Named("Party") => [field(path, "cardano/address/Address")]
        Named("Owner") => [field(path, "cardano/address/Credential")]
        Named("Key") => [field(path, "VerificationKeyHash")]
        Named("Bytes") => [field(path, "ByteArray")]
        Named("Stealth") => [{ ..field(at("base"), "ByteArray"), about: "a point of BLS12-381 G1, compressed" }, { ..field(at("public"), "ByteArray"), about: "the base times the secret" }]
        Named("Asset") => asset
        Named("Money") => asset.append(field(at("amount"), "Int"))
        Named("Price") => asset.concat(ratio)
        Named("Fraction") | Named("Ratio") => ratio
        Named(name) => source.types.keep_if(|t| t.name == name).join_map(|t| t.fields).join_map(|f| slots(source, f.type, at(f.name)))
    }
}

datum_of : Syntax.Protocol, Model.Protocol, Model.Kind -> Field
datum_of = |source, protocol, kind| {
    head = kind.head.map(|h| match h {
        Identity => { ..field("id", "ByteArray"), about: match kind.of {
            Ok(whole) => "the `id` of the `${whole}` it belongs to"
            Err(_) => "the name of its tokens: blake2b_224 of the output index (one byte) and transaction id of the input that makes it unique"
        } }
        Tag => { ..field("tag", "Int"), about: "the position of the input it comes from, or any number if no action made it" }
    })
    fields = head.concat(kind.fields.drop_if(|f| Ok(f.name) == kind.owner).join_map(|f| slots(source, f.type, f.name)))
    # Without a head, a state that an action pays for says where it comes from.
    paid_for = head.is_empty() and protocol.deals.any(|d| d.payments.any(|p| p.made.map_ok(|c| c.kind == kind.name) ?? Bool.False))
    origin = { ..field("made_by", "cardano/transaction/OutputReference"), about: "the reference of the input of the state whose action made this one" }
    way = if paid_for { fields.append(origin) } else { fields }
    names = |all| "[${all.map(|f| f.title)->Str.join_with(", ")}]"
    (doubt, schema) = match kind.mark {
        Ok(index) => ([], OneOf([{ name: kind.name, index, fields: way }]))
        # Tools can't read a choice between lists.
        Err(_) if paid_for and !Tighten.is_checked(kind) => (["`${names(fields)}`, or `${if fields.is_empty() { origin.title } else { names(way) }}` if an action made it, where `${origin.title}` is ${origin.about}"], Anything)
        Err(_) if paid_for and fields.is_empty() => ([], origin.schema)
        Err(_) => ([], Slots(way))
    }
    { title: kind.name, about: [staking(source, kind)].concat(doubt)->Str.join_with(". "), schema }
}

# What the address of a state has besides its script.
staking : Syntax.Protocol, Model.Kind -> Str
staking = |source, kind| match source.states.find_first(|s| s.name == kind.name).map_ok(|s| s.staked) {
    Ok(By(f)) if Ok(f) == kind.owner => "`${f}` isn't in the datum, but is the staking credential of the address"
    Ok(By(f)) => match kind.fields.find_first(|x| x.name == f).map_ok(|x| x.type) {
        Ok(Named("Key")) => "The staking credential of the address is the key `${f}`"
        _ => "The staking part of the address is that of `${f}`"
    }
    Ok(Anyone) => "Whoever creates it picks the staking part of the address, or none"
    _ => "The address has no staking part"
}

# ---- arguments ----

argument_of : Syntax.Protocol, Lower.Argument -> Field
argument_of = |source, a| match a {
    Parameter(k) => source.params.join_map(|p| slots(source, p.type, p.name)).get(k) ?? field("", "Data")
    SeedOf(kind) => { ..field("${Model.variable(kind)}_seed", "cardano/transaction/OutputReference"), about: "the output to spend to create the only `${kind}`" }
    HashOf(script) => { ..field("${Model.variable(script)}_hash", "ByteArray"), about: "the hash of the script of `${script}`, once it has its own parameters" }
}

# ---- redeemers ----

redeemer_of : Syntax.Protocol, Model.Protocol, List(Lower.Case), (Lower.Origin -> Bool) -> Field
redeemer_of = |source, protocol, cases, wanted| {
    ways = cases.map_with_index(|{ origin, hints }, index| if wanted(origin) {
        [{ name: Lower.label(origin), index, fields: hints.map(|h| hint(source, protocol, origin, h)) }]
    } else { [] }).join()
    match ways {
        [] => { title: "", about: "nothing can spend it", schema: Refers("Data") }
        [{ name, fields: [only], .. }] if cases.len() == 1 => { ..only, title: name }
        [{ name, fields, .. }] if cases.len() == 1 => { title: name, about: "", schema: Slots(fields) }
        _ => { title: "", about: "", schema: OneOf(ways) }
    }
}

# What to write in a redeemer for a hint of `Lower.Case`.
hint : Syntax.Protocol, Model.Protocol, Lower.Origin, Str -> Field
hint = |source, protocol, origin, name| {
    int = |title, about| { ..field(title, "Int"), about }
    match (origin, name.split_on(":")) {
        (_, ["own"]) => int("input", "position of the input of the state")
        (_, ["next"]) => int("output", "position of the output that continues the state")
        (_, ["side"]) => int("side_input", "position of the input of the other state that ends")
        (_, ["whole"]) => int("whole_input", "position of the input of the state it belongs to")
        (_, ["turn"]) => int("whole_redeemer", "position of the redeemer of the state it belongs to")
        (_, ["seed"]) => int("seed_input", "position of the input that makes the new state unique")
        (_, ["new"]) => int("new_output", "position of the output of the new state")
        (_, ["sign", i, "who", k]) => int("member_${i}_${k}", "position of the member in the group")
        (_, ["sign", i, "challenge"]) => int("challenge_${i}", "challenge of the proof, a hash of the points, the nonce and the signer")
        (_, ["sign", i, "answer"]) => int("answer_${i}", "answer of the proof: the nonce minus the challenge times the secret")
        (_, ["sign", .. as i]) => int("approval_${i->Str.join_with("_")}", "position of the signer, or of the withdrawal if a script approves")
        (Action(rule), ["pay", k]) => int("payment_${k}", payment(rule, U64.from_str(k) ?? 0))
        (_, ["paid", i]) => int("someone_${i}", "position of any output for someone that a new state names")
        (_, ["ref", fact]) => int(fact, "position of the reference input that states `${fact}`")
        (Action(rule), ["arg", input, k]) => {
            parts = protocol.deals.keep_if(|d| rule.actions.contains(d.action)).join_map(|d| d.inputs).keep_if(|i| i.name == input).join_map(|i| slots(source, i.type, input))
            parts.get(U64.from_str(k) ?? 0) ?? field(input, "Data")
        }
        _ => int(name.replace_each(".", "_").replace_each("#", "_"), if protocol.deals.any(|d| d.choices.any(|c| c.name == name)) { "position of `${name}` in its list" } else { "value of `${name}`" })
    }
}

# Where a payment is, and its datum. The rest is paid after the others, and everyone in a list at the end.
payment : Rule.Rule, U64 -> Str
payment = |rule, k| {
    rest = match rule.next {
        Ends(Ok(_)) => 1
        _ => 0
    }
    last = rule.payments.len() + rest
    everyone = rule.facts.any(Model.is_paid)
    place = if k > 0 {
        "number of outputs between payment ${(k - 1).to_str()} and payment ${k.to_str()}"
    } else if Lower.is_after_next(rule) {
        "number of outputs between the one that continues the state and payment 0"
    } else if last == 0 {
        "position of the first output for everyone in the list"
    } else {
        "position of the output of payment 0"
    }
    datum = match rule.payments.get(k).map_ok(|p| p.made) {
        Ok(Ok(new)) => "It is the new `${new.kind}`"
        _ => "${if last == 0 { "Their" } else { "Its" }} datum is the reference of the input of the state"
    }
    follow = if everyone and k + 1 == last { ". Those for everyone in the list follow, without a datum" } else { "" }
    "${place}. ${datum}${follow}"
}

# ---- what is known about the protocol ----

show_promise : { name : Str, verdict : Promise.Verdict } -> Str
show_promise = |{ name, verdict }| object([("name", text(name))].concat(match verdict {
    Proved => [("status", text("proved"))]
    ProvedFor(kind) => [("status", text("proved")), ("for", text("every well-formed `${kind}`"))]
    Assumed(why) => [("status", text("assumed")), ("because", text(why))]
    Broken(place, _, _) | Recounted(place, _, _) => [("status", text("not proved")), ("breaks", text(place))]
}))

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
    unchecked = checked.protocol.kinds.drop_if(Tighten.is_checked).map(|k| if Tighten.well_formed(checked.protocol, k).is_ok() {
        "Anyone can lock assets in a new `${k.name}` with any fields, so whoever uses one checks first that it is well-formed"
    } else {
        "Whoever locks assets in a new `${k.name}` makes it well-formed, because nothing checks it"
    })
    shared.concat(["The issuers of the assets don't freeze or seize them"]).concat(unchecked).concat(facts)
}

# ---- JSON ----

show_validator : Syntax.Protocol, Blueprint.Validator -> Str
show_validator = |source, v| {
    (state, program) = match v.use {
        Spend({ datum, well_formed }) => ([("datum", argument(datum, "spend"))], well_formed.map_ok(|p| [("wellFormed", object(show_program(source, p)))]) ?? [])
        Mint(_) => ([], [])
    }
    purpose = if state.is_empty() { "mint" } else { "spend" }
    object([("title", text(v.name))].concat(state).concat([
        ("redeemer", argument(v.redeemer, purpose)),
    ]).concat(show_program(source, v.program)).append(
        # That of the code before it has its parameters, as other compilers do.
        ("hash", text(Hex.encode(Uplc.script_hash(v.program.code)))),
    ).concat(program))
}

show_program : Syntax.Protocol, Lower.Program -> List((Str, Str))
show_program = |source, { arguments, code }| {
    parameters = arguments.map(|a| {
        f = argument_of(source, a)
        object(titled(f.title).concat(described(f.about)).concat([("schema", show_schema(f.schema))]))
    })
    (if parameters.is_empty() { [] } else { [("parameters", array(parameters))] }).append(("compiledCode", text(Hex.encode(code))))
}

argument : Field, Str -> Str
argument = |f, purpose| object(titled(f.title).concat(described(f.about)).concat([("purpose", text(purpose)), ("schema", show_schema(f.schema))]))

titled : Str -> List((Str, Str))
titled = |title| if title.is_empty() { [] } else { [("title", text(title))] }

described : Str -> List((Str, Str))
described = |about| if about.is_empty() { [] } else { [("description", text(about))] }

show_field : Field -> Str
show_field = |f| object(titled(f.title).concat(described(f.about)).concat(keywords(f.schema)))

show_schema : Schema -> Str
show_schema = |schema| object(keywords(schema))

keywords : Schema -> List((Str, Str))
keywords = |schema| match schema {
    Integer => [("dataType", text("integer"))]
    Bytes => [("dataType", text("bytes"))]
    Anything => []
    Refers(name) => [("$ref", text(pointer(name)))]
    Every(item) => [("dataType", text("list")), ("items", show_schema(item))]
    Slots(fields) => [("dataType", text("list")), ("items", array(fields.map(show_field)))]
    OneOf(all) => [("anyOf", array(all.map(|c| object([
        ("title", text(c.name)),
        ("dataType", text("constructor")),
        ("index", c.index.to_str()),
        ("fields", array(c.fields.map(show_field))),
    ]))))]
}

pointer : Str -> Str
pointer = |name| "#/definitions/${name.replace_each("/", "~1")}"

text : Str -> Str
text = |t| "\"${t.replace_each("\\", "\\\\").replace_each("\"", "\\\"")}\""

object : List((Str, Str)) -> Str
object = |entries| if entries.is_empty() { "{}" } else { enclosed("{ ", entries.map(|(k, v)| "${text(k)}: ${v}"), " }") }

array : List(Str) -> Str
array = |items| enclosed("[", items, "]")

# On one line if that is short enough to read.
enclosed : Str, List(Str), Str -> Str
enclosed = |open, parts, close| {
    line = "${open}${parts->Str.join_with(", ")}${close}"
    if line.count_utf8_bytes() <= 160 and !line.contains("\n") {
        line
    } else {
        "${open.trim()}\n  ${parts->Str.join_with(",\n").replace_each("\n", "\n  ")}\n${close.trim()}"
    }
}
