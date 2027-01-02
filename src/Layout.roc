# How values are stored. A datum has a slot for each part of a value, and so do the arguments of a script.

import Syntax

Layout :: [].{
    # What the data in a slot is. A `Denominator` is at least one, and other numbers can be zero. `Multiple` is the
    # `Generator` before it times a secret.
    Holds := [Plain(Syntax.Type), Denominator, Policy, AssetName, Generator, Multiple].{
        is_number : Layout.Holds -> Bool
        is_number = |holds| match holds {
            Plain(Named("Int")) | Plain(Named("Time")) | Plain(Named("Duration")) | Denominator => Bool.True
            _ => Bool.False
        }
    }

    # `name` is what the source calls it, such as `order.price.num`.
    Slot : { name : Str, holds : Layout.Holds }

    ## The slots of a value that the source calls `path`. `fields_of` gives the fields of a type that the source declares.
    of : (Str -> List({ name : Str, type : Syntax.Type })), Syntax.Type, Str -> List(Layout.Slot)
    of = |fields_of, type, path| {
        at = |name| if path.is_empty() { name } else { "${path}.${name}" }
        asset = |whole| [{ name: at("${whole}policy"), holds: Policy }, { name: at("${whole}name"), holds: AssetName }]
        whole = |name| { name: at(name), holds: Plain(Named("Int")) }
        ratio = [whole("num"), { name: at("den"), holds: Denominator }]
        match type {
            Named("Asset") => asset("")
            Named("Money") => asset("asset.").append(whole("amount"))
            Named("Price") => asset("asset.").concat(ratio)
            Named("Fraction") | Named("Ratio") => ratio
            Named("Stealth") => [{ name: at("g"), holds: Generator }, { name: at("u"), holds: Multiple }]
            Named(name) if !Syntax.Type.is_plain(type) => fields_of(name).join_map(|f| Layout.of(fields_of, f.type, at(f.name)))
            _ => [{ name: path, holds: Plain(type) }]
        }
    }

    ## The same, for a type in a source file.
    in_source : Syntax.Protocol, Syntax.Type, Str -> List(Layout.Slot)
    in_source = |source, type, path| Layout.of(|name| source.types.keep_if(|t| t.name == name).join_map(|t| t.fields).map(|f| { name: f.name, type: f.type }), type, path)
}

expect {
    fields = |name| if name == "Terms" { [{ name: "price", type: Named("Price") }, { name: "to", type: Named("Party") }] } else { [] }
    names = |type, path| Layout.of(fields, type, path).map(|s| s.name)
    names(Named("Terms"), "deal") == ["deal.price.asset.policy", "deal.price.asset.name", "deal.price.num", "deal.price.den", "deal.to"]
        and names(ListOf(Named("Terms")), "deals") == ["deals"]
        and names(Named("Asset"), "") == ["policy", "name"]
}
