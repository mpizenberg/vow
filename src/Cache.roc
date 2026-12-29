# Remembers the cheapest scripts, because the search for each takes seconds.
#
# The search only sees a formula, so names, comments and promises can change without a new one. A file
# of the cache is not trusted: like any script, it must do what its formula says, or a new search replaces it.

import pf.Env
import pf.OsStr
import pf.Path
import Blake2b
import Data
import Expr
import Gen
import Hex
import Lower
import Syntax
import Tighten
import Uplc
import "Blake2b.roc" as blake2b_source : Str
import "Cek.roc" as cek_source : Str
import "Const.roc" as const_source : Str
import "Data.roc" as data_source : Str
import "Estimate.roc" as estimate_source : Str
import "Expr.roc" as expr_source : Str
import "G1.roc" as g1_source : Str
import "Gen.roc" as gen_source : Str
import "Graph.roc" as graph_source : Str
import "Group.roc" as group_source : Str
import "Hex.roc" as hex_source : Str
import "Int.roc" as int_source : Str
import "Kind.roc" as kind_source : Str
import "Prim.roc" as prim_source : Str
import "Share.roc" as share_source : Str
import "Unique.roc" as unique_source : Str
import "Uplc.roc" as uplc_source : Str

Cache :: [].{
    ## Compiles every kind of state to the cheapest script found, now or earlier.
    scripts! : Tighten.Checked, List(Data) => Try(List(Lower.Script), Syntax.Error)
    scripts! = |checked, params| {
        folder = folder!()
        var $done = []
        while Bool.True {
            match Lower.next(checked, params, $done)? {
                Finished => return Ok($done)
                Compile(formulas, finish) => {
                    built = match finish(each!(formulas, |f| recalled!(folder, f))) {
                        Ok(scripts) => scripts
                        Err(_) => finish(each!(formulas, |f| searched!(folder, f)))?
                    }
                    $done = $done.concat(built)
                }
            }
        }
    }
}

# The modules that the search uses. Another version of them may find another script.
search : List((Str, Str))
search = [
    ("Blake2b", blake2b_source),
    ("Cek", cek_source),
    ("Const", const_source),
    ("Data", data_source),
    ("Estimate", estimate_source),
    ("Expr", expr_source),
    ("G1", g1_source),
    ("Gen", gen_source),
    ("Graph", graph_source),
    ("Group", group_source),
    ("Hex", hex_source),
    ("Int", int_source),
    ("Kind", kind_source),
    ("Prim", prim_source),
    ("Share", share_source),
    ("Unique", unique_source),
    ("Uplc", uplc_source),
]

expect search.all(|(_, source)| source.split_on("\n").keep_if(|line| line.starts_with("import ")).all(|line| search.any(|(name, _)| line == "import ${name}")))

version : List(U8)
version = Blake2b.hash224(search.join_map(|(_, source)| source.to_utf8()))

each! : List(a), (a => b) => List(b)
each! = |items, f!| {
    var $all = []
    for item in items {
        $all = $all.append(f!(item))
    }
    $all
}

recalled! : Try(Path, [NoFolder]), Expr.Formula => List(U8)
recalled! = |folder, formula| match folder {
    Ok(f) => Path.read_bytes!(file(f, formula)) ?? searched!(folder, formula)
    Err(_) => searched!(folder, formula)
}

searched! : Try(Path, [NoFolder]), Expr.Formula => List(U8)
searched! = |folder, formula| {
    code = Uplc.to_script(Gen.script(formula))
    # Without its file, a script is only slower to compile again.
    _ = match folder {
        Ok(f) => Path.create_all!(f).is_ok() and Path.write_bytes!(file(f, formula), code).is_ok()
        Err(_) => Bool.False
    }
    code
}

file : Path, Expr.Formula -> Path
file = |folder, formula| folder.join(Hex.encode(Blake2b.hash224(version.concat(Str.inspect(formula).to_utf8()))))

# Where the system keeps what can be deleted at any time.
folder! : () => Try(Path, [NoFolder])
folder! = || {
    variable! = |name| Env.var!(OsStr.from_str(name)).map_ok(Path.from_os_str)
    match (variable!("XDG_CACHE_HOME"), variable!("HOME")) {
        (Ok(caches), _) => Ok(caches.join("vow"))
        (_, Ok(home)) => {
            mac = home.join("Library").join("Caches")
            Ok((if Path.is_dir!(mac) ?? Bool.False { mac } else { home.join(".cache") }).join("vow"))
        }
        _ => Err(NoFolder)
    }
}
