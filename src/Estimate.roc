# What a script costs its users, estimated without running it.

import Const
import Int
import Prim
import Uplc

Estimate :: [].{
    ## Fee of one use, in ten-thousandths of a lovelace: the bytes of the script, and the work
    ## of the most expensive path.
    fee : Uplc -> U64
    fee = |term| bits(term) * bit + inside(term, [])

    ## Whether to bind a constant that appears `n` times instead of repeating it.
    gains_name : Const, U64 -> Bool
    gains_name = |c, n| {
        one = bits(Uplc.Const(c))
        n > 1 and n * one * bit > (one + 2 * tag_bits + n * var_bits) * bit + 3 * step
    }
}

# A byte costs 15 lovelace.
bit : U64
bit = 18750

tag_bits : U64
tag_bits = 4

var_bits : U64
var_bits = 12

# The size of a term. Positions of variables below 128 take one byte.
bits : Uplc -> U64
bits = |term| match term {
    Var(_) => var_bits
    Lam(_, t) | Delay(t) | Force(t) => tag_bits + bits(t)
    App(f, a) => tag_bits + bits(f) + bits(a)
    # Without the version and the padding that make it a program.
    Const(_) => Uplc.to_flat(term).len() * 8 - 28
    Builtin(_) => tag_bits + 7
    Error => tag_bits
    Constr(_, args) => args.fold(tag_bits + 9, |n, a| n + 1 + bits(a))
    Case(on, branches) => branches.fold(tag_bits + 1 + bits(on), |n, b| n + 1 + bits(b))
}

price : U64, U64 -> U64
price = |cpu, mem| mem * 577 + cpu * 721 // 1000

step : U64
step = price(16000, 100)

# Functions that are in scope, by name.
Calls : List((U64, { arity : U64, cost : U64 }))

run : Uplc, Calls -> U64
run = |term, calls| match term {
    App(Lam(x, body), value) => 2 * step + run(value, calls) + run(body, calls.append((x, { arity: parameters(value), cost: inside(value, calls) })))
    App(f, a) => step + run(f, calls) + run(a, calls) + completed(term, calls)
    Force(t) => step + run(t, calls) + match t {
        Var(x) => called(x, 0, calls)
        _ => 0
    }
    Case(on, branches) => {
        costs = branches.keep_if(|b| match b {
            Error => Bool.False
            _ => Bool.True
        }).map(|b| step + inside(b, calls))
        step + run(on, calls) + costs.fold(0, |n, c| n.max(c))
    }
    _ => step
}

# What a function computes once it has all its arguments.
inside : Uplc, Calls -> U64
inside = |term, calls| match term {
    Lam(_, body) => step + inside(body, calls)
    Delay(body) => run(body, calls)
    App(_, _) | Case(_, _) | Force(_) => run(term, calls)
    _ => 0
}

parameters : Uplc -> U64
parameters = |term| match term {
    Lam(_, body) => 1 + parameters(body)
    _ => 0
}

called : U64, U64, Calls -> U64
called = |x, args, calls| match calls.find_last(|(y, _)| x == y) {
    Ok((_, f)) if f.arity == args => f.cost
    _ => 0
}

# The work that the last argument of a call starts.
completed : Uplc, Calls -> U64
completed = |term, calls| {
    var $head = term
    var $args = 0.U64
    while Bool.True {
        match $head {
            App(f, _) => {
                $head = f
                $args = $args + 1
            }
            Force(t) => {
                $head = t
            }
            Builtin(f) => return if $args == Prim.arity(f) { builtin(f) } else { 0 }
            Var(x) => return called(x, $args, calls)
            _ => return 0
        }
    }
}

builtin : U64 -> U64
builtin = |f| match Prim.price(f, [4, 4, 4, 4]) {
    Ok(p) => price(p.cpu, p.mem)
    Err(_) => 0
}
