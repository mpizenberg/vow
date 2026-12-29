# Context: liquidity and trades in one transaction

This file gives what you need to start on `exploration/GOAL.md` without any earlier conversation. The measurements
are from commit `473d18d`. Ideas that nobody tried are marked as such.

## Vow in one page

Vow is a language for Cardano protocols. Its compiler is written in Roc 0.1.0 and goes from source to UPLC. A
protocol has *states* (UTxOs that hold assets and fields), *claims* on a state (tokens), *actions* that move assets,
and *promises* that the compiler proves or refuses.

Two ideas matter here:

- **One moment.** Several people can act on the same state in one transaction. There is no order between
  them: every action sees the state as it was before the transaction. `total sell_a.n` is the sum of `n` over all uses
  of `sell_a` in the transaction, and can be used in a formula.
- **Promises hold for mixes.** The compiler puts actions that can share a transaction into one *rule*, and proves
  each promise for the whole rule, with any amounts, where each action may also be absent. `vow rules FILE` lists
  the rules, and joins the names of combined actions with `+`.

Two actions combine if both only move amounts in proportion to what each person chooses, neither is marked `alone`,
and both have **exactly the same facts** (approvals, times and conditions).

Worth reading: `docs/tutorial/06-together.md` for this very protocol, `docs/tutorial/07-proved.md`, `docs/reference.md`,
and in `docs/decisions.md` the sections "Actions that add up are checked as totals", "Rounding protects one side only",
"What a script makes is well formed" and "A small prover for polynomials, not a SAT solver".

## The exchange

`protocols/exchange.vow` holds two assets. People trade at one price for the whole transaction:

```vow
let price = (pool.b + total sell_b.n) / (pool.a + total sell_a.n)
```

`sell_a(n)` brings `n` A and takes `n * price * (1 - fee)` B. `sell_b(n)` is the opposite. `add(n)` creates `n` claims
for a proportional part of both reserves, and `remove(n)` returns claims for the same part. Both are `alone`. The
promises are:

```vow
promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
promise exit: anyone can remove(n)
```

**Why `alone` is there.** `remove` pays out at the reserves from before the transaction. Without `alone`, Mallory, who
owns half of a pool of 100 A and 400 B, sells 99 A and removes her half in one transaction. The pool is left with 149
A and 2 B, and she then buys most of the A for almost nothing. This was played on the compiled script and works.

## Why the mix can be safe

Notation: before the transaction the pool holds `A` and `B` for `S` claims, and afterwards `A'`, `B'` and `S'`. `Sa` and
`Sb` are the total amounts sold. Fees and rounding only leave more in the pool, so they are left out. The proofs assume
that `S'` is at least one. When the last claims return, the pool ends.

**With a price that knows about liquidity.** Resize the pool first, then trade:

```vow
let size = (lp.supply + total add.n - total remove.n) / lp.supply
let price = (pool.b * size + total sell_b.n) / (pool.a * size + total sell_a.n)
```

Write `s = S' / S`. The formulas of `add` and `remove` don't change, and turn the reserves into `s*A` and `s*B`.
Then the trades give

- `A' >= s*A + Sa - Sb / price`, which simplifies to `A' >= s*B * (s*A + Sa) / (s*B + Sb)`
- `B' >= s*B + Sb - Sa * price`, which simplifies to `B' >= s*A * (s*B + Sb) / (s*A + Sa)`

The product of the two is `A' * B' >= s*A * s*B`, so `A' * B' / S'^2 >= A * B / S^2`. This is `solvent`, for all four
actions together.

**With today's price, and only `add` mixed in.** This is also true, for another reason. Let `A1` and `B1` be the
reserves after the trades only, so `A1 * B1 >= A * B`, and let `k` be the claims added, divided by `S`. Then

`A' * B' >= (A1 + k*A) * (B1 + k*B) = A1*B1 + k * (A1*B + B1*A) + k^2 * A*B`

and `A1*B + B1*A >= 2*A*B`, because a sum is at least twice the square root of the product. So
`A' * B' >= (1 + k)^2 * A * B`. The last step rests on a square being at least zero, `(A1*B - B1*A)^2 >= 0`.
With `remove`, `k` is negative, the middle term changes sign, and the proof fails, as it should.

**Checked with random numbers.** In exact integers, with rounding and no fee, more than 1.2 million random mixes per case:

| Price | Mixed with trades | Mixes that lower `solvent` |
| --- | --- | --- |
| today's | `add` | 0 |
| today's | `remove` | 13% |
| resized | `add`, `remove`, or both | 0 |

## What Vow does today

Each version is `protocols/exchange.vow` with only the change described.

| | Change | On chain | `solvent` | `exit` | `vow check` |
| --- | --- | --- | --- | --- | --- |
| V0 | none | liquidity apart from trades | proved | proved | 0.2 s |
| V1 | `add` without `alone` | the mix works | not proved, no counterexample found | proved | 5 s |
| V2 | V1, with the resized price without `- total remove.n` | the mix works | not proved, no counterexample found | proved | 9 s |
| V3 | no `alone`, the resized price | `sell_a` and `sell_b` are now separate rules, so no mix of trades, and none of trades with liquidity | proved, but not for the mix | proved | 0.1 s |
| V4 | V3, with the divisors checked by all four actions (below) | all mixes work, but the last provider can't leave | not proved, no counterexample found | not proved, with a wrong example | 37 s |
| V5 | `remove` without `alone` | the theft works | not proved, with a counterexample | | |

**The smallest failing case** is V2 without the fee and without `sell_b`: `price` is then
`pool.b * size / (pool.a * size + total sell_a.n)`. It still isn't proved, and fails in 0.9 s.

V4 replaces the price by this, and adds the two `require` lines to `sell_a`, `sell_b`, `add` and `remove`:

```vow
let left = lp.supply + total add.n - total remove.n
let all_a = pool.a * left + total sell_a.n * lp.supply
let all_b = pool.b * left + total sell_b.n * lp.supply
let price = all_b / all_a

  require all_a >= 1
  require all_b >= 1
```

It exists only to give the four actions the same facts, and isn't a solution: when the last claims return and nobody
trades, both divisors are zero and the script refuses.

**Cost**, with `given fee = 3/1000` and the amounts of `protocols/exchange.journey`:

| | V0 | V1 | V2 | V4 |
| --- | --- | --- | --- | --- |
| Script | 986 bytes | 1,000 | 1,056 | 1,197 |
| One trade (first `sell_a`) | 207,345 lovelace | 208,394 | 209,737 | 213,332 |
| Three trades in one transaction | 228,949 | 230,086 | 231,429 | 235,024 |
| Numbers in the redeemer for a trade | 2 | 4 | 4 | 7 |

So mixing isn't free for people who only trade. A good part probably comes from the additional numbers in the redeemer
and their checks (see the third limit), but nobody measured this.

## The limits, and where they are in the code

### 1. The prover doesn't find the proof

`src/Proof.roc`, 268 lines. All quantities are integers that are zero or more. A proof removes one quantity at a
time: `scale * goal = factor * hypothesis + rest`, with `factor` and `rest` proved to be not negative, down to a
polynomial whose terms are all positive. `Proof.check` replays a proof by expanding polynomials, so only that function
has to be trusted. Its caller is `Tighten.follows`, which searches 2 steps deep, then looks for a counterexample
(`src/Example.roc`), then searches 4 steps deep.

What stands out, without having tried any change:

- No rule says that a square is at least zero, so the paper proof of V1 can't be written as it stands.
- The search only tries to remove a quantity that appears with degree 1 in the goal, and gives up on polynomials
  with more than 60 terms (`hopeless`). Whether either is what stops V2 is unknown.
- The paper proof of V2 multiplies two inequalities, one on `A'` and one on `B'`. The same is true for trades alone
  (V0), which the prover does find. So comparing the two searches on the smallest failing case is a good start.

`docs/decisions.md` tells that a freer search once made one false promise about `exchange` take minutes.

### 2. A minus sign separates the trades

What an action divides by must be at least one. `not_zero` in `src/Elab.roc` decides if this needs a check:
it doesn't when the divisor can only grow with the amounts of the transaction. `- total remove.n` makes that unclear, so
`sell_a` gets a fact on its own divisor and `sell_b` another one on its own. Their facts differ, so `Rule.together` in
`src/Rule.roc` refuses to combine them. Nothing tells the programmer.

Yet the divisor is safe: claims that return can't be more than those that exist, so the supply after the transaction is
never negative. It can be zero, when everyone leaves. The divisor of `sell_a`'s price is then only the amount sold, and
the divisor for `sell_b` is zero if nobody sells B.

Not tried:

- `final lp.supply` already means "the supply after the transaction", and would say the same as the formula with the
  minus sign. It is refused in a flow today: `Final(_, at) if !scope.transition` in `src/Elab.roc`.
- Asking whether equal facts are really needed. In a rule, each action may be absent, and a fact about an absent
  action's divisor would then have to hold for nothing.

### 3. `can` leaves the amounts of absent actions free

`can` in `src/Promise.roc` proves that one person can use one action alone. It gives the action's own amounts their
values, but not the amounts of the other actions of the rule. When these are hints (numbers that the redeemer states),
they stay unknown, and the prover looks for trouble with values that nobody would choose. The false examples show it:
`sell_a.n = 0` together with `` `sell_a` moving 1 ``.

To reproduce it, take V2 and replace the promise `exit` by `promise join: anyone can add(n)`. The error is on the safe
side: a true promise is refused, never the opposite. V0 doesn't show it, because `remove` shares no rule with trades.

Related: `solve` in `src/Rule.roc` eliminates unknown amounts from a rule, so that the redeemer doesn't need them. It
stops for the whole rule (`tangled`) as soon as any two unknowns are multiplied. In V1 and V2 this leaves two rounded
amounts in the redeemer besides the two totals, which makes trades more expensive and proofs larger.

## Practical notes

- **Fast loop:** `roc build src/main.roc --opt=dev --output=SOMEWHERE/vow-dev` takes a second. Then `vow-dev check`,
  `rules`, `play FILE JOURNEY` and `counterexample FILE PROMISE`. The first `play` of a new script takes a few seconds,
  because the compiler searches for the cheapest one and remembers it.
- **Module tests:** `roc test src/main.roc`.
- **Release build:** `roc build src/main.roc --specialize=no --output=SOMEWHERE/vow`, about 26 s. Without
  `--specialize=no`, Roc 0.1.0 miscompiles some programs.
- **Everything:** `./verify`, about 80 s. It needs Roc 0.1.0, Aiken 1.1.24 (or its path in `AIKEN`), rustup and Perl.
- **False promises:** each row of `tests/broken.tsv` is a protocol, a change that breaks it, and the message expected.
- **Tutorial:** `tests/replay VOW docs/tutorial` runs all its commands and rewrites their outputs. Read the diff.
- Not part of this work, leave them alone: the `play/` folder, the `vow` binary at the root, and the git stash.
