# 13. From source to script

You have seen the compiler in pieces. Here it is as a whole, on one action:

```vow
# short.vow
protocol Vault(asset: Asset)

state Pool holds asset
claim share of Pool

open(n) by anyone
  anywhere -> new pool : n asset
  pool -> anywhere : n share

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s * pool.asset / share.supply asset, rounding for pool

promise fair: never lowers pool.asset / share.supply
```

```mermaid
flowchart TD
    source["Source"] -->|"Parser, Elab"| deals["What each action moves"]
    deals -->|"Rule: add up, eliminate"| rules["Rules: facts about net changes"]
    rules -->|"Tighten: add what is missing, drop what is implied"| lean["Lean rules"]
    lean -->|"Promise, Proof"| verdicts["Verdicts, or an example"]
    lean -->|"Lower"| formula["Formula: which transactions are accepted"]
    formula -->|"Gen, Share, Group"| script["UPLC"]
    script -->|"Validate: same as the formula?"| formula
    script -->|"Play, Attack"| tests["Journeys and attacks"]
```

All of it is about 13,500 lines of Roc in [`src`](../../src), with no dependency besides the platform. That
includes big integers, an evaluator for UPLC, a model of the ledger, and curve arithmetic for `Stealth`.

## 1. What an action moves

`Elab` gives each name its meaning. An action becomes a list of moves and conditions. No division is left,
only a numerator, a denominator, and who gains the rest:

    s share into the pool
    r asset out of the pool, where  r * share.supply <= s * pool.asset

Because whoever acts signs the transaction and can refuse to, only the other side needs protection. So one
inequality is enough, and it isn't an equation.

## 2. Adding up and eliminating

`Rule` sums all actions that can be combined, then removes every amount that the transaction doesn't show.
The pool shows its net changes, so `s` is `net:share` and `r` is `-net:asset`.

```console
$ vow rules short.vow
Pool: redeem
  no hints
  fact 4611686018427387903 - share.supply >= 0
  fact -1 + net:share >= 0
  fact net:share * pool.asset + net:asset * share.supply >= 0
  change share: net:share
  change asset: net:asset

Pool: last redeem
  no hints
  fact -1 + share.supply >= 0
  change share: share.supply
  change asset: -pool.asset

Pool: open
  no hints
  fact -1 + pool.asset >= 0
  fact share.supply - pool.asset == 0
  fact 4611686018427387903 - share.supply >= 0
```

There are three ways to use this pool, though you wrote two actions. `last redeem` is for when all shares
return. It burns them, and the state ends. The compiler made this case because otherwise the last ada could
never leave.

## 3. Adding checks, and proving them away

`Tighten` adds everything that keeps a state well-formed: `where` conditions, nonnegative fields, divisors above
zero. It also adds that the state is genuine. Then it tries to prove each one from the others, and drops those that follow. In
`last redeem` there is no check that the pool is genuine. Whoever returns *all* shares in circulation shows
by that that no other pool has them.

## 4. Proofs and examples

Promises are judged against the lean rules, so against what the script checks and not what you wrote. For
`fair`, the goal after multiplying out is the third fact of `redeem`.

If no proof is found within a few steps, the compiler looks for numbers. In practice it does this *early*:
most false goals fall to a small example in no time, while a long search for a proof that doesn't exist is
slow. This made checking up to five times faster. `vow check` takes less than a second on every protocol
here.

```diff
# wrong.vow, from short.vow
 redeem(s) by anyone
   anywhere -> pool : s share
-  pool -> anywhere : s * pool.asset / share.supply asset, rounding for pool
+  pool -> anywhere : s * pool.asset / share.supply asset, rounding for anywhere
```

```console
$ vow check wrong.vow
fair: NOT PROVED for redeem, for example with share.supply going from 2 to 1, pool.asset going from 1 to 0, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.

$ vow counterexample wrong.vow fair | cut -c 1-100
5902b0010100232323293754009229001914800c8a40064526ea800a4526ea8022452007229006c9bac00a914802c8a40064
```

Here `cut` shows only the first 100 characters. Take it off to get both hex strings on each line,
the script followed by its context. This script checks the same as the one you would deploy, but the compiler
hasn't looked for a cheaper one yet, which is step 6 below. With the Rust evaluator built by `./verify`, try an independent
replay from the `play` directory.

```console
$ vow counterexample wrong.vow fair | ../measure/target/release/measure
ok 15515054 34473
```

`ok` means the evaluator saw the script accept. The property failed precisely because that transaction
was allowed.

## 5. A formula, not a program

`Lower` says where in the transaction each quantity is, and gives a formula: this must equal that, this must
be at most that. There is no order of evaluation in it. That is left to the next step.

The state after the transaction is not checked field by field. The script *builds* the output that it
expects, from the old one and the new amounts, and compares the two once. The redeemer says where this
output is. Two states can't share a continuation, because its datum says which one it continues: by its
identity if it has claims, or else by a tag, the index of its input. If the claims have a name of their own,
there is only one such state, and nothing to tell apart.

> **Decision: any order of outputs.** At first the continuation of input `i` had to be output `i`, which needs no tag.
> But the ledger sorts the inputs. A wallet input that comes before the state then forces an output before its
> continuation, sometimes one that nobody needs, with about 1 ada locked in it. And two contracts with such rules
> may want the same output. A tag costs about 0.1% of the fees.

## 6. The script

`Gen` decides when to compute each value, and what to share. It tries. Two expressions that look alike
suggest a function with holes. Actions with much in common suggest a common beginning. Each idea is
compiled, and stays only if the estimated fee goes down. The estimate counts the bytes of the script and the
most expensive path:

| | Lovelace |
| --- | ---: |
| Any transaction | 155,381 |
| One byte of transaction | 44 |
| One byte of a referenced script | 15 |
| One step of evaluation | 7 |

This table explains most decisions in this tutorial. A script of 3,000 bytes costs 45,000 *before it runs*.
Running a check costs around 3,000. So bytes matter more than speed, and avoiding a transaction matters more
than everything else.

> **Decision: search instead of rules.** Clever rewriting (equality saturation) finds cheaper formulas, but
> our losses to hand-written Aiken came from repeated code, not from poor arithmetic. The price is time: the
> largest contract compiles in about 10 seconds. `vow check` doesn't do this step, so proving stays fast. And
> the compiler remembers the script of each formula, so you wait again only after you change what a script
> checks. A new name, comment, promise or journey amount costs nothing.

## 7. Checking the compiler

An optimizer that tries hundreds of variants will have bugs. So `Validate` takes the *final bytes* and runs
them on an unknown transaction. Each time the script chooses, it follows both ways. The script has no
general loops, so this gives a finite tree. Each accepting path has to rest on exactly the conditions of one
way to satisfy the formula, and may read nothing else. This happens at every compilation, and if it fails
you get no script.

Here is what each step relies on:

| Step | If it is wrong | What guards it |
| --- | --- | --- |
| Source to formula | The script checks something other than you wrote | Journeys, attacks, a second version in Aiken |
| Proof search | Nothing: a wrong proof is refused | A checker of 40 lines |
| Formula to script | Nothing: the script is refused | The comparison above |
| Your promises | A theft that is proved safe | You |

**The first row is the weak one.** No proof says that the formula means what the source says. Nearly all the
bugs in the [decisions](../decisions.md#what-an-adversary-found) are here. What stands there is testing:
every transaction of every journey is altered in all the ways that we could think of, and the Vow script and
an independent Aiken script have to agree on each (`vow versus FILE JOURNEY AIKEN_BLUEPRINT`). The optimizer
can be as aggressive as it likes, but a mistake in *understanding* an action goes into both the script and
the proof.

If you want to audit something, read `Elab.roc`, `Rule.roc`, `Tighten.roc` and `Lower.roc`.

## What a wallet needs

```
# short.journey
given asset = Gold
```

```console
$ vow build short.vow short.journey | cut -c 1-150
{
  "protocol": "Vault",
  "plutus": "V3, protocol version 11",
  "scripts": [
    { "states": ["Pool"], "hash": "b1ab41f86efd24e04449a260fed15abd76f618ada4bea43741dfc45c", "code": "59028b010100232323293754009229001914800c8a40064
        { "action": "redeem", "tag": 0, "redeemer": ["input of the state", "output that continues the state"] },
        { "action": "last redeem", "tag": 1, "redeemer": ["input of the state"] }
      ], "mint": [
        { "action": "open", "tag": null, "redeemer": ["input that makes the new state unique", "output of the new state"] }
      ] }
  ],
  "well_formed": [],
  "promises": [
    { "name": "fair", "status": "proved" }
  ],
  "assumptions": [
    "The issuers of the assets don't freeze or seize them"
  ]
}
```

In this example, `redeem` takes two positions. Other protocols may also need typed values, such as a
new price, or a proof for a hidden owner. Building the transaction is up to the wallet. It must find the
positions and the signatures, write the tags and compute the rounded amounts.
There is no library for this yet.

Next: [Decisions to question](14-questions.md)
