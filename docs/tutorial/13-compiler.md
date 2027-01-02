# 13. From source to script

You have written a contract, and all promises are proved. Now you deploy it. But what goes on the chain isn't your
source. It is a few hundred bytes that no human can read, and they are the only thing that protects people's money.
How do you know that these bytes do what you wrote?

This chapter follows one action through the whole compiler, from the source to the bytes. At each step, ask: what if
there is a mistake *here*? At the end, you'll know which steps are checked, and which one you still have to trust.

Our example is a small version of the pool from chapter 5:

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

Here is the way that it takes. The names on the arrows are the files in [`src`](../../src):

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

## 1. What does the action move?

First, the compiler finds out what each name means, and writes down what the action moves. For `redeem`, this is:

    s share into the pool
    r asset out of the pool, where  r * share.supply <= s * pool.asset

The division has disappeared. As in chapter 3, both sides were multiplied by what we divided by.

Why does it say "at most", and not "exactly"? Because the person who redeems signs the transaction. If they want to
take less than they could, that is up to them. Only the pool can't refuse a bad deal, so only the pool needs
protection.

## 2. What can the script see?

The script doesn't know `s` and `r`. It sees how the pool has changed. So the compiler adds up all actions that can
be used together, and replaces what the script can't see by what it can. The shares that come in are `net:share`,
and the Gold that goes out is `-net:asset`:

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

You know these rules from chapter 5. But we wrote two actions, and there are three rules. `last redeem` is for the
transaction in which all shares come back. Then the pool ends, and its tokens are burned. The compiler has made this
case by itself. Without it, the pool would have to go on forever with no shares, and the ada in its UTxO would be
lost.

## 3. What is missing?

These rules contain more than you wrote. Where does `4611686018427387903 - share.supply >= 0` come from, which
proves that the pool is real?

In this step, the compiler adds everything that it takes to keep a state well-formed and genuine: the conditions of
a `where`, numbers that can't be negative, divisors above zero, a pool that holds most of its shares. Then it tries
to prove each of these checks from the others. If one can be proved, the script doesn't need it.

For example, `last redeem` doesn't check that the pool is real. Can you see why? A fake pool holds very few shares,
so nearly all of them seem to be out. To return *all* of these, a thief would need the shares that the real pool
never gives out.

## 4. Are the promises true?

Now the compiler has a list of what the script will check. It uses this list to prove the promises. So it judges
what the script *does*, and not what you wanted.

In chapter 7, we saw how a proof works, and that a small checker verifies each one. If a promise is false, there is
no proof, and the compiler looks for numbers that break it. In fact, it looks for them first. Most false promises
fail with very small numbers, and trying a few is much faster than searching for a proof that doesn't exist.

Let's round in favor of the wrong person again, and see what we get:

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
5902d3010100332223293754005229001914800c8a40064526ea800a4526ea8022452007229006c9bac00a914802c8a40064
```

There were two shares for 1 Gold. Somebody returned one and took the whole Gold.

Do you have to believe this? No. The second command prints the script and the transaction that breaks the promise,
as two long hexadecimal numbers. (`cut` only shows the beginning.) You can give them to any other program that runs
Cardano scripts. For example, the Amaru node has one, which other people wrote in Rust, and the folder `measure`
makes a command of it. The [README](README.md#before-you-start) says how to build it:

```console
$ vow counterexample wrong.vow fair | ../measure/target/release/measure
ok 15619338 34937
```

`ok` means that the script accepts the transaction, and that is exactly the problem.

## 5. Which transactions are accepted?

Next, the compiler says where each number is found in the transaction, and writes one large formula: this must equal
that, this must be at most that. It is still not a program. Nothing in it is computed first or last.

One thing is worth knowing here. How does the script check the pool after the transaction? It doesn't look at each
field. It *builds* the output that it wants to see, from the old pool and the changes, and compares it with the one
in the transaction. One comparison covers the address, the value and the datum, so no part of it can be forgotten.

But two states could then point at the same output, and each would believe that it is its own. This would be double
satisfaction once more. So each output says which state it continues. A pool is recognized by its claims. A state
without claims gets a tag in its datum, which is the position of the input that it comes from.

> **Decision: outputs can be in any order.** At first we had a simpler rule, without a tag: what comes from input
> number 3 has to be output number 3. But the ledger sorts the inputs, so nobody can choose these numbers. If two
> inputs of a wallet came before the state, there had to be two other outputs before it as well, sometimes with 1
> ada locked in each for no reason. And two contracts with this rule could both want the same place. The tag costs
> about 0.1% of the fees, and solves both problems.

## 6. What is the cheapest script?

The same formula can become many different scripts. All of them are correct, but some cost less. So what does a
transaction pay for?

| | Lovelace |
| --- | ---: |
| Any transaction | 155,381 |
| One byte of transaction | 44 |
| One byte of a referenced script | 15 |
| One step of evaluation | 7 |

Take a script of 3,000 bytes. It costs 45,000 lovelace *before it does anything*, while a typical check costs only
about 3,000 to run. So a short script matters more than a fast one. And saving a whole transaction matters more than
anything else. Most of the decisions in this tutorial come from this small table: direct payments, one script for
each kind of state, and many people in one transaction.

To find a short script, the compiler tries things out. If two parts look alike, it makes a function of them. If two
actions begin in the same way, it lets them share the beginning. Each time it compiles the result, and keeps the
idea only if the estimated fee gets lower.

> **Decision: try it, instead of following rules.** There are clever methods to find cheaper formulas, such as
> equality saturation. But when our scripts were more expensive than contracts written by hand in Aiken, the reason
> was always code that was repeated, and not the arithmetic. The price is time. The largest contract here takes
> about 10 seconds. You don't notice it much, because `vow check` doesn't need this step, and the compiler remembers
> each script that it has found. You only wait again when you change what a script checks.

## 7. Does the script do the same as the formula?

A program that tries hundreds of variants will have a mistake somewhere. If it produced a script that forgets a
check, all our proofs would be about something that isn't on the chain.

So the compiler doesn't trust itself. It takes the final bytes, and runs them on a transaction that it knows nothing
about. Each time that the script makes a choice, it follows both ways. This is only possible because these scripts
have no general loops, so the number of ways is finite. For each way that ends with "accept", it checks that the
script has verified all the conditions of the formula, and has looked at nothing else. This happens every time you
compile. If there is a difference, you get an error, and no script.

## Where a mistake could still hide

Now we can answer the question from the beginning. Go through the steps again:

| Step | If there is a mistake | Who notices |
| --- | --- | --- |
| Source to formula (1, 2, 3 and 5) | The script checks something else than you wrote | Only tests |
| Search for a proof (4) | You may miss a proof, but never get a false one | A checker of 40 lines |
| Formula to script (6) | You get no script | The comparison in step 7 |
| Your promises | A theft that is proved safe | You |

The last row was the subject of chapter 7. **The first row is the weak one.** If the compiler misunderstands an
action, then the script and the proof are both about the same misunderstanding, and they agree with each other.
Nearly all the mistakes that we have found so far were of this kind. The
[decisions](../decisions.md#what-an-adversary-found) list them.

What protects you there is testing. For each protocol in this repository, there is a second version, written in
Aiken by hand. Every transaction of every journey is changed in all the ways that we could think of, and each time
both versions have to give the same answer. You can do this for your own contract with `vow versus`. It is a good
test, but it isn't a proof.

So if you want to audit the compiler, you now know where to look. Read `Elab.roc`, `Rule.roc`, `Tighten.roc` and
`Lower.roc`. They are about a quarter of its 14,600 lines. Vow uses no other libraries, so there is nothing else to
read, except for the Roc compiler and its platform.

## What a wallet gets

The wallet of someone who uses the contract knows nothing about Vow. It needs the script, and it has to know what goes
in the datum and in the redeemer. `vow build` writes this down as a blueprint, which is a standard format
([CIP-57](https://cips.cardano.org/cip/CIP-57)) that Aiken and other tools use too:

```console
$ vow build short.vow | head -44 | cut -c 1-160
{
  "preamble": { "title": "Vault", "description": "Needs protocol version 11", "version": "0.0.0", "plutusVersion": "v3" },
  "validators": [
    {
      "title": "vault.pool.spend",
      "datum": {
        "title": "Pool",
        "description": "The address has no staking part",
        "purpose": "spend",
        "schema": {
          "dataType": "list",
          "items": [
            {
              "title": "id",
              "description": "the name of its tokens: blake2b_224 of the output index (one byte) and transaction id of the input that makes it unique",
              "$ref": "#/definitions/ByteArray"
            }
          ]
        }
      },
      "redeemer": {
        "purpose": "spend",
        "schema": {
          "anyOf": [
            {
              "title": "redeem",
              "dataType": "constructor",
              "index": 0,
              "fields": [
                { "title": "input", "description": "position of the input of the state", "$ref": "#/definitions/Int" },
                { "title": "output", "description": "position of the output that continues the state", "$ref": "#/definitions/Int" }
              ]
            },
            {
              "title": "last redeem",
              "dataType": "constructor",
              "index": 1,
              "fields": [{ "title": "input", "description": "position of the input of the state", "$ref": "#/definitions/Int" }]
            }
          ]
        }
      },
      "parameters": [{ "title": "asset_policy", "schema": { "$ref": "#/definitions/ByteArray" } }, { "title": "asset_name", "schema": { "$ref": "#/definitions/B
      "compiledCode": "59026e0101002223293754005229001914800c8a40064526ea800a4526ea80224520072232329008c9bac00c91499abd8375a0046ead400e4520052293375e00401569919
```

First comes the datum of a `Pool`. It is a list with one item, the hash that its shares are named after, and the
description says how to compute it. A pool isn't `staked by` anyone, so its address has no staking part, and the script
refuses one that does. Then comes the redeemer, with one alternative for each way to spend a pool. For `redeem`, the
wallet has to give two positions: where the pool is among the inputs, and where it is among the outputs.

Then come the `parameters`. We wrote `protocol Vault(asset: Asset)` and never said which asset, and the compiler didn't
ask. It makes one script for all of them, so its proof is about all of them too. Whoever wants a vault for Gold gives the script
the policy and the name of Gold, for example with `aiken blueprint apply`. Only then does it have an address. Before that,
they can run the small programs under `conditions`, which refuse values for which the proof doesn't hold.

The rest of the file describes how to create a pool, which mints its shares, and defines names like `Int`. It ends
with what you know from the other chapters: the promises, and what the contract assumes. If someone could create a
state without any script, the program that tells whether it is well-formed is there too, next to the script. This
contract doesn't need one, because each pool has shares.

The wallet has to do the rest. A blueprint describes the data, but it doesn't say which outputs a transaction needs, nor
how much each of them holds. For this, you read the contract, or `vow rules`. The wallet then builds the transaction,
finds the positions and the signatures, and computes the rounded amounts. There is no library for this yet.

Next: [Decisions to question](14-questions.md)
