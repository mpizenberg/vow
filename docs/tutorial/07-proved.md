# 7. What "proved" means

You have seen `proved` many times now. This chapter says exactly what it is worth, because trusting it too
much is as dangerous as not trusting it.

## What the compiler answers

| `vow check` says | It means |
| --- | --- |
| `proved` | The property follows from the generated rules under Vow's model and assumptions |
| `proved for every well-formed Order` | The proof also relies on the wallet checking that the input state is well-formed |
| `NOT PROVED` with a `vow counterexample` command | The compiler found a violation in the model and replayed a context accepted by the compiled script |
| `NOT PROVED` with numbers alone | These numbers fit the proof's hypotheses. Check whether such a state can arise |
| `NOT PROVED` without numbers | Read the reason. A missing proof alone doesn't establish that the promise is false |

A safety promise ranges over accepted transactions. A `can` promise asks a different question. Can
the named person use this action **on its own**, with the required assets and approvals, in its time
window, for each amount covered by the promise? A single blocked withdrawal can refute it. There may
be no accepted transaction to replay. And being able to exit doesn't mean anyone will submit the exit.

A replay supplies UPLC and its argument to an evaluator. It does not construct the chain history that
would give you those inputs, find a slot in the interval, or obtain real signatures. Separate three
questions when you review an example. Does the script accept it? Could the ledger include it? Can
this protocol reach the starting state?

There is also `promise fair: assumes "the oracle is honest"`. It is never checked. It puts a sentence for
readers in the output of `vow build`.

## States that nobody checked

Look at this contract. The promise is obvious:

```vow
# simple.vow
protocol Simple

state Safe(owner: Party) holds ada

open by anyone
  safe -> owner : rest

promise free: anyone can open
```

```console
$ vow check simple.vow
free: proved for every well-formed `Safe`
```

Why not just `proved`? No script runs when someone locks ada in a `Safe`. So Mallory can make one whose
owner is the number 7. Nobody can be paid at the address 7, so nobody can ever open it. The promise is false
*for that safe*, and no script could have prevented it, because none was asked.

This can't be fixed at the root without a price. A script could run at creation, if the state had a token.
Every order on an exchange would then pay for minting it. So Vow does something else. It proves the promise for
the states that are **well-formed**, those whose content makes sense: numbers are not negative, the `where`
holds, everyone named can be paid or approve. And it makes a small program that tells whether a state is
well-formed. A wallet runs it off chain, for free, before it uses a state that someone else made. `vow build`
gives its code next to the scripts.

Well-formed doesn't mean fair: an order with a terrible price is well-formed too.

Journeys check every state that they create:

```
# order.journey
rejected: mallory creates order(mallory, Gold, 3/0 Usd) holding 1_000 Gold as priceless
alice creates order(alice, Gold, 3/2 Usd) holding 1_000 Gold as order
bob take(200) on order
```

```console
$ vow play market.vow order.journey
Order 413 bytes
line 2: fee 177_205, 496 bytes, cpu 0, mem 0  rejected: Order is not well-formed
line 3: fee 177_205, 496 bytes, cpu 0, mem 0
line 4: fee 206_694, 937 bytes, cpu 22_170_393, mem 39_709
  NEVER USED: Order cancel
total fee 383_899
```

The first line is `rejected` because a price can't be divided by zero. On chain, nothing would stop it:
Mallory's order would exist, and nobody should touch it.

A genuine pool has a minting policy that checked its creation. This is why `vault.vow` can say
`proved` for `exit`. A wallet must still identify the right pool by its claim. A familiar script address
alone tells you very little.

> **Decision: say what was checked.** Before this program existed, the compiler said that such promises hold "if
> the fields make sense". Of the 61 promises that we had then, 17 rested on that condition, and nobody could
> check it. An assumption that the reader can run is much better than one that they can only read. But it
> moves work to wallets: **a wallet that skips the check gives up the guarantee.**

## How a proof works

Take a promise about `pile.vow` from chapter 3, or `fair` in the vault. To the compiler, each is the claim
that some polynomial is never negative. What it knows is a list of other polynomials that are never
negative: the checks of the script, the conditions of the state, and the fact that amounts are not below
zero.

A proof is a series of steps that each remove one quantity from the goal. To show that `goal >= 0`, find a
known fact `h >= 0` with

    scale * goal  =  factor * h + rest        scale > 0,  factor >= 0,  rest >= 0

`factor` and `rest` are simpler goals, proved in the same way, until all terms are visibly positive. Here is
the vault again. The fact is the line that the script checks, and the goal is that the price didn't fall.
After multiplying out, the goal *is* the fact, so one step is enough.

> **Decision: a small prover of our own.** SAT and SMT solvers are the usual tools. But a SAT solver works
> on bits, and multiplying two unknown 64-bit numbers already defeats it, while Plutus integers have no size
> limit at all. Products, prices and rounding are nearly everything that a DeFi contract computes, and there
> are few cases to distinguish. So the prover handles polynomials and little else. The price of this is that
> it knows no other mathematics: a true promise that needs an induction over a list can't be proved.

> **Inside the compiler.** The search for a proof is about 100 lines, full of heuristics, and could be
> wrong. It doesn't matter: each proof that it finds is replayed by a checker of [about 40
> lines](../../src/Proof.roc), which checks the polynomial identities. You still rely on the compiler to
> give it the right hypotheses and goal.

## Where a proof looks

The prover only knows what is written. This pool gives one share for each unit, and never earns anything:

```vow
# plain.vow
protocol Plain(asset: Asset)

state Pool holds asset
claim share of Pool as "PLAIN"

open(n) by anyone
  anywhere -> new pool : n asset
  pool -> anywhere : n share

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s asset

promise backed: keeps pool.asset >= share.supply
promise exit: anyone can redeem(s)
```

```console
$ vow check plain.vow
backed: proved
exit: NOT PROVED for redeem, for example with share.supply = 2, redeem.s = 1, pool.asset = 0, a transaction valid from 0 to 1.
```

`keeps` means that something is true from the creation of the state on. It is proved. So why isn't `exit`?
In the example the pool holds too little, which `backed` says can't happen. But each promise is proved by
itself, from what the *state* says, and the state says nothing. The example starts from a pool that no
transaction can lead to.

Put the condition in the state, with `where`:

```diff
# sound.vow, from plain.vow
-state Pool holds asset
+state Pool holds asset, where pool.asset >= share.supply
```

```console
$ vow check sound.vow
backed: proved
exit: proved
```

So there are two ways to say that something is always true, and the difference is important:

- `promise ... keeps` is for **readers**. It changes nothing in the scripts. It needs a state with a claim,
  because nothing checks the others when they are created.
- `where` is for the **compiler**. It is known in every proof, and every action must preserve it. Where the
  compiler can prove that an action does, it costs nothing. Where it can't, the script checks it.

> **Decision: promises never change a script.** If a promise added checks, reading it would not tell you
> whether the contract was right or whether the promise had repaired it. And removing a promise would change
> the hash of the script.

## Proved, and robbed

Chapter 4 had a theft with two proved promises. Here is another one. It is the agent of chapter 2
with the same mistake, but this author stores the price in two fields, an asset and a number:

```vow
# raise.vow
protocol Shop

state Sale(seller: Party, agent: Owner, money: Asset, price: Int) staked by seller

buy by anyone
  anywhere -> seller : price money
  sale -> anywhere : rest

raise(n, to: Asset) by agent
  require n >= price
  sale becomes sale(money: to, price: n)

promise paid: buy -> seller : price money
promise sole: only buy lowers sale.price
```

```
# raise.journey
alice creates sale(alice, mallory, Usd, 50) holding 1 Monet as monet
mallory raise(50, Junk) on monet
mallory buy() on monet
```

```console
$ vow check raise.vow
paid: proved
sole: proved

$ vow play raise.vow raise.journey
Sale 436 bytes
line 2: fee 177_117, 494 bytes, cpu 0, mem 0
line 3: fee 199_728, 778 bytes, cpu 17_287_466, mem 40_345
line 4: fee 192_891, 666 bytes, cpu 7_928_287, mem 18_956
total fee 569_736
```

Mallory gets the painting again, for 50 Junk, and this time `sole` is proved. It says that the number never
falls, and it doesn't. That this number counts `money` is in your head, not in the source. **The compiler
only knows what you tell it.** In chapter 2, the type told it: a `Money` is an amount *of an asset*, so
`sole` failed. When a number counts something, use the type that says what.

> **Decision: amounts follow their asset.** Until this tutorial was written, the `sole` of chapter 2 was proved
> too. The first idea was a new promise, `only reprice changes sale.price`. But then `sale.price.amount`
> would have kept a meaning that nobody intends, and you would have had to know that. Now the promise that
> you would write anyway means what you would expect. Looking for the cause also showed something worse. An
> action could replace the asset that a *pool* holds, and `anyone can redeem(s)` was still proved. The
> [decisions](../decisions.md#what-an-adversary-found) have the story.

## What is outside

Some things are true of no contract, in any language, and Vow doesn't claim them:

- That a token keeps its value, or that its issuer doesn't freeze it.
- That an oracle is honest.
- That a transaction gets into a block before someone else spends the same state.
- That a state still fits in a transaction, when its lists have grown.
- That another contract in the same transaction does what its users expect.

And one thing is specific to Vow: the promise is about the *source*. Chapter 13 shows how far the compiled
script is tied to it, and where only tests stand in between.

## Try it

`raise.vow` has another problem. Mallory can raise the price to a number that nobody will ever pay. Is this
covered by a promise? Which one would you write, and what does it cost Alice if it fails?

<details>
<summary>Answer</summary>

It isn't covered. `cancel` is missing too, so if nobody buys, Alice can't get her painting back. Add it,
with the promise that finds this kind of problem:

```diff
# back.vow, from raise.vow
+cancel by seller
+  sale -> seller : rest

+promise recovered: seller can cancel
```

```console
$ vow check back.vow
paid: proved
sole: NOT PROVED for cancel, for example with sale.price = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
recovered: proved for every well-formed `Sale`
```

`recovered` is proved, and `sole` isn't any more. To a promise, a sale that ends holds nothing and all its
fields count as zero, so `cancel` "lowers" the price. That is why the lists in this tutorial name the actions
that end a state: `only buy, cancel lower ...`.

It is worth writing a `can` promise for each person who has something in a state. If you can't write one,
ask how they get their assets back.

</details>

Next: [A state that becomes another](08-becoming.md)
