# 1. A box that opens on a day

Alice wants to give Bob 100 ada that he can't touch before his birthday. This is the whole contract:

```vow
# box.vow
protocol Gift

state Box(friend: Owner, day: Time) holds ada

open by friend, after day
  box -> anywhere : rest
```

Three of Vow's six concepts are already here.

- A **state** is something that exists on chain: one UTxO, with typed fields and assets. `Box` has two
  fields. `friend` is an `Owner`: someone who can approve, either a key that signs or a script that agrees.
  `day` is a `Time`, a moment in milliseconds. `holds ada` says that its ada is what the rules count. It
  doesn't say that nothing else is in the box.
- An **action** is something that people may do. `open` can only be done by the friend, and only after the
  day. An action refers to a state by its name in lower case, so `box` is the `Box` that is being opened.
  Protocols, states and types have a capital. Everything else is in lower case, with `_` between words.
- A **flow** is a movement of value, written `from -> to : amount`. `rest` is everything left, and ends the
  state.

`anywhere` is the end of a flow that no script checks: all the inputs and outputs of the transaction that belong
neither to a state nor to someone named. Only `by` gives permission. `by friend` asks for Bob's approval, and
`-> anywhere` asks for nothing, so Bob can sign a transaction that sends all the ada straight to a bike shop.

You write no validator, redeemer type or datum encoding. The compiler derives them.

## A story to test it

Tests in Vow are stories, called journeys. Each line is one transaction:

```
# box.journey
alice creates box(bob, 5000) holding 100_000_000 ada as gift
rejected at 4000 to 4100: bob open() on gift
rejected at 5000 to 5100: carol open() on gift
at 5000 to 5100: bob open() on gift
```

`as gift` names the new UTxO, so that later lines can use it. `at 4000 to 4100` is the validity interval of
the transaction, in milliseconds. We use tiny times to make the arithmetic easy. Amounts of `ada` are
in lovelace. `rejected` means the attempt must fail and the gift remains available for the next line.

```console
$ vow play box.vow box.journey
Box 144 bytes
line 2: fee 169_109, 312 bytes, cpu 0, mem 0
line 3: fee 180_929, 510 bytes, cpu 2_475_927, mem 13_325  rejected by Box script
line 4: fee 179_567, 475 bytes, cpu 3_031_903, mem 15_725  rejected by Box script
line 5: fee 181_278, 510 bytes, cpu 4_356_283, mem 17_026
total fee 350_387
```

Read the line numbers against the file, including its comment. Line 3 has Bob's approval but starts
too early. Line 4 starts on time but has only Carol's approval. On line 5 both checks pass. If any of
those outcomes changed you would see `UNEXPECTED`.

`vow play` compiles and runs the actual UPLC in a local model. It builds script contexts with simulated
wallets and estimates fees using the repository's mainnet cost parameters. The first size is the script's.
Each attempt then shows lovelace, transaction bytes, CPU and memory. The total leaves out rejected attempts,
because a wallet that evaluates the script doesn't submit them. Nothing is submitted here, and the model
doesn't check wallet balances across transactions.

Why zero CPU on line 2? **Creating an output at a script address doesn't invoke its spending validator.**
Alice could even put nonsense in the datum. In chapters 5 and 7 we'll see two ways to deal with that. She
could also put other tokens in the box, and nothing would tell. That is harmless: `rest` gives them to Bob
with the ada, and an action that keeps a state must leave the assets it doesn't mention exactly as they are.

## What the script checks

```console
$ vow rules box.vow
Box: open
  no hints
  fact approved by box.friend
  fact now.from - box.day >= 0
```

There is one way to spend a `Box`, called `open`. It requires two facts: the friend approved, and the start
of the validity interval is not before the day. Nothing else needs a check. The ledger already balances the
transaction, so if the box is an input and Bob signs, he decides where the ada goes.

The redeemer is derived too. `vow build` gives the scripts and describes their arguments.
Here, the redeemer is a single number.

```console
$ vow build box.vow box.journey | grep redeemer
        { "action": "open", "tag": null, "redeemer": ["signature, or withdrawal of the script that approves"] }
```

> **Inside the compiler.** The script never searches the transaction. The redeemer says *where* the
> signature is, and the script checks that this position holds the right one. A wrong position only makes
> the transaction fail. This is cheaper than a loop, and it matters for safety as well: scripts without
> loops have a finite number of paths, so the compiler can compare each compiled script, completely, with
> the list of conditions that it derived from the source. Whether that list means what you wrote is another
> question. Chapter 13 has both.

## A first promise

Rules say what a script checks. A **promise** says what must be true because of it:

```vow
# box.vow, continued
promise openable: friend can open
```

```console
$ vow check box.vow
openable: proved for every `Box` that passes its test
```

`openable` is a name that you choose. It means nothing to the compiler, which only repeats it in its answers.

Try two changes, each on a copy of `box.vow`: remove the lines with `-` and add those with `+`. First, leave
the action alone and *claim* that anyone can open the box:

```diff
# wrong.vow, from box.vow
-promise openable: friend can open
+promise openable: anyone can open
```

```console
$ vow check wrong.vow
openable: NOT PROVED for open also needs someone else's approval.
```

Then keep the original promise and give the action an empty time window:

```diff
# wrong.vow, from box.vow
-open by friend, after day
+open by friend, after day, before day
```

```console
$ vow check wrong.vow
wrong.vow:6:1: `open` is never possible: its conditions can't all hold during a whole interval.
```

This error doesn't come from the promise. Vow refuses any action that it can tell nobody could ever use: here,
whatever is in the box would be lost.

`can` is a strong word. It means that this person needs nobody else's approval, no statement from outside,
and that no check of the script can stop them once the action's own time window is open. If the action takes
an amount, the promise covers all eligible amounts. Bob still needs his key or the cooperation of his
approving script, enough ada for fees and a transaction that fits. This is how you look for stuck funds.
*Being stuck is as bad as being robbed* is one of the design principles of Vow.

The correct promise is proved "for every `Box` that passes its test". Chapter 7 explains what this test is.

## The idea behind the language

Two boxes can be opened in one transaction:

```
# two.journey
alice creates box(bob, 5000) holding 100_000_000 ada as first
alice creates box(bob, 5000) holding 50_000_000 ada as second
at 5000 to 5100: bob open() on first, bob open() on second
```

```console
$ vow play box.vow two.journey
Box 144 bytes
line 2: fee 169_109, 312 bytes, cpu 0, mem 0
line 3: fee 169_109, 312 bytes, cpu 0, mem 0
line 4: fee 184_730, 559 bytes, cpu 8_712_566, mem 34_052
total fee 522_948
```

It is tempting to read the last line as "Bob opens the first one, then the second one". That is not what
happens on Cardano. Both scripts judge the same finished transaction, and there is no first or second.

> **Decision: a transaction is an equation, not a program.** In most contract languages, calls happen in
> order and each sees the effects of the one before. Imported to Cardano, this hides what really happens.
> Vow has no "then". `box.ada` is the amount before the transaction, `final box.ada` is the amount after it,
> and `total` sums over it. There is no other moment. In return, there is no order to exploit, and proofs
> compare two states instead of following steps. The [design
> document](../../vow-a-language-for-cardano-protocols.md) says what would prove this choice wrong: common
> protocols that really need steps. None of the 25 in this repository did.

## Try it

Bob should be able to open the box early if Alice agrees. Add a field for Alice and an action `early`. `by
a, b` means that both have to approve.

<details>
<summary>Answer</summary>

```vow
# early.vow
protocol Gift

state Box(giver: Owner, friend: Owner, day: Time) holds ada

open by friend, after day
  box -> anywhere : rest

early by giver, friend
  box -> anywhere : rest

promise openable: friend can open
```

```console
$ vow check early.vow
openable: proved for every `Box` that passes its test

$ vow rules early.vow
Box: open
  no hints
  fact approved by box.friend
  fact now.from - box.day >= 0

Box: early
  no hints
  fact approved by box.giver
  fact approved by box.friend
```

If you try `promise soon: friend can early`, it is not proved, because it also needs someone else's
approval.

</details>

Next: [Paying someone](02-paying.md)
