# 1. A box that opens on a day

Bob's birthday is in three months, and Alice wants to give him 100 ada. She would like to send them today, before
she forgets. But Bob is impatient, and he shouldn't be able to touch them before the day. How does she do that?

She can lock the ada in a contract. Here it is, complete:

```vow
# box.vow
protocol Gift

state Box(friend: Owner, day: Time)

open by friend, after day
  box -> anywhere : rest
```

You can almost read it aloud. There is a box, which remembers a friend and a day. The friend can open it after that
day, and then everything inside can go anywhere.

You don't write a validator, a redeemer type or a datum encoding. The compiler derives all of them from these lines.
In this chapter we'll read the lines one by one, try to open the box too early, and find out what Bob can be sure
of.

## State, action, flow

The contract has three parts, and every Vow contract is made of them.

A **state** is something that exists on the chain. It is a UTxO, and its fields are in the datum. `Box` has two
fields. `day` is a `Time`, which is a moment in milliseconds, as on Cardano. `friend` is an `Owner`, which means
someone who can approve a transaction: a person who signs with a key, or another script that agrees.

An **action** is something that people can do with a state. This one is called `open`. `by friend` says who has to
approve it, and `after day` says when. Inside an action, you refer to the state by its name in lower case, so `box`
is the `Box` that Bob is opening.

A **flow** says where value goes, as in `from -> to : amount`. The amount here is `rest`, which means everything
that is left in the box. And a box can't stay on the chain with nothing in it, because every UTxO on Cardano has to
hold some ada. So when the `rest` leaves, the box is gone: `rest` always ends the state.

But why does the ada go to `anywhere`, and not to Bob? Because Bob has to sign this transaction, and he won't sign
one that sends his gift to someone he doesn't like. He may want it in his wallet, or he may send it straight to a
bike shop. That is his business, so the script doesn't check it. `anywhere` always means this: *no script looks at
this end of the flow*. It never gives permission to anyone. Only `by` does that.

## Trying to open it too early

Does it work? You can find out without a wallet or a test network, by telling a story. Vow calls it a journey, and
each line is one transaction:

```
# box.journey
alice creates box(bob, 5000) holding 100_000_000 ada as gift
rejected at 4000 to 4100: bob open() on gift
rejected at 5000 to 5100: carol open() on gift
at 5000 to 5100: bob open() on gift
```

Alice creates a box for Bob that opens at time 5000. We use such a tiny time because it is easier to read than a
real one. She puts in 100 ada, which we have to write in lovelace. `as gift` gives this box a name, so that the next
lines can say which one they mean.

Then Bob tries too early. `at 4000 to 4100` is the validity interval of his transaction. Next, Carol tries on the
right day, but it isn't her gift. We expect both to fail, and `rejected` says so. At last, Bob opens his gift on
time.

```console
$ vow play box.vow box.journey
Box 144 bytes
line 2: fee 169_109, 312 bytes, cpu 0, mem 0
line 3: fee 180_929, 510 bytes, cpu 2_475_927, mem 13_325  rejected by Box script
line 4: fee 179_567, 475 bytes, cpu 3_031_903, mem 15_725  rejected by Box script
line 5: fee 181_278, 510 bytes, cpu 4_356_283, mem 17_026
total fee 350_387
```

All went as we expected. If it hadn't, you would see `UNEXPECTED` in that line. The line numbers are those of the
file, and its first line is the comment. The rest of each line says what the transaction would cost: the fee in
lovelace, its size, and the CPU and memory that the scripts used. The total leaves out the two rejected ones,
because a wallet runs the script before it sends anything, and would have stopped there.

Nothing was sent anywhere. `vow play` compiles the contract to a real script and runs it on your computer, with
transactions that it makes up. The fees are estimates, with the prices of the mainnet.

Now look at line 2, where Alice creates the box. It used no CPU at all. Is that a mistake? No: **on Cardano, no
script runs when you create a UTxO at its address.** The script only runs when someone spends it. So if Alice had
written nonsense in the datum, such as a friend who doesn't exist, nothing would have stopped her. Remember this,
because many surprises of the next chapters come from it. Chapters 5 and 7 show what to do about them.

## What the script checks

You can also ask what the script demands from a transaction. This is the most useful command for reviewing a
contract, because it shows what the script really does, and not what someone meant it to do:

```console
$ vow rules box.vow
Box: open
  no hints
  fact approved by box.friend
  fact now.from - box.day >= 0
```

There is one way to spend a `Box`, which is to `open` it, and the script checks two things. The friend in the datum
has to approve. And `now.from`, which is the start of the validity interval, can't be before the day. (Chapter 3
explains what `no hints` means.)

Nothing checks where the ada goes, as we said. Nothing checks the amount either, because the ledger already makes
sure that no ada gets lost.

How does the script know that Bob has signed, if several people have? It doesn't search for him. The transaction says
where to look, in the redeemer, and the script checks that it finds Bob there:

```console
$ vow build box.vow box.journey | grep -A 4 redeemer
      "redeemer": {
        "title": "open",
        "description": "position of the signer, or of the withdrawal if a script approves",
        "purpose": "spend",
        "schema": { "$ref": "#/definitions/Int" }
```

`vow build` gives you the script and says how to use it, in the same format as the `plutus.json` of Aiken. These lines
describe the redeemer of `open`. Bob signs with a key, so it is one number, an `Int`: the position of his key among
those that have signed. (A script can't sign, and chapter 10 shows how it approves.) If someone gives a wrong
position, their transaction fails, and that is all.

> **Inside the compiler.** Reading at a position is cheaper than searching in a loop, and it has another advantage.
> A script without loops has a finite number of paths, so the compiler can go through all of them and compare the
> script with the rules that you just saw. Chapter 13 shows how.

## What can Bob be sure of?

Bob hears about his gift. Alice shows him the contract, and he wonders: "When the day comes, will I really be able
to open it?" We tried it once, with one date and one amount. That is a good sign, but Bob would like to know it for
his box, whatever the numbers are.

So let's add a **promise**. It doesn't tell the script what to check. It says what must be true because of what the
script checks:

```vow
# box.vow, continued
promise openable: friend can open
```

`openable` is just a name that you choose, so that the answer can mention it. `vow check` tries to prove all
promises:

```console
$ vow check box.vow
openable: proved for every well-formed `Box`
```

It is proved, for all friends, all days and all amounts. (Chapter 7 explains why it says "for every well-formed
`Box`".)

`can` is a strong word. It means that Bob needs nobody else, and that no check of the script can stop him once the
day has come. He still needs his key, a little ada for the fee, and a transaction that fits the limits of the chain.

To see that the compiler doesn't say yes to everything, let's break the promise on purpose. What if it said that
*anyone* can open the box? Copy `box.vow` to `wrong.vow`, remove the line with `-`, and add the one with `+`:

```diff
# wrong.vow, from box.vow
-promise openable: friend can open
+promise openable: anyone can open
```

```console
$ vow check wrong.vow
openable: NOT PROVED for open also needs the approval of box.friend.
```

That is right: Carol can't open it without Bob.

Now go back to the correct promise, and make a mistake in the action instead. This box can only be opened after the
day *and* before the day:

```diff
# wrong.vow, from box.vow
-open by friend, after day
+open by friend, after day, before day
```

```console
$ vow check wrong.vow
wrong.vow:6:1: `open` is never possible: its conditions can't all hold during a whole interval.
```

This time the compiler refuses the contract itself. Nobody could ever open such a box, so whatever Alice puts in it
would be lost. It isn't a theft, but for Bob the result is the same. In Vow, **being stuck is as bad as being
robbed**, and you'll often write promises with `can` to make sure that nobody is.

## Two boxes at once

Alice wasn't the only one with this idea, and Bob has two boxes to open. He can do it in one transaction:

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

How do you read the last line of the journey? If you come from another chain, probably as "Bob opens the first box,
*then* the second one". But that isn't what happens on Cardano. There is one finished transaction, which spends both
boxes. The script runs once for each, and both times it looks at that same transaction. Neither box is opened first.

This is the main idea of Vow: **a transaction is one moment, and nothing in it comes before anything else.** You
describe what is true before the transaction and after it, and there is nothing in between.

With birthday gifts it makes no difference. It will when a hundred people trade against the same pool, in chapter 6.
Where there is no order, nobody can cheat by going first.

> **Decision: a transaction is an equation, not a program.** In most contract languages, calls happen one after the
> other, and each one sees what the previous one did. Vow could have offered this on Cardano too, but it would hide
> what really happens. So there is no "then" in the language. What we gain is that nobody can profit from the order,
> and that a proof only has to compare two states instead of following steps. What we lose is every protocol that
> really needs steps. We looked for one among 25 common protocols, and didn't find any. The [design
> document](../../vow-a-language-for-cardano-protocols.md) says what else would prove this choice wrong.

## Try it

Bob is going to need his bike before his birthday. Alice agrees to let him open the box early, if she approves too.
Add a field for Alice, and an action `early`. When two people have to approve, write `by a, b`.

<details>
<summary>Answer</summary>

```vow
# early.vow
protocol Gift

state Box(giver: Owner, friend: Owner, day: Time)

open by friend, after day
  box -> anywhere : rest

early by giver, friend
  box -> anywhere : rest

promise openable: friend can open
```

```console
$ vow check early.vow
openable: proved for every well-formed `Box`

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

There are two ways to spend the box now. `open` needs Bob and the day, and `early` needs both people and no day.

What happens if you add `promise soon: friend can early`? The compiler doesn't prove it, because `early` also needs
someone else's approval. Bob can only rely on Alice's kindness here, and it is good that the contract says so.

</details>

Next: [Paying someone](02-paying.md)
