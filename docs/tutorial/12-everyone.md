# 12. Lists and totals

An artist and a studio made a picture together. Each time that somebody sells it, they would like to get a part of
the price: 5% for the artist, and 2.5% for the studio. Another picture has one artist and no studio, and a third one
was made by ten people. How can one contract pay all of them, when it doesn't know how many there are?

This is the first question of this chapter. The second one is about the token of chapter 11: how can you be sure
that it never escapes from its rules, when you can't even list who has it? They look different, but both need a
statement about *every* element of something, however many there are.

## Paying everyone in a list

Each listing carries a list of people with their parts:

```vow
# royalty.vow
protocol Royalty

type Cut(to: Party, share: Fraction)

state Listing(seller: Party, price: Money, cuts: List<Cut>) staked by seller

buy by anyone
  anywhere -> seller : price
  anywhere -> c.to : price * c.share, each c in cuts, rounding for c
  listing -> anywhere : rest

cancel by seller
  listing -> seller : rest

promise paid: buy -> seller : price
promise royal: buy -> c.to : price * c.share, each c in cuts
```

The new part is `each c in cuts`. It turns one flow into many. For each element of the list, which is called `c`
here, there is one payment to `c.to`. The promise says the same, in the same words.

```
# royalty.journey
alice creates listing(alice, 101 Usd, [Cut(artist, 1/20), Cut(studio, 1/40)]) holding 1 Monet as monet
bob buy() on monet
alice creates listing(alice, 101 Usd, []) holding 1 Degas as degas
bob buy() on degas
```

What does Bob pay for the Monet? Work it out before you go on. Alice gets 101 Usd. The artist gets 101 / 20, which
is 5.05 and is rounded up to 6. The studio gets 101 / 40, which is rounded up to 3. So Bob pays 110 Usd, and not
101. The parts come *on top of* the price. A buyer should know this before they sign.

```console
$ vow check royalty.vow
paid: proved
royal: proved for every well-formed `Listing`

$ vow play royalty.vow royalty.journey
Listing 338 bytes
line 2: fee 183_145, 631 bytes, cpu 0, mem 0
line 3: fee 202_599, 875 bytes, cpu 19_736_214, mem 38_552
line 4: fee 175_621, 460 bytes, cpu 0, mem 0
line 5: fee 191_401, 665 bytes, cpu 8_002_220, mem 19_288
  NEVER USED: Listing cancel
total fee 752_766
```

The Degas has an empty list, so Alice is the only one who gets paid, and the same contract handles it.

You may want to call this a loop, but it is less than that. What each person gets can depend on the state and on
their own element, and on nothing else. For example, Bob can't add a tip for everybody:

```diff
# wrong.vow, from royalty.vow
-buy by anyone
+buy(tip) by anyone
   anywhere -> seller : price
-  anywhere -> c.to : price * c.share, each c in cuts, rounding for c
+  anywhere -> c.to : tip ada, each c in cuts
```

```console
$ vow check wrong.vow | head -1
wrong.vow:10:3: What each person gets can only depend on the state and on them.
```

> **Decision: a condition on each element, not a loop.** Why so strict? Because then a proof about one person is a
> proof about all of them, however long the list is. A real loop could do more, for example take a fee from the
> *sum* of all parts. But a proof about a sum needs another method, induction, and Vow's prover doesn't have it.
> This has a cost. The contracts of JPG Store take their fee from the sum, and our
> [marketplace](../../protocols/marketplace.vow) can't. There, a seller could put themselves in the list and ask for
> a lower price, to pay a smaller fee.

> **Inside the compiler.** This is the only loop in the scripts of Vow, apart from one over minted tokens. It walks
> along the list and the outputs at the same time. When the compiler compares the script with its source, it runs
> this part once, with an element that it knows nothing about. So the result is true for every element.

One warning, if you use this. A payment normally has a datum, which marks what it is for, as we saw in chapter 2.
Here only the first payment, to Alice, has one. The others follow it, and that is enough to tell them apart. But if
somebody in the list is a script that needs a datum, their money is stuck.

## Tokens that can't escape

Now the second question. In chapter 11, tokens stay in holdings, so that the rules always apply. The contract made
this promise about it:

    promise inside: never lowers total holding.token

We know `total` from chapter 9. There, the pool kept count of its loans. Here, nobody counts the holdings. There may
be thousands, and no transaction ever sees more than a few. So what can this promise mean?

It speaks about each transaction by itself. If tokens leave one holding, at least as many must arrive in others. If
that is true for every transaction, the tokens can never get out, and we don't have to know who has them.

Let's see if it notices an escape. Bob wants his 700 units in his wallet, out of reach of the issuer. For this,
`close` would have to forget its check that the holding is empty:

```diff
# wrong.vow, from coin.vow
 close by owner
-  require holding.token == 0
```

```console
$ vow check wrong.vow
sole: NOT PROVED for close, for example with holding.token = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
inside: NOT PROVED for close / transfer, for example with holding.token = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
```

Both promises notice. Then why do we need two? Look at the way in which `sole` fails. It says that only `transfer`
can take tokens out of a holding, and now `close` can do it too. A hurried developer may read this as "the list is
incomplete", and complete it:

```diff
# loose.vow, from wrong.vow
-promise sole: only transfer lowers holding.token
+promise sole: only transfer, close lower holding.token
```

```console
$ vow check loose.vow
sole: proved
inside: NOT PROVED for close / transfer, for example with holding.token = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
```

`sole` is happy now, and Bob can take his tokens. But `inside` still fails, because it doesn't ask *which* action
took the tokens. It asks where they went.

And if you really want people to take out tokens, when the issuer allows it? Then the action has to ask for the
issuer's approval, and the promise becomes `only withdraw lowers total holding.token`, or whatever your action is
called. Naming an action in a promise doesn't make it safe. It only tells the reader where to look.

> **Inside the compiler.** This promise was the hardest one to get right, because the scripts must never count one
> new holding twice. In an earlier version, Mallory could steal like this. She creates a holding by hand, with
> exactly the datum that a new one would get from a transfer. In one transaction, she transfers tokens to Carol, and
> also spends her own holding in a way that keeps it at the address. Now there is one output that could be either:
> the holding that Carol should get, or Mallory's, which has just stayed where it was. Both scripts accept this same
> output. So Carol's holding is never made, and Mallory can send the tokens to her wallet, out of reach of the
> rules.
>
> Our second version of the contract, in Aiken, had the same mistake. Now each of these states starts its datum with
> a tag, which says which input it was made by, and the script writes a new tag each time. So what two inputs make
> never looks the same. States with claims don't need this, because no two of them are alike. We only found this
> after four rounds of attacks. So don't assume that there is nothing left to find.

## Try it

A hundred people each send Bob some of these tokens. How many UTxOs does he have now? Can he put them together? Try
to write the action.

<details>
<summary>Answer</summary>

He has a hundred holdings, and in each of them there is some ada that he can't use. He can't put them together. In
an action, `holding` always means the one that is being spent. There is no way to say "and this other holding".

> **Decision: one state of each kind in an action.** Two would be possible, but let's see what it would cost. If two
> holdings are joined, each has a script that runs. Each of them has to check that the other one is joined with
> exactly this one. Otherwise, one deposit could count for both. All transfers would pay for this larger script,
> even the simple ones. And many of the thefts that we found had to do with taking one state for another. So we left
> it out. If you want to use Vow for tokens that people use like money, this is the first limit that you will
> notice.

</details>

Next: [From source to script](13-compiler.md)
