# 12. Lists and totals

This chapter has the last two features. One pays everybody in a list. The other makes a promise about all
states of a kind at once.

## Paying everyone

A sale on an NFT market pays the seller, and royalties to any number of artists:

```vow
# royalty.vow
protocol Royalty

type Cut(to: Party, share: Fraction)

state Listing(seller: Party, price: Money, cuts: List<Cut>) staked by seller

buy by anyone
  caller -> seller : price
  caller -> c.to : price * c.share, each c in cuts, rounding for c
  listing -> caller : rest

cancel by seller
  listing -> seller : rest

promise paid: buy -> seller : price
promise royal: buy -> c.to : price * c.share, each c in cuts
```

```
# royalty.journey
alice creates listing(alice, 101 Usd, [Cut(artist, 1/20), Cut(studio, 1/40)]) holding 1 Monet as monet
bob buy() on monet
alice creates listing(alice, 101 Usd, []) holding 1 Degas as degas
bob buy() on degas
```

```console
$ vow check royalty.vow
paid: proved
royal: proved for every `Listing` that passes its test

$ vow play royalty.vow royalty.journey
Listing 338 bytes
line 2: fee 183_145, 631 bytes, cpu 0, mem 0
line 3: fee 202_579, 875 bytes, cpu 19_614_158, mem 38_360
line 4: fee 175_621, 460 bytes, cpu 0, mem 0
line 5: fee 191_484, 665 bytes, cpu 8_194_220, mem 20_488
  NEVER USED: Listing cancel
total fee 752_829
```

`each c in cuts` turns one flow into many, each with an output of its own. The promise has the same form.
Try pricing the first transaction before building it. The seller receives 101 Usd, the artist
receives `ceil(101/20) = 6`, and the studio receives `ceil(101/40) = 3`. That is **110 Usd**
plus the ada to carry the outputs and pay fees. The cuts are added to the price. Each fraction is
bounded individually, but their sum can exceed one. The second sale needs only the seller's output.

One warning. The payment to the seller carries the reference of chapter 2, but the outputs of `each` that
come after it have no datum. If someone in the list is a script that needs one, their money is locked.

It looks like a loop, but it is less. What each person gets can only depend on the state and on their own
element. It can't depend on a number that the buyer chooses, or on the other elements:

```diff
# wrong.vow, from royalty.vow
-buy by anyone
+buy(tip) by anyone
   caller -> seller : price
-  caller -> c.to : price * c.share, each c in cuts, rounding for c
+  caller -> c.to : tip ada, each c in cuts
```

```console
$ vow check wrong.vow | head -1
wrong.vow:10:3: What each person gets can only depend on the state and on them.
```

> **Decision: a condition on each element, not a loop.** A general loop would let you write a fee on the
> *sum* of all cuts. But a proof about a sum needs induction, and the prover has none. With `each`, a proof
> about one element is a proof about all. What you can't write is real: JPG Store's contracts take their fee
> from the sum, and Vow's [marketplace](../../protocols/marketplace.vow) can't. A seller could name
> themselves in the list to pay a lower fee.

> **Inside the compiler.** This is the only loop in a Vow script, apart from one over minted tokens. It goes
> through two lists together: the cuts and the outputs. The comparison of the script with its source runs
> the body once, on an unknown element, and so covers lists of any length.

## Tokens that can't escape

Take `coin.vow` from chapter 11 again. Its second promise was:

    promise inside: never lowers total holding.token

In chapter 9, `total` was about states that belong to a pool, which keeps count. No state keeps count of all
holdings. Here it means something else: in every transaction, what leaves one holding goes to another. So no
token ever gets to a normal wallet, where the rules don't apply.

Remove just the guard on `close`. Which promise catches it?

```diff
# wrong.vow, from coin.vow
 close by owner
-  require holding.token == 0
```

```console
$ vow check wrong.vow
sole: NOT PROVED for close, for example with holding.token = 50001, a transaction valid from 2 to 3. `vow counterexample` gives a transaction that does it.
inside: NOT PROVED for close / transfer, for example with holding.token = 50001, a transaction valid from 2 to 3. `vow counterexample` gives a transaction that does it.
```

Both promises catch this change. What if you decide that `close` belongs on the list of permitted
actions and add it to `sole`?

```diff
# loose.vow, from wrong.vow
-promise sole: only transfer lowers holding.token
+promise sole: only transfer, close lower holding.token
```

```console
$ vow check loose.vow
sole: proved
inside: NOT PROVED for close / transfer, for example with holding.token = 50001, a transaction valid from 2 to 3. `vow counterexample` gives a transaction that does it.
```

`sole` now allows the escape. `inside` still catches it because it asks where the tokens went.
If you really want an issuer-approved withdrawal, require the issuer's approval in the action and
list that action as an exception in the promise. A list of exceptions alone checks no signatures.

This promise needs care in the scripts. Two transfers in one transaction must not count the same new
holding. And there is a subtler problem.

> **Inside the compiler.** An earlier version could be robbed like this. Mallory makes a holding by hand,
> with exactly the datum that a transfer would write into a new one. Then she uses it in the same
> transaction as a transfer. It stays at the same address, so its *continuation* looks just like the new
> holding. The transfer takes it for the recipient's, and the tokens go anywhere. The independent Aiken
> version had the same bug. The fix is a tag: a state without claims starts its datum with the index of the
> input that makes it, and the script writes it anew each time. So what two inputs make never looks the same.
> A state with claims needs no tag, because its identity is unique. This was found last, by writing one more
> protocol, after four rounds of attacks. Assume that there is another one.

## Try it

Bob gets a hundred payments of this token. How many UTxOs does he have, and can he join them? Try to write
the action.

<details>
<summary>Answer</summary>

He has a hundred, each with its own ada, and he can't join them. An action is about *one* state of a kind.
`holding` always means the one that is being spent, and there is no way to name a second one.

> **Decision: one state of a kind.** Two would be possible. But each script would have to check that the
> other one is joined with exactly this one, or a deposit could count twice. Promises would have to judge
> both together, and every simple transfer would pay for the larger script. Taking one state for another
> also caused several of the thefts above. If you want to use Vow for tokens that people hold in wallets,
> this is the limit that you will meet first.

</details>

Next: [From source to script](13-compiler.md)
