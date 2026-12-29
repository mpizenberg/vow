# 11. Facts from outside

A Vow contract can't see the rest of the transaction. It only knows its own states, its own flows, and who
approves. To let anything else in, there is one word: `given`.

Alice sells a painting for 30 dollars, paid in ada:

```vow
# dollars.vow
protocol Dollars(oracle: Asset)

type Quote(price: Ratio, at: Time)

let minute = 60_000

state Sale(seller: Party, usd: Int) staked by seller

buy by anyone
  given quote: Quote from oracle
  require time since quote.at >= 0
  require time since quote.at <= 10 * minute
  require quote.price > 0
  anywhere -> seller : usd * quote.price ada, rounding for seller
  sale -> anywhere : rest

cancel by seller
  sale -> seller : rest

promise recovered: seller can cancel
```

`given quote: Quote from oracle` reads a UTxO that holds the token `oracle`, and takes its datum as a
`Quote`. It is a reference input: it isn't spent, so everybody can read it at once.

```
# dollars.journey
given oracle = Feed

alice creates sale(alice, 30) holding 1 Monet as monet
rejected at 900_000 to 1_000_000: bob buy() on monet given Quote(2_000_000, 100_000)
rejected at 900_000 to 1_000_000: bob buy() on monet given Quote(2_000_000, 950_000)
rejected at 900_000 to 1_000_000: bob buy() on monet given Quote(0, 800_000)
at 900_000 to 1_000_000: bob buy() on monet given Quote(2_000_000, 800_000)
```

```console
$ vow check dollars.vow
recovered: proved for every `Sale` that passes its test

$ vow play dollars.vow dollars.journey
Sale 428 bytes
line 4: fee 174_081, 425 bytes, cpu 0, mem 0
line 5: fee 193_766, 675 bytes, cpu 6_908_418, mem 30_619  rejected by Sale script
line 6: fee 193_381, 675 bytes, cpu 5_836_865, mem 25_288  rejected by Sale script
line 7: fee 193_828, 675 bytes, cpu 7_100_999, mem 31_452  rejected by Sale script
line 8: fee 194_843, 675 bytes, cpu 13_306_028, mem 41_277
  NEVER USED: Sale cancel
total fee 368_924
```

What unit is the price in? A flow in `ada` counts lovelace, so this feed quotes **lovelace per
dollar**. The successful purchase pays 30 × 2,000,000 = 60,000,000 lovelace. A `Ratio` doesn't
encode those units. Check the feed's convention and choose an asset that only that feed controls.

Ask for the oldest *and* newest usable timestamp. At the end of the interval the quote must be
at most ten minutes old, so it must be dated at least 400,000. At the start it must already
exist, so even 950,000 is too late. Without the lower bound on age a future quote passes the age
test. Without the price check the seller could receive just the minimum ada.

A fact says *who* stated something: whoever holds that token. It doesn't say that it is true. The compiler
keeps track of this for you. Every fact that a protocol relies on is in the output of `vow build`:

```console
$ vow build dollars.vow dollars.journey | grep believes
    "`buy` believes what the holder of `oracle` publishes as `quote`"
```

And a promise that someone *can* do something fails if a fact is needed, because an oracle can stop:

```diff
# wrong.vow, from dollars.vow
+promise sold: anyone can buy
```

```console
$ vow check wrong.vow | grep sold
sold: NOT PROVED for buy also needs a statement from outside.
```

This one is good to know but no disaster. `recovered` is what counts: if the oracle dies, Alice gets her
painting back. For each protocol with an oracle, ask what people can still do without it. In
[lending.vow](../../protocols/lending.vow), a borrower can always repay.

> **Decision: facts are the only door.** A `given` is as visible as a parameter, so a reader sees at once
> what a protocol believes. Two consequences: no other contract in the transaction can weaken a Vow promise,
> and none can make a Vow script refuse, except by running into the shared limits on size and execution units.
> The price is that you can't write "only if that other script does X". The other side has to publish a fact,
> or approve as an `Owner`.

## A quote of zero

What if the quote is the other way around, in dollars per lovelace? Remove the explicit price
check as well. Will the script accept a zero quote now?

```diff
# inverse.vow, from dollars.vow
 buy by anyone
   given quote: Quote from oracle
   require time since quote.at >= 0
   require time since quote.at <= 10 * minute
-  require quote.price > 0
-  anywhere -> seller : usd * quote.price ada, rounding for seller
+  anywhere -> seller : usd / quote.price ada, rounding for seller
```

```console
$ vow rules inverse.vow | awk -v RS= '/Sale: buy/'
Sale: buy
  no hints
  fact -1 + quote.price.den >= 0
  fact -1 + fact:quote >= 0
  fact -quote.at + now.from >= 0
  fact 600000 + quote.at - now.until >= 0
  fact -1 + quote.price.num >= 0
  fact -quote.price.den * sale.usd + paid:0:ada * quote.price.num >= 0
  fact quote.at >= 0
  pays ada: paid:0:ada to sale.seller
```

The rule now has `-1 + quote.price.num >= 0`. The price has to be above zero, because the contract divides
by it. You didn't ask for that.

Think of a state that pays out at most `n / price`. After multiplying out, the script checks `got * price <=
n`. At a price of zero this is always true, and anyone can take everything.

> **Inside the compiler.** Divisions disappear when both sides are multiplied by the divisor. This is only
> right if the divisor is positive. A quotient in Vow remembers everything it was divided by, and each such
> divisor is kept above zero, by a proof or a check. Adversaries found thefts here, in earlier versions: a
> supply of zero and a stated price of zero both gave everything away.

## Rules that a token carries

An issuer wants to be able to freeze its token. Who holds the token, and how does a transfer find the rules?

```vow
# coin.vow
protocol Coin

state Rules(issuer: Owner, frozen: Int) holds ada, where rules.ada >= 1
claim Unit of Rules

state Holding(owner: Owner, token: Asset) holds token, staked by owner

launch(issuer: Owner) by anyone
  anywhere -> new rules(issuer, 0) : 2_000_000 ada

issue(n, to: Owner) by issuer
  rules -> new holding(to, Unit) : n Unit

freeze by issuer
  rules becomes rules(frozen: 1)

thaw by issuer
  rules becomes rules(frozen: 0)

transfer(n, to: Owner) by owner
  given law: Rules from token
  require law.frozen == 0
  holding -> new holding(to, token) : n token

close by owner
  require holding.token == 0
  holding -> anywhere : rest

promise sole: only transfer lowers holding.token
promise inside: never lowers total holding.token
```

The tokens are the claim of a state that holds their rules. They never go to a wallet. They live in a
`Holding`, whose owner is the staking part of the address, as in CIP-113.

`given law: Rules from token` reads a *state* as a fact. How does the script know that these are the right
rules? By chapter 5: a state keeps most of its claims. So the UTxO that holds more than half of all `Unit`
is the one and only state that issued them. The token itself leads to its rules, and there is nothing to
look up in a registry.

This works because `Unit` is a claim. Someone can put any other token of their own in a `Holding`, and then
they also decide what its rules say. That harms nobody else, but don't take a `Holding` for proof that its
token is a `Unit`.

```
# coin.journey
alice launch(alice) as rules
alice issue(1_000, bob) on rules as bobs
bob transfer(300, carol) on bobs given rules as carols
alice freeze() on rules
rejected: bob transfer(10, dan) on bobs given rules as dans
alice thaw() on rules
rejected: bob close() on bobs
bob transfer(700, dan) on bobs given rules as dans
bob close() on bobs
```

```console
$ vow check coin.vow
sole: proved
inside: proved

$ vow play coin.vow coin.journey
Holding 577 bytes, Rules 918 bytes
line 2: fee 203_333, 696 bytes, cpu 15_291_328, mem 42_542
line 3: fee 213_299, 899 bytes, cpu 23_097_040, mem 50_711
line 4: fee 211_445, 954 bytes, cpu 26_590_821, mem 60_932
line 5: fee 202_755, 695 bytes, cpu 14_440_094, mem 34_365
line 6: fee 208_387, 952 bytes, cpu 9_233_209, mem 31_148  rejected by Holding script
line 7: fee 202_755, 695 bytes, cpu 14_440_094, mem 34_365
line 8: fee 191_005, 575 bytes, cpu 6_238_825, mem 21_118  rejected by Holding script
line 9: fee 208_457, 888 bytes, cpu 25_477_455, mem 60_866
line 10: fee 188_439, 509 bytes, cpu 7_863_771, mem 24_947
total fee 1_430_483
```

Follow the ada as well as the tokens. Bob has 700 units left after his first transfer. Closing
then would let him take the tokens outside the rules. Once he transfers all 700, the empty
holding still has its ada. `close` gets it back. Chapter 12 checks what happens if you weaken this
exit.

> **Decision: no registry.** CIP-113 keeps a sorted list on chain, from each policy to its rules. Vow needs
> none, and nobody has to maintain one. In exchange, all tokens of a Vow protocol have the same policy,
> their names are hashes, and wallets that look in the CIP-113 registry won't find them. This is the
> clearest case in the language where being elegant means being incompatible.

## Try it

A state can only be read as a fact if it has a claim. What does the compiler say about `given law: Holding
from token`, and what would go wrong if it accepted this?

<details>
<summary>Answer</summary>

```diff
# wrong.vow, from coin.vow
 transfer(n, to: Owner) by owner
-  given law: Rules from token
+  given law: Holding from token
```

```console
$ vow check wrong.vow
wrong.vow:22:3: `Holding` has no claim, so nothing tells a real one from a fake.
```

Anyone can make a `Holding` with any fields, so reading one would prove nothing.

</details>

Next: [Lists and totals](12-everyone.md)
