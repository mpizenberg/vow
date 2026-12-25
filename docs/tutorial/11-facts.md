# 11. Facts from outside

A Vow contract can't see the rest of the transaction. It only knows its own states, its own flows, and who
approves. To let anything else in, there is one word: `given`.

Alice sells a painting for 30 dollars, paid in ada:

```vow
# dollars.vow
protocol Dollars(oracle: Asset)

type Quote(price: Ratio, at: Time)

state Sale(seller: Party, usd: Int) staked by seller

buy by anyone
  given quote: Quote from oracle
  require time since quote.at <= 600_000
  caller -> seller : usd * quote.price ada, rounding for seller
  sale -> caller : rest

cancel by seller
  sale -> seller : rest

promise mine: seller can cancel
```

`given quote: Quote from oracle` reads a UTxO that holds the token `oracle`, and takes its datum as a
`Quote`. It is a reference input: it isn't spent, so everybody can read it at once.

```
# dollars.journey
given oracle = Feed

alice creates sale(alice, 30) holding 1 Monet as monet
rejected at 900_000 to 1_000_000: bob buy() on monet given Quote(2_000_000, 100_000)
at 900_000 to 1_000_000: bob buy() on monet given Quote(2_000_000, 800_000)
```

```console
$ vow check dollars.vow
mine: proved for every `Sale` that passes its test

$ vow play dollars.vow dollars.journey
Sale 418 bytes
line 4: fee 174081, 425 bytes, cpu 0, mem 0
line 5: fee 193051, 669 bytes, cpu 6114073, mem 26390
line 6: fee 194114, 669 bytes, cpu 12454195, mem 36884
  NEVER USED: Sale cancel
total fee 561246
```

A quote may be ten minutes old. Its age is counted at the *end* of the interval here, because an old quote
is what the buyer wants to use (chapter 4).

A fact says *who* stated something: whoever holds that token. It doesn't say that it is true. The compiler
keeps track of this for you. Every fact that a protocol relies on is in the output of `vow build`:

```console
$ vow build dollars.vow dollars.journey | grep believes
    "`buy` believes what the holder of `oracle` publishes as `quote`"
```

And a promise that someone *can* do something fails if a fact is needed, because an oracle can stop:

```console
$ (cat dollars.vow; echo; echo "promise sold: anyone can buy") > wrong.vow; vow check wrong.vow | grep sold
sold: NOT PROVED for buy also needs a statement from outside.
```

This one is good to know but no disaster. `mine` is what counts: if the oracle dies, Alice gets her painting
back. For each protocol with an oracle, ask what people can still do without it. In
[lending.vow](../../protocols/lending.vow), a borrower can always repay.

> **Decision: facts are the only door.** A `given` is as visible as a parameter, so a reader sees at once
> what a protocol believes. Two consequences: no other contract in the transaction can weaken a Vow promise,
> and none can make a Vow script refuse, except by wanting an output at the same position, or by running
> into the shared limits on size and execution units. The price is that you can't write "only if that other
> script does X". The other side has to publish a fact, or approve as an `Owner`.

## A quote of zero

What if the quote is the other way around, in dollars per ada?

```console
$ sed 's/usd \* quote.price/usd \/ quote.price/' dollars.vow > inverse.vow

$ vow rules inverse.vow | awk -v RS= '/Sale: buy/'
Sale: buy
  hints 
  fact -1 + quote.price.den >= 0
  fact -1 + fact:quote >= 0
  fact 600000 + quote.at - now.until >= 0
  fact -1 + quote.price.num >= 0
  fact -quote.price.den * sale.usd + paid:0:ada * quote.price.num >= 0
  fact quote.at >= 0
  pays ada: paid:0:ada
```

The rule now has `-1 + quote.price.num >= 0`. The price has to be above zero, because the contract divides
by it. You didn't ask for that.

Think of a state that pays out at most `n / price`. After multiplying out, the script checks `got * price <=
n`. At a price of zero this is always true, and the caller can take everything.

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
  caller -> new rules(issuer, 0) : 2_000_000 ada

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

promise mine: only transfer lowers holding.token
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
bob transfer(10, dan) on bobs given rules as dans
```

```console
$ vow check coin.vow
mine: proved
inside: proved

$ vow play coin.vow coin.journey
Holding 515 bytes, Rules 915 bytes
line 2: fee 203403, 696 bytes, cpu 14840063, mem 45110
line 3: fee 215292, 936 bytes, cpu 24467580, mem 56111
line 4: fee 213759, 1027 bytes, cpu 27179728, mem 60736
line 5: fee 202764, 694 bytes, cpu 14666051, mem 35765
line 6: fee 210032, 1025 bytes, cpu 6768810, mem 23187
line 7: fee 202764, 694 bytes, cpu 14666051, mem 35765
line 8: fee 213671, 1025 bytes, cpu 27179728, mem 60736
total fee 1461685
```

> **Decision: no registry.** CIP-113 keeps a sorted list on chain, from each policy to its rules. Vow needs
> none, and nobody has to maintain one. In exchange, all tokens of a Vow protocol have the same policy,
> their names are hashes, and wallets that look in the CIP-113 registry won't find them. This is the
> clearest case in the language where being elegant means being incompatible.

## Try it

A state can only be read as a fact if it has a claim. What does the compiler say about `given law: Holding
from token`, and what would go wrong if it accepted this?

<details>
<summary>Answer</summary>

```console
$ sed 's/given law: Rules/given law: Holding/' coin.vow > wrong.vow; vow check wrong.vow
wrong.vow:22:3: `Holding` has no claim, so nothing tells a real one from a fake.
```

Anyone can make a `Holding` with any fields, so reading one would prove nothing.

</details>

Next: [Lists and totals](12-everyone.md)
