# 11. Facts from outside

Alice wants 30 dollars for a painting, and the buyer pays in ada. How many ada is that?

You can look it up. A script can't. It only sees its own transaction, and there is no price of the dollar in it. The
buyer could tell it, but the buyer would say that a dollar is worth very little. So the price has to come from
someone else, and the contract has to say who that is.

In Vow, there is one word to let such information in: `given`. In this chapter, we'll use it for the price of a
dollar, and see what happens when this price is old, or zero, or missing. Then we'll use the same word for something
quite different: a token that brings its own rules along.

## The price of a dollar

Some people publish prices on the chain. Such a service is called an *oracle*. It keeps a UTxO with the current
price in its datum. How do you recognize it? By a token that only the oracle has:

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

`given quote: Quote from oracle` means: there is a UTxO with the token `oracle`, take its datum as a `Quote`, and
call it `quote`. The UTxO is only read, not spent. So a hundred people can use the same price at the same time.

A quote has a price, and the time at which it was published. In a journey, you write what the oracle says after
`given`:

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
recovered: proved for every well-formed `Sale`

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

Bob's transaction is always valid from 900,000 to 1,000,000. Look at what he tries:

- **Line 5: an old price.** It is from 100,000, which is up to 15 minutes ago. Prices change, and Bob would love to
  choose the best one of the last year. So a quote can't be older than ten minutes.
- **Line 6: a price from the future.** It is from 950,000, and it may be only 900,000 now. This one is easy to
  forget. A quote from the future is certainly not older than ten minutes, so it needs a check of its own.
- **Line 7: a price of zero.** Then 30 dollars are 0 ada, and Bob would get the painting for almost nothing.
- **Line 8: a good one.** The price is 2,000,000, so Bob pays 60,000,000.

But 60,000,000 of what? A flow in `ada` counts lovelace, so this oracle has to publish how many *lovelace* a dollar
is worth. That is 60 ada. If it publishes ada instead, Alice gets 60 lovelace. Nothing in the contract would tell
you, because a `Ratio` is just a number. So before you trust an oracle, read what its numbers mean.

## Whom do you believe?

A fact tells you *who* said something. It doesn't tell you that it is true. If the oracle publishes a wrong price,
or somebody steals its token, the contract believes them. No proof can change that. What the compiler can do is to
list what you rely on, so that nobody can say they didn't know:

```console
$ vow build dollars.vow dollars.journey | grep believes
    "`buy` believes what the holder of `oracle` publishes as `quote`"
```

An oracle can also just stop. What happens to the painting then? Let's promise that anyone can buy it:

```diff
# wrong.vow, from dollars.vow
+promise sold: anyone can buy
```

```console
$ vow check wrong.vow | grep sold
sold: NOT PROVED for buy also needs a statement from outside.
```

If the oracle disappears, nobody can buy. That is a pity, but Alice doesn't lose anything, because `recovered` is
proved: she can take her painting back without any price. That is the question to ask about each contract with an
oracle: **what can people still do without it?** In [lending.vow](../../protocols/lending.vow), for example, a
borrower can always repay, and get their pledge back.

> **Decision: facts are the only door.** A Vow contract sees its own states, its own flows, who approves, and what
> is `given`. It sees nothing else of the transaction. So you know at once what a contract believes, and nothing
> that another contract does in the same transaction can break a promise. The price is that you can't write "only if
> that other script does this". The other side has to publish a fact, or approve as an `Owner`, as in chapter 10.

## Dividing by a price

Other oracles publish the price the other way around, as dollars for one lovelace. Then we have to divide by it.
Let's also remove the check for zero, and see what happens:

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

We didn't ask for it, but `-1 + quote.price.num >= 0` is there: the price has to be above zero. The compiler added
this because we divide by the price.

It is more than a formality. Remember from chapter 3 that a script never divides. To check that someone gets at most
`n / price`, it multiplies instead, and checks `got * price <= n`. Now let the price be zero. Then the left side is
zero, whatever they get. The check always passes, and anyone could take everything.

> **Inside the compiler.** Two thefts in earlier versions came from this, one with a supply of zero, and one with a
> published price of zero. Now a quotient remembers everything that it was divided by, also when it is used in a
> larger formula. Each of these divisors has to be above zero, and is either proved or checked.

## A token that brings its rules along

A company issues a token, and wants to be able to freeze it, for example after a theft. For normal tokens on
Cardano, this isn't possible. Once a token is in a wallet, no script is asked when it moves.

So these tokens never go to a wallet. They always stay in a contract, in a UTxO that says who owns them. We call it
a `Holding`. To send tokens, you move them from your holding to a holding of someone else, and then a script does
run. It can look at the rules first. Where does it find them?

```vow
# coin.vow
protocol Coin

state Rules(issuer: Owner, frozen: Int) holds ada, where rules.ada >= 1
claim unit of Rules

state Holding(owner: Owner, token: Asset) holds token, staked by owner

launch(issuer: Owner) by anyone
  anywhere -> new rules(issuer, 0) : 2_000_000 ada

issue(n, to: Owner) by issuer
  rules -> new holding(to, unit) : n unit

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

The answer is in `transfer`: `given law: Rules from token`. This is the same `given` as above, but now it reads a
*state*. It finds the `Rules` through the token itself.

How does this work? The tokens are a claim, `unit`, of the state that has the rules. In chapter 5, we saw that a
state always keeps more than half of its claims, and that nobody can fake this. So whoever has a token can recognize
the state that it comes from: it is the one UTxO that holds most of them. Bob can't show the script some other
`Rules`, in which nothing is frozen, because that state wouldn't hold the right tokens.

`freeze` changes one field in one UTxO, and from then on every transfer in the world reads it and fails.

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
line 4: fee 211_445, 954 bytes, cpu 26_588_864, mem 60_932
line 5: fee 202_755, 695 bytes, cpu 14_438_137, mem 34_365
line 6: fee 208_387, 952 bytes, cpu 9_233_209, mem 31_148  rejected by Holding script
line 7: fee 202_755, 695 bytes, cpu 14_440_094, mem 34_365
line 8: fee 191_005, 575 bytes, cpu 6_238_825, mem 21_118  rejected by Holding script
line 9: fee 208_457, 888 bytes, cpu 25_475_498, mem 60_866
line 10: fee 188_439, 509 bytes, cpu 7_863_771, mem 24_947
total fee 1_430_483
```

Bob gets 1,000 units and sends 300 to Carol. While the token is frozen, he can't send any. After that, he tries to
close his holding with 700 units inside. If this worked, the tokens would leave the contract, and no rule could
reach them any more. So he first has to send them to Dan. Then his holding is empty, and closing it gives him his
ada back.

The two promises say this in general. In chapter 12, we'll look at what they mean, and what happens when `close`
forgets its check.

One warning. A `Holding` can hold any token. Mallory can create a token of her own, with rules that she likes, and
put it in a `Holding`. That doesn't harm anyone who has a `unit`. But if someone shows you a holding, check which
token is in it.

> **Decision: no registry.** Cardano has a standard for such tokens, CIP-113. It keeps a sorted list on the chain,
> which says for each token where its rules are. Vow doesn't need such a list, so nobody has to maintain it. But the
> names of our tokens are hashes, and all of them come from one policy. A wallet that looks for them in the list of
> CIP-113 won't find them. Nowhere else does Vow choose so clearly to be simple rather than compatible.

## Try it

`given law: Rules from token` reads a state that has a claim. What does the compiler say if you try to read a
`Holding` instead? What could go wrong if it allowed that?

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

A `Holding` has no claim. No script runs when someone creates one, so anyone can make one that says whatever they
like. Reading it would be like asking the buyer for the price of a dollar.

</details>

Next: [Lists and totals](12-everyone.md)
