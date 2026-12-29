# 3. Amounts that don't divide

Alice sells 1,000 Gold at 1.50 Usd each, and lets people take as much as they want. The obvious way to write
it:

```vow
# market.vow
protocol Market

state Order(maker: Party, give: Asset, price: Price) holds give, staked by maker

take(n) by anyone
  anywhere -> maker : n * price
  order -> anywhere : n give

cancel by maker
  order -> maker : rest
```

- `n` is a parameter without a type, which makes it an **amount**: a whole number above zero.
- A `Price` is how much of an asset one unit costs. The chain only has whole numbers, so a price is stored
  as a fraction: 1.50 Usd is written `3/2 Usd`, which is 3 Usd for every 2 Gold. A number times a price is a
  `Money`.
- `holds give` says that the amount of this asset matters. From now on, `order.give` is how much there is.

```console
$ vow check market.vow
market.vow:7:3: This amount may not be a whole number. Say who gains the remainder, as in `rounding for pool`.
```

Our tokens have no decimals, so 1 Usd is the smallest amount there is. Five Gold cost 7.50 Usd, and nobody
can pay half a unit. Someone gains the rest, and the compiler refuses to choose for you. In most languages,
division silently rounds down, and here that would favor the buyer: they could take 1 Gold at a time and pay
1 Usd for each.

```vow
# market.vow
protocol Market

state Order(maker: Party, give: Asset, price: Price) holds give, staked by maker

take(n) by anyone
  anywhere -> maker : n * price, rounding for maker
  order -> anywhere : n give

cancel by maker
  order -> maker : rest
```

> **Decision: rounding names a person.** Not "up" or "down", which you have to translate for each flow, but
> who gains. Exact formulas such as `n * 2 / 2` need nothing. The script never divides at all: "Alice gets
> at least `n * 3 / 2`" is checked as `paid * 2 >= n * 3`.

## Which amounts reach the chain

```console
$ vow rules market.vow
Order: take
  no hints
  fact -1 - net:order.give >= 0
  fact order.price.den * paid:0:order.price.asset + net:order.give * order.price.num >= 0
  change order.give: net:order.give
  pays order.price.asset: paid:0:order.price.asset to order.maker

Order: cancel
  no hints
  fact approved by order.maker
```

`net:order.give` is the net change of the Gold in the state. It is negative, because Gold leaves. `paid:0:…`
is what the output for Alice holds. So the main fact reads: *what Alice got, times the denominator, is at
least what left the order, times the numerator*.

Where is `n`? The script sees how much Gold left by comparing the state before and after, and that *is*
`n`. The first inequality says at least one unit left. `no hints` means no extra amounts or choices
are needed. The redeemer still tells the script where to look for the order and the payment.
This protocol has no parameters, so we can use an empty journey (`/dev/null`) to build it.

```console
$ vow build market.vow /dev/null | grep '"action": "take"'
        { "action": "take", "tag": 0, "redeemer": ["input of the state", "output that continues the state", "output of payment 0"] },
```

> **Inside the compiler.** Each action becomes a set of inequalities between polynomials, some of them about
> amounts that only the people acting know. The compiler eliminates these, as you would solve a system by
> hand, and keeps only what the transaction shows. An amount that can't be eliminated goes in the redeemer,
> where the script treats it as chosen by an attacker. Here this saves bytes. In chapter 6, it is what lets
> a hundred people act at once.

## A promise that catches a rounding mistake

Alice wants to be paid for every unit that leaves. A promise can't mention `n`, since that is the buyer's
choice. It can say how much left, with `final`:

```vow
# market.vow, continued
promise paid: take -> maker : (order.give - final order.give) * price
promise sole: only take, cancel lower order.give
```

```console
$ vow check market.vow
paid: proved for every `Order` that passes its test
sole: proved
```

Now let the rounding favor the buyer:

```diff
# wrong.vow, from market.vow
 take(n) by anyone
-  anywhere -> maker : n * price, rounding for maker
+  anywhere -> maker : n * price, rounding for anywhere
```

```console
$ vow check wrong.vow
paid: NOT PROVED for take, for example with order.give going from 1 to 0, order.price.den = 2, a payment of 0 order.price.asset, order.price.num = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
sole: proved
```

Read the example as a story. The price is 1/2, so 1 Gold costs half a Usd. Someone took the last Gold and
paid nothing. This is not only an argument on paper: the compiler built this transaction, and the compiled
script accepted it. `vow counterexample wrong.vow paid` prints the script and its argument, so that any other
evaluator can check. When the compiler finds no example, it says that the promise may still be true.

> **Inside the compiler.** To look for an example, it picks one quantity at a time. What is already picked
> bounds the next one, and it tries the ends of that range first, because contracts break at the edges.
> Then it lowers one number at a time, for as long as the promise still breaks. A number that stays large has
> to be, or could only shrink together with another.

## Paid now, or later?

In this version every buyer needs an output for Alice, and an action that pays someone can only be used once
per order in a transaction. What if the money stays in the order until Alice collects it?

```vow
# pile.vow
protocol Market

state Order(maker: Party, give: Asset, price: Price) holds give, price.asset, staked by maker

take(n) by anyone
  anywhere -> order : n * price, rounding for order
  order -> anywhere : n give

cancel by maker
  order -> maker : rest

promise fair: only cancel lowers (order.give * price).amount + order.price.asset
promise recovered: maker can cancel
```

The state holds two assets now. `give` and `price.asset` say which ones. With the state in front, they say how
much of each it holds: `order.give` is an amount of Gold, and `order.price.asset` an amount of Usd.

```
# pile.journey
alice creates order(alice, Gold, 3/2 Usd) holding 1_000 Gold as order
bob take(201) on order, carol take(150) on order
bob take(100) on order
alice cancel() on order
```

```console
$ vow check pile.vow
fair: proved for every `Order` that passes its test
recovered: proved for every `Order` that passes its test

$ vow play pile.vow pile.journey
Order 394 bytes
line 2: fee 177_205, 496 bytes, cpu 0, mem 0
line 3: fee 211_646, 1_065 bytes, cpu 19_004_084, mem 36_820
line 4: fee 200_940, 821 bytes, cpu 19_387_904, mem 36_864
line 5: fee 188_160, 587 bytes, cpu 3_690_284, mem 13_429
total fee 777_951
```

Bob and Carol trade in the same transaction, with one run of the script. Their effects add up, and only the
sum is checked. They take 351 Gold together. The minimum increase in the Usd balance is
`ceil(351 × 3/2) = 527`. Who pays the odd unit? The transaction builder proposes a split and the
traders check it before signing. Alice waits for her money, but one `cancel` gives her all of it.

This is a choice for each protocol, and not one that the language makes for you. Pay directly when a state
is used once, like a sale. Let the money pile up when many people use the same state.

The promise changed as well. `(order.give * price).amount + order.price.asset` is what the order is
worth at Alice's own price, in Usd. No action except `cancel` lowers it. It covers `take` without naming it, and also
any action that you add later.

## Try it

1. Add an expiry to `market.vow`: a field `until: Time`, and `take(n) by anyone, before until`. Which fact
   does the script gain?
2. In `pile.vow`, what does the compiler say if `price.asset` is missing from `holds`?

<details>
<summary>Answers</summary>

```diff
# expiring.vow, from market.vow
-state Order(maker: Party, give: Asset, price: Price) holds give, staked by maker
+state Order(maker: Party, give: Asset, price: Price, until: Time) holds give, staked by maker

-take(n) by anyone
+take(n) by anyone, before until
```

```console
$ vow rules expiring.vow | grep until
  fact order.until - now.until >= 0
```

```diff
# wrong.vow, from pile.vow
-state Order(maker: Party, give: Asset, price: Price) holds give, price.asset, staked by maker
+state Order(maker: Party, give: Asset, price: Price) holds give, staked by maker
```

```console
$ vow check wrong.vow
wrong.vow:7:3: `order` doesn't say that it can hold this asset. Add it to the `holds` of `Order`.
```

The first one compares the *end* of the validity interval. The next chapter is about this.

</details>

Next: [Time is an interval](04-time.md)
