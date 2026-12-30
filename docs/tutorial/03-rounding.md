# 3. Amounts that don't divide

Alice has 1,000 Gold to sell, at 1.50 Usd each. People can take as much or as little as they want. Bob would like to
try it with a single Gold. What does he pay?

1.50 Usd, of course. But our tokens have no decimals, and nobody can pay half a Usd. So it has to be 1 or 2. That
looks like a detail, until you think about what happens next. If the contract says 1, Bob can come back a thousand
times. He then takes all the Gold for 1,000 Usd, although it was worth 1,500.

In most languages, a division rounds down without telling you, so this mistake is easy to make and hard to see. In
this chapter, we'll see how Vow makes you decide, and how a promise catches you if you decide wrong.

## Who gains the difference?

Here is the obvious way to write Alice's order:

```vow
# naive.vow
protocol Market

state Order(maker: Party, give: Asset, price: Price) holds give, staked by maker

take(n) by anyone
  anywhere -> maker : n * price
  order -> anywhere : n give

cancel by maker
  order -> maker : rest
```

The *maker* is who made the order, so that is Alice. A few things are new:

- `n` is a parameter without a type. That makes it an **amount**, which is a whole number above zero. Bob chooses
  it.
- `Price` says how much of an asset you pay for one unit. As the chain only has whole numbers, it is stored as a
  fraction. 1.50 Usd is `3/2 Usd`, or 3 Usd for every 2 Gold. When you multiply an amount by a price, you get a
  `Money`.
- `holds give` says that this contract counts the asset called `give`, which is Gold here. The box and the sale
  didn't need this, because everything left them at once, as `rest`. But Bob takes only a part of the order, so the
  contract has to say of which asset. With `holds give`, `order.give` is the amount of Gold in the order.

```console
$ vow check naive.vow
naive.vow:7:3: This amount may not be a whole number. Say who gains the remainder, as in `rounding for pool`.
```

The compiler has noticed that `n * price` may end in a half. It doesn't pick a side for you. It asks who should gain
the difference, and the answer here is Alice:

```diff
# market.vow, from naive.vow
-  anywhere -> maker : n * price
+  anywhere -> maker : n * price, rounding for maker
```

So now Bob pays 2 Usd for one Gold. If he takes 5, the exact price is 7.50, and he pays 8.

> **Decision: rounding names a person.** Most languages offer "up" and "down". But which one do you need? If the
> money goes to Alice, up is good for her. If it comes from her, down is. You would have to work it out again for
> each flow, and one day you would get it wrong. So in Vow you say who gains, and the compiler finds the direction.
> When there is nothing to round, as in `n * 2 / 2`, you don't have to say anything.

## How the script checks it

Now look at what the script demands. The first two facts of `take` are what matters here:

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

`net:` means "how much this changes", so `net:order.give` is the change of the Gold in the order. When Bob takes 5,
it is -5. `paid:0:…` is how much the output for Alice holds. `num` and `den` are the two parts of the price, 3 and
2.

Put in these numbers. The first fact says `-1 + 5 >= 0`: at least one Gold has to leave. The second one says

    2 * paid  -  5 * 3  >=  0

With 8 Usd, that is 16 - 15 = 1, so the script accepts. With 7 Usd, it is 14 - 15 = -1, and the script refuses. It
has made Bob pay the rounded price, and yet there is no division anywhere, and no rounding. Instead of
`paid >= 5 * 3 / 2`, it checks `paid * 2 >= 5 * 3`, which says the same.

Something else is missing from these facts: `n`. Bob never tells the script how much he takes. Why would he? It can
see how much Gold was in the order before, and how much is there afterwards. The difference *is* `n`.

This matters more than it seems. What someone tells a script can be a lie. What the script sees in the transaction
can't be. That is what `no hints` means: the transaction doesn't have to state any number that the script can't see
by itself.

> **Inside the compiler.** Each action becomes a few inequalities. Some of them are about amounts like `n`, which
> only the people who act know. The compiler removes these, as you would when you solve a system of equations by
> hand, and keeps what the transaction shows. If it can't remove one, the amount goes in the redeemer, and the
> script treats it as if a thief had chosen it. Here, this only saves some bytes. In chapter 6, it is what lets a
> hundred people act at once.

## A promise that catches the mistake

Alice doesn't read rules. She wants a promise that she gets paid for all the Gold that leaves. In chapter 2, we
wrote `buy -> seller : price`. Here the price depends on how much Bob takes, so we need a way to say "the Gold that
has left". It is what was there before the transaction, minus what is there after it:

```vow
# market.vow, continued
promise paid: take -> maker : (order.give - final order.give) * price
promise sole: only take, cancel lower order.give
```

`order.give` is always the amount before the transaction, and `final order.give` is the amount after it. The second
promise is the companion that we met in chapter 2: no other action lets Gold out.

```console
$ vow check market.vow
paid: proved for every well-formed `Order`
sole: proved
```

Now let's make the mistake from the beginning, and round in favor of the buyer:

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

It isn't proved, and the compiler shows you a case. Such an example is easier to read as a story. The price is 1/2,
so one Gold costs half a Usd. One Gold is left in the order, and someone takes it. Half a Usd rounds down to
nothing, so they pay nothing. And they could do the same with an order of a thousand Gold, one at a time.

This isn't only a calculation. The compiler has built this transaction, given it to the compiled script, and seen
that the script accepts it. You can see it with `vow counterexample wrong.vow paid`, which prints the script and
what it was given, so that you can try it with another tool.

> **Inside the compiler.** How does it find such small examples? It chooses one number after the other, and tries
> the smallest and the largest possible values first, because that is where contracts break. Once it has a case, it
> makes each number smaller for as long as the promise still fails. So if you see a large number in an example, it
> usually has to be large.

## Paid now, or later?

The order works, but it has a limit. Alice is paid in an output of her own, which is marked for this order, as in
chapter 2. So only one person can take Gold in each transaction. If Alice has many customers, they have to wait for
each other.

What if people left their Usd in the order, and Alice collected everything at the end?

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

The money goes to the `order` now, and not to the maker. So the order has to hold two assets, `give` and
`price.asset`, which are Gold and Usd in our example. As before, `order.give` is the amount of Gold in it, and
`order.price.asset` is the amount of Usd.

```
# pile.journey
alice creates order(alice, Gold, 3/2 Usd) holding 1_000 Gold as order
bob take(201) on order, carol take(150) on order
bob take(100) on order
alice cancel() on order
```

```console
$ vow check pile.vow
fair: proved for every well-formed `Order`
recovered: proved for every well-formed `Order`

$ vow play pile.vow pile.journey
Order 394 bytes
line 2: fee 177_205, 496 bytes, cpu 0, mem 0
line 3: fee 211_646, 1_065 bytes, cpu 19_004_084, mem 36_820
line 4: fee 200_940, 821 bytes, cpu 19_387_904, mem 36_864
line 5: fee 188_160, 587 bytes, cpu 3_690_284, mem 13_429
total fee 777_951
```

In line 3, Bob and Carol both take Gold in one transaction, and the script runs once. It doesn't look at each of
them. It sees that 351 Gold left in total, and asks for 351 × 3/2 = 526.5 Usd, which it rounds up to 527. If they
had come one after the other, Bob would have paid 302 and Carol 225. The total is the same here, but in general they
round only once instead of twice.

Who pays the half Usd too much? The script doesn't care. Whoever builds the transaction proposes how to share the
cost, and both of them look at it before they sign.

The promise had to change as well, because no single payment goes to Alice any more. What does she want now? That
the order as a whole never loses value. So `fair` adds up what the order is worth to her: the Gold that is left, at
her own price, plus the Usd that people have paid. Only `cancel` can lower this. Unlike `paid`, it doesn't name
`take`, so it also covers every action that someone may add later. We'll prove it by hand in chapter 7.

Which of the two contracts should you use? If a state is used only once, like the sale of a painting, pay directly.
If many people use the same one, let the money pile up. Vow doesn't choose for you.

## Try it

1. Alice wants her order to expire. In `market.vow`, add a field `until: Time`, and let people take Gold only
   `before until`. What does the script check in addition?
2. In `pile.vow`, remove `price.asset` from `holds`. What does the compiler say?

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

In chapter 1, `after day` was a check of `now.from`, the *start* of the validity interval. `before until` is a check
of `now.until`, which is its *end*. The next chapter is about this difference.

```diff
# wrong.vow, from pile.vow
-state Order(maker: Party, give: Asset, price: Price) holds give, price.asset, staked by maker
+state Order(maker: Party, give: Asset, price: Price) holds give, staked by maker
```

```console
$ vow check wrong.vow
wrong.vow:7:3: `order` doesn't say that it can hold this asset. Add it to the `holds` of `Order`.
```

People would pay Usd into an order that doesn't count its Usd. The compiler refuses it, and tells you what to add.

</details>

Next: [Time is an interval](04-time.md)
