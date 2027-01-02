# 6. Everyone at once

A pool holds 100 Gold and 400 Usd, so one Gold is worth 4 Usd. Bob arrives with 100 Gold and wants to sell them. At
this price he would get 400 Usd, which is everything. The pool would be left with 200 Gold and no Usd at all, and
Alice, who put in half of it, would be furious.

So the price has to depend on how much Bob sells. That is how an exchange protects its pool. But what if Bob, Carol
and Dan all trade in the same transaction? Whose trade comes first? In Vow, no one's does. This chapter shows what
to do instead, and why everybody gets a better price that way. Then we'll break the exchange, with two actions that
are safe by themselves and a theft when someone uses them together.

## The price at the beginning is wrong

Let's start with the mistake. People can sell one asset for the other, at the price that the pool has now:

```vow
# swap.vow
protocol Exchange(a: Asset, b: Asset)

state Pool holds a, b
claim lp of Pool as "LP"

let price = pool.b / pool.a

open(x, y, n) by anyone
  anywhere -> new pool : x a
  anywhere -> pool : y b
  pool -> anywhere : n lp

sell_a(n) by anyone
  anywhere -> pool : n a
  pool -> anywhere : n * price b, rounding for pool

sell_b(n) by anyone
  anywhere -> pool : n b
  pool -> anywhere : n / price a, rounding for pool

promise solvent: never lowers pool.a * pool.b
```

`a` is Gold here and `b` is Usd, and `lp` is the share of those who provide them. (LP stands for *liquidity
provider*, which is what people call them.)

How can a promise say that a trade is fair to the pool? One number isn't enough, because each trade makes one asset
grow and the other shrink. Exchanges usually look at the product of the two. Our pool has 100 × 400 = 40,000. After
Bob's trade, it would be 200 × 0 = 0. If the product never falls, nobody can empty the pool, whatever they trade.

```console
$ vow check swap.vow
solvent: NOT PROVED for sell_a + sell_b, for example with lp.supply = 0, pool.a going from 3 to 1, pool.b going from 1 to 2, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
The scripts of `Exchange` only work if `a` is not `b`.
```

As expected, it isn't proved. The usual repair is a formula, `x * y = k`. It gives Bob just enough Usd to keep the
product at 40,000. The pool will have 200 Gold, so it has to keep 200 Usd, and Bob gets the other 200. His price is
2, and not 4. The more he sells, the less he gets for each.

This works for one trade. With ten people, the first one changes the pool, the second one gets a price from what is
left, and so on. It needs an order. But in a transaction there is none, as we saw in chapter 1. So who should be
first?

## One price for everyone

Nobody. All of them get the same price. We only have to choose it so that the pool is right at the end. Put
everything on the table: what the pool holds, and what people bring. Then divide all the Usd by all the Gold:

```diff
# fair.vow, from swap.vow
-let price = pool.b / pool.a
+let price = (pool.b + total sell_b.n) / (pool.a + total sell_a.n)
```

`total sell_a.n` is the sum of what everybody sells with `sell_a` in this transaction.

```console
$ vow check fair.vow
solvent: proved
The scripts of `Exchange` only work if `a` is not `b`.
```

It is proved, for any number of traders. Let's see what they get:

- **Bob is alone.** There are 400 Usd and 200 Gold on the table, so the price is 2, and he gets 200 Usd. This is
  exactly what he would get with `x * y = k`.
- **Carol sells 100 Usd in the same transaction.** Now there are 500 Usd and 200 Gold, so the price is 2.5. Bob gets
  250 Usd, and Carol gets 40 Gold.

Bob gets more than before. And so does Carol, who would have got only 20 Gold if she had traded alone. How can both
do better? They trade with each other first, since one wants what the other has. The pool only has to provide the
difference: it receives 60 Gold and pays 150 Usd.

```
# fair.journey
given a = Gold
given b = Usd

alice open(1_000_000, 4_000_000, 2_000_000) as pool
bob sell_a(1_000) on pool, carol sell_b(3_000) on pool, dan sell_a(200) on pool
bob sell_a(1_000) on pool
```

```console
$ vow play fair.vow fair.journey
Pool 742 bytes
line 5: fee 200_817, 697 bytes, cpu 18_018_083, mem 40_524
line 6: fee 222_178, 1_179 bytes, cpu 19_398_203, mem 41_458
line 7: fee 200_574, 688 bytes, cpu 19_392_332, mem 41_458
total fee 623_569
```

Compare the CPU in lines 6 and 7. Three trades cost the same as one, because the script only looks at the totals.
The transaction is larger, so the fee is about 20,000 higher. But Carol and Dan would have paid around 200,000 each
for transactions of their own.

But there is something that the script doesn't look at. It checks what leaves the pool in total, and not who gets
it. If Carol builds the transaction, she could give herself a part of Bob's Usd, and the script wouldn't notice. Bob
has to notice. His wallet must check how much he gets before he signs. The proof of `solvent` protects the pool, and
only the pool.

And the pool is only safe if `a` is not `b`, says the compiler. Why would anyone make an exchange of Gold for Gold? By
mistake, for example when they copy a line and forget to change it:

```diff
# same.journey, from fair.journey
-given b = Usd
+given b = Gold
```

```console
$ vow play fair.vow same.journey
same.journey:3:1: The scripts of `Exchange` only work if `a` is not `b`.
```

The script would then count the same Gold twice, once as `a` and once as `b`, and nothing in this chapter would be true.
It can't notice this by itself without a cost in each trade. But the two assets never change, so it is enough to check them once, before
the first pool exists.

> **Decision: this is where "one moment" pays off.** When trades run one after the other, whoever puts them in order
> can place their own just before yours and just after it, and take the difference. In our
> [model](../../vow-a-language-for-cardano-protocols.md#third-example-an-exchange-with-one-price), a thief made
> 4,751 like this, and nothing when all trades share one price. That doesn't solve everything. They can still trade
> in the transaction before yours, or refuse to include you in theirs.

> **Inside the compiler.** In chapter 5, the script didn't need to know the amounts `n`, `q`, `r` and `s`. Here,
> `vow rules fair.vow` shows `sell_a.n` and `sell_b.n` as `hints`. That means that the transaction has to state
> these totals. The price depends on them, and the compiler can't remove them by adding inequalities up. The script
> doesn't trust what it is told. It checks that they aren't negative, and that they agree with what moved.

## When a mix is a theft

So far, only Alice can put something in the pool, when she opens it. Let's allow everybody to provide Gold and Usd,
and to take them out again. Someone who owns a hundredth of the claims should get a hundredth of both assets:

```diff
# liquid.vow, from fair.vow
-promise solvent: never lowers pool.a * pool.b
+add(n) by anyone
+  anywhere -> pool : n * pool.a / lp.supply a, rounding for pool
+  anywhere -> pool : n * pool.b / lp.supply b, rounding for pool
+  pool -> anywhere : n lp
+
+remove(n) by anyone
+  anywhere -> pool : n lp
+  pool -> anywhere : n * pool.a / lp.supply a, rounding for pool
+  pool -> anywhere : n * pool.b / lp.supply b, rounding for pool
+
+promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
+promise exit: anyone can remove(n)
```

The promise has to change too. When somebody takes out their part, the product gets smaller, and that is fine. What
must not fall is the product *for each claim*. (Why divide by the supply twice? Half of the pool has half of the
Gold and half of the Usd, so its product is a quarter. We'll come back to this.)

Is it safe? We have just proved the trades, and `add` and `remove` are fair as well: everyone brings or takes their
exact part. So let's check:

```console
$ vow check liquid.vow | grep solvent
solvent: NOT PROVED for sell_a + sell_b + add + remove, for example with lp.supply going from 96220990261985441 to 48110437997608737, pool.b going from 5 to 1, pool.a going from 1 to 1, sell_a.n = 1, sell_b.n = 2, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
```

It isn't. The numbers in this example don't tell much, so let's look at how a thief would do it. Alice and Mallory
each own half of our pool with 100 Gold and 400 Usd. So Mallory's half is worth 50 Gold and 200 Usd. She wants more.

1. In one transaction, she sells 99 Gold *and* removes her half. The price is 400 / 199, so she gets 198 Usd for her
   Gold. For her half, she gets 50 Gold and 200 Usd. But those are half of what the pool held *before* the
   transaction, as if she hadn't just taken 198 Usd out of it. The pool is left with 149 Gold and 2 Usd.
2. Gold is now almost free. So she sells 100 Usd to the pool, and gets 146 Gold.

```
# thief.journey
given a = Gold
given b = Usd

alice open(100, 400, 200) as pool
mallory sell_a(99) on pool, mallory remove(100) on pool
mallory sell_b(100) on pool
```

```console
$ vow play liquid.vow thief.journey
Pool 931 bytes
line 5: fee 203_371, 689 bytes, cpu 18_286_622, mem 41_428
line 6: fee 203_965, 682 bytes, cpu 23_009_640, mem 51_154
line 7: fee 203_965, 682 bytes, cpu 23_009_640, mem 51_154
  NEVER USED: Pool last sell_a + sell_b + add + remove
total fee 611_301
```

(Alice gets all 200 claims when she opens the pool. In a journey, we don't have to show how half of them came to
Mallory.)

The script accepts both. Mallory now has 97 Gold and 298 Usd more than at the beginning. Alice's half was worth as
much as Mallory's. What is left for her is 3 Gold and 102 Usd.

Each of these actions is harmless by itself. Used together, they are a theft. This is what makes such contracts so
difficult. You can test every action for years, and it tells you nothing about pairs. That is why **a promise in Vow
is always proved for every mix of actions that the script accepts.**

Now, where is the mistake? Look at the price. It counts on a pool with 400 Usd, while 200 of them are leaving in the
same transaction. So we should first take away what leaves, or add what comes, and then divide what stays:

```diff
# exchange.vow, from liquid.vow
-let price = (pool.b + total sell_b.n) / (pool.a + total sell_a.n)
+let size = (lp.supply + total add.n - total remove.n) / lp.supply
+let price = (pool.b * size + total sell_b.n) / (pool.a * size + total sell_a.n)
```

```console
$ vow check exchange.vow
solvent: proved
exit: proved
The scripts of `Exchange` only work if `a` is not `b`.
```

When Mallory removes her half, `size` is 1/2. So the price is computed for 50 Gold and 200 Usd, and her 99 Gold only
get 132 Usd. The theft is gone. In a transaction in which nobody adds or removes anything, `size` is 1, and the
price is the same as before.

What if everybody leaves at once? Then `size` is zero, and if nobody sells either, the price would divide by zero.
So the transaction that ends the pool can't contain any trades. The compiler has worked this out, and lists it as a
case of its own:

```console
$ vow rules exchange.vow | grep Pool
Pool: sell_a + sell_b + add + remove
Pool: last add + remove
Pool: open
```

`last` is the compiler's word for a transaction in which all claims come back and the state ends. You never write it
yourself.

## Who can act together?

Names joined by `+`, as in `sell_a + sell_b + add + remove`, can all be in one transaction, any number of times.
Which actions can do this? Those that only move amounts, in proportion to a number that each person chooses. Then
the effects add up, and the script checks the sum. They also have to ask for the same approvals, times and
conditions.

Everything else is used once, and alone. If an action sets a field, pays a person, or creates or ends a state, there
is no way to add up two of them. That is why Bob and Carol couldn't share a transaction in `market.vow` from chapter
3.

You get into trouble if a price counts on actions that can't come along. Say that people can sell Usd only until
some deadline:

```diff
# wrong.vow, from fair.vow
-sell_b(n) by anyone
+sell_b(n) by anyone, before 1_000
```

```console
$ vow check wrong.vow
wrong.vow:14:1: `sell_a` uses `total sell_b.n`, which is always zero, because `sell_a` and `sell_b` can't share a transaction: only `sell_b` needs 1000 - now >= 0.
```

Now the two kinds of sales don't ask for the same time, so they never meet. For someone who uses `sell_a`, the
`total` of the other one is always zero. The compiler takes this for a mistake, because the price clearly expects
something else.

And what if you do want the usual formula, `x * y = k`? Bob gets a part of the Usd that depends on the size of his
own trade:

```diff
# wrong.vow, from swap.vow
 sell_a(n) by anyone
   anywhere -> pool : n a
-  pool -> anywhere : n * price b, rounding for pool
+  pool -> anywhere : n * pool.b / (pool.a + n) b, rounding for pool
```

```console
$ vow check wrong.vow
wrong.vow:14:1: The effect of `sell_a` is not proportional to its amounts, so several uses would not add up. Mark it `alone`.
```

If you sell twice as much, you don't get twice as much. So one trade of 200 Gold isn't the same as two trades of
100, and the script can't tell them apart by looking at the total. The error proposes `alone`, which means that
nobody else uses the pool in the same transaction:

```diff
# single.vow, from swap.vow
-sell_a(n) by anyone
+sell_a(n) by anyone, alone
   anywhere -> pool : n a
-  pool -> anywhere : n * price b, rounding for pool
+  pool -> anywhere : n * pool.b / (pool.a + n) b, rounding for pool

-sell_b(n) by anyone
+sell_b(n) by anyone, alone
   anywhere -> pool : n b
-  pool -> anywhere : n / price a, rounding for pool
+  pool -> anywhere : n * pool.a / (pool.b + n) a, rounding for pool
```

```console
$ vow check single.vow
solvent: proved
The scripts of `Exchange` only work if `a` is not `b`.
```

This exchange is as safe as the other one, but everybody has to wait for their turn. `alone` also helps when a mix
is a theft and you can't find a formula that makes it fair.

## When the promise is wrong

We divided the product by the supply *twice*. The first design of Vow did it only once, and it seemed reasonable:
"the product for each claim must not fall". Try it with our exchange, which is correct:

```diff
# wrong.vow, from exchange.vow
-promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
+promise solvent: never lowers pool.a * pool.b / lp.supply
```

```console
$ vow check wrong.vow
solvent: NOT PROVED for sell_a + sell_b + add + remove, for example with sell_a.n = 0, sell_b.n = 1, lp.supply going from 2 to 1, pool.b going from 1 to 2, pool.a going from 5 to 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
exit: proved
The scripts of `Exchange` only work if `a` is not `b`.
```

Suppose that our pool has 2 claims, and one of them leaves honestly, with half of everything. The pool goes from 100
Gold and 400 Usd to 50 and 200, so the product goes from 40,000 to 10,000. For each claim, that is 20,000 before and
10,000 after. The promise says that somebody was robbed, although everyone got their part. If you divide twice, it
is 10,000 both times.

So the contract is right here, and the *promise* is wrong. It expresses what you believe about your contract, and
you can be mistaken. When a promise fails, don't change the contract right away. First ask which of the two is
wrong.

> **Decision: no built-in idea of value.** Vow could have come with a ready-made promise such as "the pool stays
> solvent". But as you have just seen, the right measure was the product as long as people only traded, and another
> one when they could also leave. For a pool with a single asset it is something else again. So you choose the
> measure, and the compiler tells you when it doesn't fit.

## Try it

Those who provide the Gold and the Usd want to earn something. Add a fee of 0.3% to `exchange.vow`. Use a parameter
`fee: Fraction`, which is a number between 0 and 1, and multiply what traders get by `(1 - fee)`. What happens if
you write `(1 + fee)` by mistake?

<details>
<summary>Answer</summary>

```diff
# fee.vow, from exchange.vow
-protocol Exchange(a: Asset, b: Asset)
+protocol Exchange(a: Asset, b: Asset, fee: Fraction)

 sell_a(n) by anyone
   anywhere -> pool : n a
-  pool -> anywhere : n * price b, rounding for pool
+  pool -> anywhere : n * price * (1 - fee) b, rounding for pool

 sell_b(n) by anyone
   anywhere -> pool : n b
-  pool -> anywhere : n / price a, rounding for pool
+  pool -> anywhere : n / price * (1 - fee) a, rounding for pool
```

```console
$ vow check fee.vow
solvent: proved
exit: proved
The scripts of `Exchange` only work if `a` is not `b`.
```

This is proved for every fee between 0 and 1, so you don't have to run it again when you change the fee. `vow play` refuses
any other. The journey sets the real one:

```diff
# fee.journey, from fair.journey
 given b = Usd
+given fee = 3/1000
```

```console
$ vow play fee.vow fee.journey
Pool 942 bytes
line 6: fee 203_930, 697 bytes, cpu 18_382_622, mem 42_028
line 7: fee 226_529, 1_181 bytes, cpu 24_820_644, mem 56_574
line 8: fee 204_925, 690 bytes, cpu 24_821_530, mem 56_573
  NEVER USED: Pool last add + remove
total fee 635_384
```

With `(1 + fee)`, the traders would get the fee instead of paying it:

```diff
# wrong.vow, from fee.vow
 sell_a(n) by anyone
   anywhere -> pool : n a
-  pool -> anywhere : n * price * (1 - fee) b, rounding for pool
+  pool -> anywhere : n * price * (1 + fee) b, rounding for pool

 sell_b(n) by anyone
   anywhere -> pool : n b
-  pool -> anywhere : n / price * (1 - fee) a, rounding for pool
+  pool -> anywhere : n / price * (1 + fee) a, rounding for pool
```

```console
$ vow check wrong.vow
solvent: NOT PROVED for sell_a + sell_b + add + remove, for example with fee.den = 1, lp.supply going from 288376917820082 to 60004305420001, pool.a going from 51 to 1, pool.b going from 1 to 1, sell_a.n = 1, sell_b.n = 1, fee.num = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
exit: proved
The scripts of `Exchange` only work if `a` is not `b`.
```

`exit` is still proved, because everyone can leave. There would just be less and less to take with them.

Our journey never adds or removes anything. The [one in the repository](../../protocols/exchange.journey) does.

</details>

Next: [What "proved" means](07-proved.md)
