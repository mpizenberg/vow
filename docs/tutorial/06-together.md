# 6. Everyone at once

An exchange lets people trade one asset for another against a pool. This is the simplest one, without fees:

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

`let` gives a name to an expression. `open` has two flows into the new pool: `new pool` creates it, and
`pool` adds to it.

```console
$ vow check swap.vow
solvent: NOT PROVED for sell_a + sell_b, for example with lp.supply = 0, pool.a going from 3 to 1, pool.b going from 1 to 2, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
```

The price before the transaction is a price for a trade of size zero. Someone who sells a lot at that price
takes too much out. The usual formula, `x * y = k`, gives each trade a price that depends on its size. If
ten people trade, each needs the result of the trade before. That is a "then", and Vow has none.

Instead, ask for *one price for the whole transaction*, such that the pool is right at the end:

```diff
# fair.vow, from swap.vow
-let price = pool.b / pool.a
+let price = (pool.b + total sell_b.n) / (pool.a + total sell_a.n)
```

```console
$ vow check fair.vow
solvent: proved
```

## One price for everyone

The price is all the B on the table divided by all the A: what the pool holds, plus what people bring. Say that
the pool holds 100 Gold and 400 Usd, and Bob sells 100 Gold.

- **Bob is alone.** The price is 400 / 200 = 2, and he gets 200 Usd. At the old price of 4 he would have taken all
  400. A large trade lowers its own price, and this is what protects the pool.
- **Carol sells 100 Usd in the same transaction.** The price is 500 / 200 = 2.5. Bob gets 250 Usd and Carol gets
  40 Gold. Alone, she would have got only 20.

Both do better together, because they trade with each other first. The pool only provides the difference: it gains
60 Gold and gives 150 Usd.

**Who checks each trader's cut?** The pool script checks totals. A builder could give Bob's share
of the proceeds to Carol without changing either reserve. Bob's wallet must check his inputs,
outputs and minimum acceptable return before he signs. The proof of `solvent` is for the pool.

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
Pool 712 bytes
line 5: fee 199_910, 697 bytes, cpu 14_241_215, mem 37_320
line 6: fee 221_556, 1_179 bytes, cpu 18_945_721, mem 39_030
line 7: fee 199_951, 688 bytes, cpu 18_943_764, mem 39_030
total fee 621_417
```

Compare lines 6 and 7. The CPU and memory are almost identical. The batch costs about 20,000 lovelace
more because its transaction is larger. It saves two separate transaction fees.

> **Decision: one moment pays off here.** If trades ran in order, whoever builds the transaction could put
> their own before and after yours. With one price there is no before and after. In a
> [model](../../vow-a-language-for-cardano-protocols.md#third-example-an-exchange-with-one-price), an
> attacker who traded just before a victim made 4,751 in sequence, and nothing in one batch. This doesn't
> make an exchange immune: someone can still trade in the transaction before yours, or leave your order out.

> **Inside the compiler.** `vow rules fair.vow` lists `sell_a.n` and `sell_b.n` as hints. The price contains
> both totals, so the inequalities contain products of unknowns and elimination doesn't apply. Then the
> redeemer states the totals. The script doesn't trust them: it checks that they are not negative, and that
> they agree with what moved.

## When a mix is a theft

People also want to add and remove liquidity. Someone who has a hundredth of the claims should get a
hundredth of both assets:

```vow
# liquid.vow
protocol Exchange(a: Asset, b: Asset)

state Pool holds a, b
claim lp of Pool as "LP"

let price = (pool.b + total sell_b.n) / (pool.a + total sell_a.n)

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

add(n) by anyone
  anywhere -> pool : n * pool.a / lp.supply a, rounding for pool
  anywhere -> pool : n * pool.b / lp.supply b, rounding for pool
  pool -> anywhere : n lp

remove(n) by anyone
  anywhere -> pool : n lp
  pool -> anywhere : n * pool.a / lp.supply a, rounding for pool
  pool -> anywhere : n * pool.b / lp.supply b, rounding for pool

promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
promise exit: anyone can remove(n)
```

The trades are those of `fair.vow`, which were proved. `add` and `remove` are fair too. But all four can meet in
one transaction:

```console
$ vow check liquid.vow | grep solvent
solvent: NOT PROVED for sell_a + sell_b + add + remove, for example with lp.supply going from 96220990261985441 to 48110437997608737, pool.b going from 5 to 1, pool.a going from 1 to 1, sell_a.n = 1, sell_b.n = 2, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
```

Here is how someone would use it. Alice and Mallory each own half of a pool with 100 Gold and 400 Usd. Mallory
wants more than her half.

1. In one transaction, she sells 99 Gold and removes her half. The trade gives her 198 Usd. `remove` still pays
   half of what the pool held *before* the transaction, 50 Gold and 200 Usd, as if the trade had not just taken
   198 Usd out. The pool is left with 149 Gold and 2 Usd.
2. Gold is now almost free. She sells 100 Usd to the pool and gets 146 Gold.

She ends with 97 Gold and 298 Usd more than when she started, for a half that was worth 50 Gold and 200 Usd. The
difference is Alice's, who is left with 3 Gold and 102 Usd.

Each action is harmless by itself, and the mix is a theft. This is what makes composition hard: testing every
action tells you nothing about pairs. So a promise in Vow is proved for every mix that the script accepts, never
for one action.

The mistake is in the price. It counts on a pool of 400 Usd, while half of them leave. So resize the pool first,
then price the trades on what stays:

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
```

When Mallory removes half, `size` is 1/2, and her 99 Gold only get 132 Usd. The theft is gone, and everyone can
act together: providers no longer wait for a transaction without trades. In a transaction where no liquidity moves,
`size` is 1 and the price is the one you know.

What if everyone leaves? Then `size` is zero, and so is the price's divisor unless someone sells. So nobody can trade
in the transaction that ends the pool, and `vow rules` lists it apart. You don't write `last`: the compiler puts it
before the actions that can return all the claims and end the state.

```console
$ vow rules exchange.vow | grep Pool
Pool: sell_a + sell_b + add + remove
Pool: last add + remove
Pool: open
```

> **"Proved" is about the mixes that exist.** If two actions can't share a transaction, a promise says nothing about
> doing both at once. `vow rules` joins with `+` the names of those that can.

## What adds up, and what doesn't

The compiler knows which actions add up:

- Actions that only move amounts, in proportion to what each chooses, can be used by any number of people,
  if they ask for the same approvals, times and conditions.
- An action that sets a field, pays someone, or creates or ends a state is used once, with no other.

Suppose that you close one kind of trade before the other. Then they never meet, and each would have a price that
counts on trades that can't come. The compiler refuses that:

```diff
# wrong.vow, from fair.vow
-sell_b(n) by anyone
+sell_b(n) by anyone, before 1_000
```

```console
$ vow check wrong.vow
wrong.vow:14:1: `sell_a` uses `total sell_b.n`, which is always zero, because `sell_a` and `sell_b` can't share a transaction: only `sell_b` needs 1000 - now >= 0.
```

If the effect of an action is not proportional to its amounts, there is no total to check. The usual price of
`x * y = k` is like this, because it depends on the size of the trade:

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

`alone` means that nobody else uses the state in the same transaction. With it, the usual formula is right, for one
trade at a time:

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
```

This exchange is as safe as the other one, but everyone waits for their turn. `alone` is also the simple way out
when a mix is a theft and you find no formula that makes it fair. On an action that is used once anyway, the
compiler refuses it, because it would change nothing.

## A promise that was wrong

The first design of Vow promised that no trade lowers `pool.a * pool.b` per claim. Try it:

```diff
# wrong.vow, from exchange.vow
-promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
+promise solvent: never lowers pool.a * pool.b / lp.supply
```

```console
$ vow check wrong.vow
solvent: NOT PROVED for sell_a + sell_b + add + remove, for example with sell_a.n = 0, sell_b.n = 1, lp.supply going from 2 to 1, pool.b going from 1 to 2, pool.a going from 5 to 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
exit: proved
```

The contract is the same as before, and it is correct. The *promise* is wrong. The product grows with the
square of the pool. Take out half of an honest pool, and the product is divided by four, but the claims only
by two. The compiler shows it with an example.

A promise is a claim about your own understanding. When one fails, the contract is not always what has to
change.

> **Decision: no built-in notion of value.** `pool.a * pool.b` was a good measure in `swap.vow`, until
> people could take assets out. Dividing by the square of the supply is what "the pool per claim" means for
> two assets. Vow could have offered a ready-made `solvent`, but it would be right for one kind of pool
> only. You choose the measure.

## Try it

Add a fee of 0.3% to `exchange.vow`: a parameter `fee: Fraction`, and `* (1 - fee)` on what traders get. A
`Fraction` is always between 0 and 1. What if you write `* (1 + fee)`?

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
```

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
```

The proof covers every allowed fee. Set the actual 0.3% in the journey as 3/1000.

```diff
# fee.journey, from fair.journey
 given b = Usd
+given fee = 3/1000
```

```console
$ vow play fee.vow fee.journey
Pool 905 bytes
line 6: fee 202_897, 697 bytes, cpu 14_557_754, mem 38_524
line 7: fee 225_792, 1_181 bytes, cpu 24_542_981, mem 53_752
line 8: fee 204_187, 690 bytes, cpu 24_542_429, mem 53_752
  NEVER USED: Pool last add + remove
total fee 632_876
```

The [repository journey](../../protocols/exchange.journey) also exercises `add` and `remove`.

</details>

Next: [What "proved" means](07-proved.md)
