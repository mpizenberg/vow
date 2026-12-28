# 6. Everyone at once

An exchange lets people trade one asset for another against a pool. This is the simplest one, without fees:

```vow
# swap.vow
protocol Exchange(a: Asset, b: Asset)

state Pool holds a, b
claim Lp of Pool

let price = pool.b / pool.a

open(x, y, n) by anyone
  caller -> new pool : x a
  caller -> pool : y b
  pool -> caller : n Lp

sellA(n) by anyone
  caller -> pool : n a
  pool -> caller : n * price b, rounding for pool

sellB(n) by anyone
  caller -> pool : n b
  pool -> caller : n / price a, rounding for pool

promise solvent: never lowers pool.a * pool.b
```

`let` gives a name to an expression. `open` has two flows into the new pool: `new pool` creates it, and
`pool` adds to it.

```console
$ vow check swap.vow
solvent: NOT PROVED for sellA + sellB, for example with Lp.supply = 2305843009213693951, pool.a going from 50001 to 12500, pool.b going from 1 to 2, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
```

The price before the transaction is a price for a trade of size zero. Someone who sells a lot at that price
takes too much out. The usual formula, `x * y = k`, gives each trade a price that depends on its size. If
ten people trade, each needs the result of the trade before. That is a "then", and Vow has none.

Instead, ask for *one price for the whole transaction*, such that the pool is right at the end:

```diff
# fair.vow, from swap.vow
-let price = pool.b / pool.a
+let price = (pool.b + total sellB.n) / (pool.a + total sellA.n)
```

```console
$ vow check fair.vow
solvent: proved
```

## Find the price yourself

Let the reserves start at `a` and `b`. Traders bring `x = total sellA.n` units of A and
`y = total sellB.n` units of B. The totals belong to this pool in this transaction. At a single
price `p` in B per A, the A sellers take `x × p` B and the B sellers take `y / p` A.

Try `a = 100`, `b = 400`, `x = 20`, `y = 80`. The two sides can trade directly at 4. Both
reserves stay put. Now let the B sellers stay home. The price falls to 400/120 and the A sellers
can take at most 66 whole B. The pool ends with 120 × 334 = 40,080, a little above 40,000.

Why does this work for *any* mix? Ignore rounding for one line. The price we chose satisfies
`p × (a + x) = b + y`, so

    final A = a + x - y / p = b / p
    final B = b + y - x × p = a × p

Multiply them. The price cancels, leaving `a × b`. Rounding in favor of the pool can only increase
the reserves above those ideal amounts.

**Who checks each trader's cut?** The pool script checks totals. A builder could give Bob's share
of the proceeds to Carol without changing either reserve. Bob's wallet must check his inputs,
outputs and minimum acceptable return before he signs. The proof of `solvent` is for the pool.

```
# fair.journey
given a = Gold
given b = Usd

alice open(1_000_000, 4_000_000, 2_000_000) as pool
bob sellA(1_000) on pool, carol sellB(3_000) on pool, dan sellA(200) on pool
bob sellA(1_000) on pool
```

```console
$ vow play fair.vow fair.journey
Pool 722 bytes
line 5: fee 205_374, 810 bytes, cpu 15_169_210, mem 42_089
line 6: fee 224_556, 1_238 bytes, cpu 19_802_965, mem 42_362
line 7: fee 202_951, 747 bytes, cpu 19_801_008, mem 42_362
total fee 632_881
```

Compare lines 6 and 7. The CPU and memory are almost identical. The batch costs about 20,000 lovelace
more because its transaction is larger. It saves two separate transaction fees.

> **Decision: one moment pays off here.** If trades ran in order, whoever builds the transaction could put
> their own before and after yours. With one price there is no before and after. In a
> [model](../../vow-a-language-for-cardano-protocols.md#third-example-an-exchange-with-one-price), an
> attacker who traded just before a victim made 4,751 in sequence, and nothing in one batch. This doesn't
> make an exchange immune: someone can still trade in the transaction before yours, or leave your order out.

> **Inside the compiler.** `vow rules fair.vow` lists `sellA.n` and `sellB.n` as hints. The price contains
> both totals, so the inequalities contain products of unknowns and elimination doesn't apply. Then the
> redeemer states the totals. The script doesn't trust them: it checks that they are not negative, and that
> they agree with what moved.

## When actions can't be combined

People also want to add and remove liquidity. Someone who has a hundredth of the claims should get a
hundredth of both assets:

```vow
# exchange.vow
protocol Exchange(a: Asset, b: Asset)

state Pool holds a, b
claim Lp of Pool

let price = (pool.b + total sellB.n) / (pool.a + total sellA.n)

open(x, y, n) by anyone
  caller -> new pool : x a
  caller -> pool : y b
  pool -> caller : n Lp

sellA(n) by anyone
  caller -> pool : n a
  pool -> caller : n * price b, rounding for pool

sellB(n) by anyone
  caller -> pool : n b
  pool -> caller : n / price a, rounding for pool

add(n) by anyone, alone
  caller -> pool : n * pool.a / Lp.supply a, rounding for pool
  caller -> pool : n * pool.b / Lp.supply b, rounding for pool
  pool -> caller : n Lp

remove(n) by anyone, alone
  caller -> pool : n Lp
  pool -> caller : n * pool.a / Lp.supply a, rounding for pool
  pool -> caller : n * pool.b / Lp.supply b, rounding for pool

promise solvent: never lowers pool.a * pool.b / (Lp.supply * Lp.supply)
promise exit: anyone can remove(n)
```

`alone` means that nobody else uses the state in this transaction. Is it needed? Take it away from `remove`
and ask:

```console
$ vow check exchange.vow
solvent: proved
exit: proved
```

```diff
# wrong.vow, from exchange.vow
-remove(n) by anyone, alone
+remove(n) by anyone
```

```console
$ vow check wrong.vow | grep solvent
solvent: NOT PROVED for sellA + sellB + remove, for example with sellA.n = 0, sellB.n = 2, `sellA` moving 0, `sellB` moving 100, Lp.supply going from 2305843009213693952 to 576460752303423488, pool.b going from 1 to 3, pool.a going from 250 to 4, a transaction valid from 0 to 10. `vow counterexample` gives a transaction that does it.
```

Each action is harmless by itself, and the mix is a theft. `remove` pays out at the reserves *before* the
transaction, while a large trade changes them. This is what makes composition hard: testing every action
tells you nothing about pairs. So a promise in Vow is proved for every mix that the script accepts, never
for one action.

You don't have to mark everything `alone`. The compiler knows which actions add up:

- Actions that only move amounts, in proportion to what each chooses, can be used by any number of people,
  if they ask for the same approvals, times and conditions. `vow rules` joins their names with `+`.
- An action that sets a field, pays someone, or creates or ends a state is used once, with no other.
- If the effect of an action is not proportional to its amounts, the compiler asks you to mark it:

```diff
# wrong.vow, from fair.vow
 sellA(n) by anyone
   caller -> pool : n a
-  pool -> caller : n * price b, rounding for pool
+  pool -> caller : n * n * price b, rounding for pool
```

```console
$ vow check wrong.vow
wrong.vow:14:1: The effect of `sellA` is not proportional to its amounts, so several uses would not add up. Mark it `alone`.
```

## A promise that was wrong

The first design of Vow promised that no trade lowers `pool.a * pool.b` per claim. Try it:

```diff
# wrong.vow, from exchange.vow
-promise solvent: never lowers pool.a * pool.b / (Lp.supply * Lp.supply)
+promise solvent: never lowers pool.a * pool.b / Lp.supply
```

```console
$ vow check wrong.vow
solvent: NOT PROVED for remove, for example with pool.b going from 50001 to 1, Lp.supply going from 2305843009213693952 to 46115937865516, pool.a going from 2500100 to 100, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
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

 sellA(n) by anyone
   caller -> pool : n a
-  pool -> caller : n * price b, rounding for pool
+  pool -> caller : n * price * (1 - fee) b, rounding for pool

 sellB(n) by anyone
   caller -> pool : n b
-  pool -> caller : n / price a, rounding for pool
+  pool -> caller : n / price * (1 - fee) a, rounding for pool
```

```console
$ vow check fee.vow
solvent: proved
exit: proved
```

```diff
# wrong.vow, from fee.vow
 sellA(n) by anyone
   caller -> pool : n a
-  pool -> caller : n * price * (1 - fee) b, rounding for pool
+  pool -> caller : n * price * (1 + fee) b, rounding for pool

 sellB(n) by anyone
   caller -> pool : n b
-  pool -> caller : n / price * (1 - fee) a, rounding for pool
+  pool -> caller : n / price * (1 + fee) a, rounding for pool
```

```console
$ vow check wrong.vow
solvent: NOT PROVED for sellA + sellB, for example with fee.num = 100, sellB.n = 50000, fee.den = 101, Lp.supply = 2305843009213693952, pool.b going from 2 to 51, pool.a going from 51 to 1, sellA.n = 52, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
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
Pool 995 bytes
line 6: fee 209_561, 810 bytes, cpu 15_485_749, mem 43_293
line 7: fee 229_167, 1_240 bytes, cpu 21_413_754, mem 47_778
line 8: fee 207_563, 749 bytes, cpu 21_411_797, mem 47_778
  NEVER USED: Pool add
  NEVER USED: Pool remove
  NEVER USED: Pool last remove
total fee 646_291
```

The [repository journey](../../protocols/exchange.journey) also exercises `add` and `remove`.

</details>

Next: [What "proved" means](07-proved.md)
