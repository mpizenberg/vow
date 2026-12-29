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
# exchange.vow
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

add(n) by anyone, alone
  anywhere -> pool : n * pool.a / lp.supply a, rounding for pool
  anywhere -> pool : n * pool.b / lp.supply b, rounding for pool
  pool -> anywhere : n lp

remove(n) by anyone, alone
  anywhere -> pool : n lp
  pool -> anywhere : n * pool.a / lp.supply a, rounding for pool
  pool -> anywhere : n * pool.b / lp.supply b, rounding for pool

promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
promise exit: anyone can remove(n)
```

`alone` is new. It means that nobody else uses the pool in the same transaction, so liquidity never moves next
to a trade. That is a real restriction in a chapter about doing things together, so is it needed? Take it away
from `remove` and ask:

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
solvent: NOT PROVED for sell_a + sell_b + remove, for example with sell_a.n = 0, sell_b.n = 1, `sell_a` moving 0, `sell_b` moving 15, lp.supply going from 1828782020630234 to 472189487316297, pool.b going from 1 to 2, pool.a going from 30 to 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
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

There are two ways out:

- **Keep them apart**, with `alone`. This is what `exchange.vow` does. The cost is a wait: whoever moves liquidity
  needs a transaction without trades.
- **Make the price know about the liquidity.** Resize the pool first, then price the trades on what stays:

  ```vow
  let size = (lp.supply + total add.n - total remove.n) / lp.supply
  let price = (pool.b * size + total sell_b.n) / (pool.a * size + total sell_a.n)
  ```

  When Mallory removes half, `size` is 1/2, and her 99 Gold only get 132 Usd. The theft is gone, and everyone
  could act together.

The second is the better exchange, but Vow isn't ready for it. The minus sign hides from the compiler that the
price never divides by zero, so it adds a check to each kind of trade, and then no longer lets `sell_a` and
`sell_b` share a transaction. That would lose the single price for everyone, so this chapter keeps them apart.

`add` is `alone` for a weaker reason. Next to a trade it takes nothing from the others, but Vow doesn't find the
proof, and it only promises what it can prove.

You don't have to mark everything `alone`. The compiler knows which actions add up:

- Actions that only move amounts, in proportion to what each chooses, can be used by any number of people,
  if they ask for the same approvals, times and conditions. `vow rules` joins their names with `+`.
- An action that sets a field, pays someone, or creates or ends a state is used once, with no other. The compiler
  refuses `alone` there, because it would change nothing.
- If the effect of an action is not proportional to its amounts, the compiler asks you to mark it:

```diff
# wrong.vow, from fair.vow
 sell_a(n) by anyone
   anywhere -> pool : n a
-  pool -> anywhere : n * price b, rounding for pool
+  pool -> anywhere : n * n * price b, rounding for pool
```

```console
$ vow check wrong.vow
wrong.vow:14:1: The effect of `sell_a` is not proportional to its amounts, so several uses would not add up. Mark it `alone`.
```

## A promise that was wrong

The first design of Vow promised that no trade lowers `pool.a * pool.b` per claim. Try it:

```diff
# wrong.vow, from exchange.vow
-promise solvent: never lowers pool.a * pool.b / (lp.supply * lp.supply)
+promise solvent: never lowers pool.a * pool.b / lp.supply
```

```console
$ vow check wrong.vow
solvent: NOT PROVED for remove, for example with lp.supply going from 2 to 1, pool.a going from 2 to 1, pool.b going from 2 to 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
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
solvent: NOT PROVED for sell_a + sell_b, for example with fee.num = 1, sell_b.n = 1, fee.den = 1, lp.supply = 1, pool.b going from 1 to 1, pool.a going from 2 to 1, sell_a.n = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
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
Pool 982 bytes
line 6: fee 204_052, 697 bytes, cpu 14_557_754, mem 38_524
line 7: fee 226_109, 1_181 bytes, cpu 20_502_936, mem 44_282
line 8: fee 204_504, 690 bytes, cpu 20_497_065, mem 44_282
  NEVER USED: Pool add
  NEVER USED: Pool remove
  NEVER USED: Pool last remove
total fee 634_665
```

The [repository journey](../../protocols/exchange.journey) also exercises `add` and `remove`.

</details>

Next: [What "proved" means](07-proved.md)
