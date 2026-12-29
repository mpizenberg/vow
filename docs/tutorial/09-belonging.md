# 9. States that belong to a state

A pool lends its assets. The pool has to know how much is lent out, and each loan needs its own pledge,
borrower and end date. If all loans were in the datum of the pool, it would grow until it doesn't fit in a
transaction. So each loan is a UTxO of its own.

This raises a hard question. When a borrower repays, the pool lowers what it says is lent. How does it know
that *this* loan is one that it made, and not a forgery that says "I owed a million, and I am paying it
back"?

```vow
# credit.vow
protocol Credit(asset: Asset, pledge: Asset, fee: Fraction)

state Pool(lent: Int) holds asset, where lent == total loan.debt
claim share of Pool

state Loan(borrower: Owner, debt: Int, until: Time) of Pool
  holds pledge, staked by borrower

let worth = (pool.asset + lent) / share.supply

open(n) by anyone
  anywhere -> new pool(0) : n asset
  pool -> anywhere : n share

deposit(n) by anyone
  anywhere -> pool : n asset
  pool -> anywhere : n / worth share, rounding for pool

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s * worth asset, rounding for pool

borrow(d, c, until: Time, who: Owner) by anyone
  require c >= 2 * d
  anywhere -> new loan(who, d, until) : c pledge
  pool -> anywhere : d asset
  pool becomes pool(lent: lent + d)

repay by loan.borrower
  anywhere -> pool : loan.debt * (1 + fee) asset, rounding for pool
  loan -> anywhere : rest
  pool becomes pool(lent: lent - loan.debt)

seize by anyone, after loan.until
  anywhere -> pool : loan.debt * (1 + fee) asset, rounding for pool
  loan -> anywhere : rest
  pool becomes pool(lent: lent - loan.debt)

promise fair: never lowers worth
promise repayable: loan.borrower can repay
promise exit: anyone can redeem(s) when lent == 0
```

Two things are new:

- `state Loan(...) of Pool`: a loan belongs to one pool. Only actions on this pool create and end it.
- `total loan.debt`: the sum over *all* loans that belong to this pool.

To keep the example short, the pledge must have at least twice as many units as the debt, regardless of value. Chapter 11
brings prices.

## The script can't add up all loans

`where lent == total loan.debt` is a claim about UTxOs that are not in the transaction. No script can check
it. Look at what happens if `repay` forgets the bookkeeping:

```diff
# wrong.vow, from credit.vow
 repay by loan.borrower
   anywhere -> pool : loan.debt * (1 + fee) asset, rounding for pool
   loan -> anywhere : rest
-  pool becomes pool(lent: lent - loan.debt)
+  pool becomes pool(lent: lent)
```

```console
$ vow check wrong.vow
wrong.vow:30:1: `repay` can break what `Pool` says about a total: it would need -total loan.debt + pool.lent + loan.debt == 0.
```

This is an *error*, not a failed promise. In other places, a condition that can't be proved becomes a check
of the script. This one can't be checked on chain, so the compiler only accepts actions for which it has a
proof.

With it, the pool knows something that it could never verify, and `worth` can count the money that is lent
out. Two people who deposit while everything is lent get a correct price.

> **Inside the compiler.** The proof is about one step at a time. `borrow` adds a loan with debt `d`, so the
> total grows by `d`, and so does `lent`. `repay` ends a loan, so the total falls by its debt. If nothing
> else touches a loan, the equation holds forever. This is why a loan can't end alone, and why an action on
> a loan alone can't change a field that a total mentions.

## Seals

The proof relies on all loans being genuine. Each loan holds a token called a **seal**. The pool is created
with a second supply of 2^63 - 1 tokens, and gives one to each loan. When the loan ends, the seal comes
back. Look at `borrow`:

```console
$ vow rules credit.vow | awk -v RS= '/Pool: borrow/'
Pool: borrow
  no hints
  fact 4611686018427387903 - share.supply >= 0
  fact -1 - net:asset >= 0
  fact -1 + paid:0:seal of Pool >= 0
  fact paid:0:pledge + 2 * net:asset >= 0
  fact borrow.until >= 0
  change seal of Pool: -1
  change asset: net:asset
  becomes Pool
  sets pool.lent: pool.lent - net:asset
  pays pledge: paid:0:pledge, seal of Pool: paid:0:seal of Pool to new Loan
```

You never write seals. But they appear in rules and in counterexamples, and they decide when a pool can end.

> **Inside the compiler.** The first version of the seals had a terrible bug. The policy accepted a chain of
> tokens in which each vouched for the next, down to one that vouched for itself. Anyone could mint shares
> of any pool. All promises were proved, because proofs take tokens to be genuine. It was found by writing
> the same contract in Aiken, independently, and comparing. This is why every protocol in this repository
> has a second version in Aiken, and both must give the same verdict on every altered transaction.

## Could the last lender get stuck?

Now the promises:

```console
$ vow check credit.vow
fair: proved
repayable: proved
exit: NOT PROVED for last deposit + redeem, for example with share.supply = 1, total loan.debt = 0, pool.lent = 0, pool.asset = 1, fee.den = 1, fee.num = 0, redeem.s = 1, `redeem` moving 1, a transaction valid from 0 to 1.
```

`exit` says that people can leave when nothing is lent. In the example, everybody leaves at once: `last
deposit + redeem` is the rule for returning all shares. `pool.lent` is 0. Why would this be refused?

A pool can only end when all seals are back. So the compiler asked itself: can the total debt be zero while
a loan still exists? As far as it knows, yes: *a loan with a debt of zero*. Nobody would bother to repay it,
and until someone may seize it, at a date that its borrower chose, the last people in the pool would be
stuck.

You may object that `borrow` only makes loans above zero, since amounts are positive. That is right, but the
state doesn't say it. Say it:

```diff
# sound.vow, from credit.vow
 state Loan(borrower: Owner, debt: Int, until: Time) of Pool
-  holds pledge, staked by borrower
+  holds pledge, staked by borrower, where debt >= 1
```

```console
$ vow check sound.vow
fair: proved
repayable: proved
exit: proved
```

Now each loan records at least 1 unit of debt, so there are no more loans than the total debt. If the total is zero,
there are none. The [insurance protocol](../../protocols/insurance.vow) needs the same line.

```
# credit.journey
given asset = Usd
given pledge = Gold
given fee = 1/20

alice open(1_000_000) as pool
bob deposit(500_000) on pool
carol borrow(100_000, 200_000, 5000, carol) on pool as loan
rejected: dan borrow(100_000, 199_999, 5000, dan) on pool as greedy
dan borrow(200_000, 400_000, 5000, dan) on pool as risky
carol repay() on pool with loan
rejected at 4000 to 4100: erin seize() on pool with risky
at 6000 to 6100: erin seize() on pool with risky
bob redeem(500_000) on pool
alice redeem(1_000_000) on pool
```

```console
$ vow play sound.vow credit.journey
Pool 1_552 bytes, Loan 1_552 bytes
line 6: fee 221_040, 855 bytes, cpu 19_085_226, mem 58_616
line 7: fee 216_487, 773 bytes, cpu 19_029_043, mem 42_316
line 8: fee 227_612, 976 bytes, cpu 28_775_910, mem 68_142
line 9: fee 224_984, 974 bytes, cpu 14_687_449, mem 41_719  rejected by Pool script
line 10: fee 227_612, 976 bytes, cpu 28_775_910, mem 68_142
line 11: fee 224_542, 846 bytes, cpu 38_477_686, mem 101_938
line 12: fee 222_862, 812 bytes, cpu 37_057_286, mem 100_534  rejected by Pool script
line 13: fee 222_883, 812 bytes, cpu 37_105_286, mem 100_834
line 14: fee 215_343, 747 bytes, cpu 19_027_086, mem 42_316
line 15: fee 210_664, 644 bytes, cpu 13_009_967, mem 47_283
total fee 1_766_183
```

`with loan` names the second state that an action uses.

> **Decision.** Creating or ending a loan requires its pool. The alternative was to let a loan prove its origin
> through a chain of transactions, or to give loans their own script. Now a loan and its pool share one
> script, and the loan's part of it is tiny: it checks that the pool's part runs and looks after it. The
> price is **contention**: every borrower and every lender needs the same UTxO, so there is one transaction
> at a time for those operations. A loan can change on its own if it preserves what the pool counts.
> Many people can deposit together, but loans are made one by one. An action
> that uses both has to *end* the loan, so it can't be repaid in parts. If your protocol can work with
> separate positions, like the option, it scales better.

## Try it

1. One of the mistakes of chapter 4 is in this contract, and all promises are proved. Which one?
2. After the end date, `seize` lets anyone pay the debt and take the pledge. Why does the pool not simply
   take the pledge itself? Try to write that action, and read what the compiler says.

<details>
<summary>Answers</summary>

Nothing limits `until`. Someone can borrow the whole pool until the year 5000, and `seize` won't help before
that. `exit` is proved because it only speaks of a pool in which nothing is lent. Bind the date to the
present. Allow at most 30 days and refuse loans that have already expired.

```diff
# bound.vow, from sound.vow
+let day = 86_400_000
+
-borrow(d, c, until: Time, who: Owner) by anyone
+borrow(d, c, until: Time, who: Owner) by anyone, before until, after until - 30 * day
```

```console
$ vow check bound.vow
fair: proved
repayable: proved
exit: proved
```

For the second question:

```vow
# take.vow
protocol Credit(asset: Asset, pledge: Asset)

state Pool(lent: Int) holds asset, where lent == total loan.debt
claim share of Pool

state Loan(borrower: Owner, debt: Int, until: Time) of Pool
  holds pledge, staked by borrower, where debt >= 1

open(n) by anyone
  anywhere -> new pool(0) : n asset
  pool -> anywhere : n share

borrow(d, c, until: Time, who: Owner) by anyone
  anywhere -> new loan(who, d, until) : c pledge
  pool -> anywhere : d asset
  pool becomes pool(lent: lent + d)

take by anyone, after loan.until
  loan -> anywhere : rest
  anywhere -> pool : loan.pledge pledge
  pool becomes pool(lent: lent - loan.debt)
```

```console
$ vow check take.vow
take.vow:21:3: `pool` doesn't say that it can hold this asset. Add it to the `holds` of `Pool`.
```

The pool only `holds asset`. You could add `pledge` to it. But then the shares are worth two assets, `worth`
needs a price for the second, and the promise `fair` has to say what it means when a loan is lost. With
`seize`, somebody else takes this risk, and the pool stays simple. If nobody wants the pledge at that price,
though, the debt stays in the books forever. A real protocol needs an answer to that.

</details>

Next: [Who may act](10-people.md)
