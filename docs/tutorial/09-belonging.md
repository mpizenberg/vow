# 9. States that belong to a state

Carol owns 200,000 Gold and doesn't want to sell it, but she needs 100,000 Usd for a month. A pool lends her the
Usd. In return, she leaves her Gold as a pledge. When she pays back what she owes, plus a fee, she gets the Gold
back. If she doesn't, someone else can pay in her place, and keep the Gold.

Where do we write down that Carol has borrowed something? The first idea is a list in the datum of the pool. But
with every loan, this list gets longer, and one day the pool doesn't fit in a transaction any more. Then nobody can
repay, and nobody can leave. So each loan needs a UTxO of its own.

And that raises a question that is harder than it looks. A month later, somebody comes to the pool and says: "Here
is my loan. I owe you a million, and I am paying it back." How does the pool know that it has ever made this loan?
Anyone can send a UTxO to the right address, with any datum. If the pool believes a forged one, its books are wrong,
and everybody who has a share in it pays for that.

In this chapter, we'll build such a pool, see how a loan proves that it is genuine, and find out how a loan of zero
can lock in everybody.

## The pool and its loans

The contract is longer than the others, so we'll write it in three parts. First, what exists:

```vow
# credit.vow
protocol Credit(asset: Asset, pledge: Asset, fee: Fraction)

state Pool(lent: Int) holds asset, where lent == total loan.debt
claim share of Pool

state Loan(borrower: Owner, debt: Int, until: Time) of Pool
  holds pledge, staked by borrower

let worth = (pool.asset + lent) / share.supply
```

There are two kinds of state. The new thing is `of Pool`: each `Loan` belongs to one pool. Only an action that also
uses this pool can create or end it.

The pool remembers one number, `lent`. It is how much Usd is out, in all loans together. Why does it need this?
Because of the price of a share. Say that the pool had 1,500,000 Usd for 1,500,000 shares, and has lent 300,000. It
only holds 1,200,000 now. If we divided this by the shares, each would be worth 0.80, and a newcomer could buy them
too cheaply. But nothing is lost, as the borrowers will pay back. So `worth` adds what is lent to what is there.

`where lent == total loan.debt` says that this number is right. We'll look at it in a moment. Next, the lenders. For
them, this is the vault of chapter 5:

```vow
# credit.vow, continued
open(n) by anyone
  anywhere -> new pool(0) : n asset
  pool -> anywhere : n share

deposit(n) by anyone
  anywhere -> pool : n asset
  pool -> anywhere : n / worth share, rounding for pool

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s * worth asset, rounding for pool
```

And the borrowers:

```vow
# credit.vow, continued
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

Carol borrows `d` Usd and leaves `c` Gold. To keep the example simple, she has to leave two Gold for each Usd,
whatever they are worth. (In chapter 11, we'll see how a contract learns a real price.) When she repays, the loan
ends, and its `rest`, which is her Gold, goes wherever she wants. If the month is over and she hasn't repaid,
`anyone` can do it instead, and take the Gold. Either way, `lent` changes by the same amount as the debts do.

## A sum that no script can see

Now back to `where lent == total loan.debt`. `total loan.debt` is the sum over *all* loans of this pool. There may
be a thousand of them, and the transaction only contains one. So no script can add them up. How can the pool rely on
this equality?

Let's see what happens if we forget to update `lent` when someone repays:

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
wrong.vow:32:1: `repay` can break what `Pool` says about a total: it would need -total loan.debt + pool.lent + loan.debt == 0.
```

This isn't a promise that fails. It is an error, and the contract doesn't compile. Usually, when the compiler can't
prove a `where`, the script checks it. Here the script couldn't, so a proof is the only way. No proof, no contract.

The proof itself is simple. We don't know the sum, but we know how it *changes*. When a pool is created, there are
no loans, and `lent` is 0. When Carol borrows 100,000, there is one more loan with this debt, so the sum grows by
100,000, and so does `lent`. When she repays, both fall by 100,000. If they were equal before, they are equal after.
And nothing else can change the sum, because no other action touches a debt.

So the pool knows something that it could never check. That is why a loan can't end without its pool: if it could,
`lent` would be wrong from then on.

## How a loan proves that it is genuine

This argument has one weak point. It only works if every loan was really made by the pool. What about the forged one
from the beginning?

The pool in chapter 5 proves that it is real by the shares that it holds. For loans, Vow does something similar.
When the pool is created, it gets a second supply of tokens, which are called **seals**. It puts one in each new
loan, and takes it back when the loan ends. Nobody else can ever have one, because the scripts never let a seal go
anywhere else. So whoever shows a loan with a seal shows a real one.

You don't write anything for this. But you can see it in the rules:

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

`change seal of Pool: -1` means that one seal leaves the pool. And the last line says that the new loan gets it,
together with Carol's Gold.

> **Inside the compiler.** The first version of the seals had a terrible mistake. A token could be vouched for by
> another token, which was vouched for by the next one, and the last of this chain vouched for itself. So anyone
> could mint shares of any pool. All promises were proved, because the proofs take for granted that tokens are
> genuine. We found it by writing the same contract a second time, in Aiken, and comparing the two. Since then, each
> protocol in this repository has such a second version, and both have to give the same answer for thousands of
> altered transactions.

## A loan of zero

Let's check the three promises. `fair` is for the lenders who stay, as in chapter 5. `repayable` is for Carol.
`exit` is for the lenders who want to leave. They can't always do that, since their money may be lent, so it only
promises something when nothing is.

```console
$ vow check credit.vow
fair: proved
repayable: proved
exit: NOT PROVED for last deposit + redeem, for example with share.supply = 1, total loan.debt = 0, pool.lent = 0, pool.asset = 1, fee.den = 1, fee.num = 0, redeem.s = 1, `redeem` moving 1, a transaction valid from 0 to 1.
```

Why does `exit` fail? In the example, nothing is lent. There is one share left, for 1 Usd, and its owner wants to
leave. (`last deposit + redeem` is the case where all shares come back, and the pool ends.) That should work!

A pool can only end when all its seals have come back, or in other words, when there are no loans any more. Now ask
yourself: if the debts add up to zero, does this mean that there are no loans? Not quite. There could be a loan with
a debt of *zero*. Nobody has a reason to repay it. And until its end date, nobody can seize it either. So the last
lenders would have to wait, perhaps for years, because of a loan of nothing.

"But nobody can borrow zero", you may say. That is true, because an amount is always above zero. But once again, you
know this from looking at `borrow`, and the state doesn't say it. So let's write it down:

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

If each loan is at least 1, and the sum is 0, there can't be any loans. That is all the compiler needed.

Here is a whole story. Dan is greedy and wants to leave one Gold less than he should. Then he borrows correctly, but
doesn't pay back, and Erin does it for him:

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

`with loan` names the second state that an action uses. Carol and Erin paid a fee of 5%, so Bob and Alice take out
more than they put in.

## What it costs to belong

Look at the journey again. Carol and Dan can't borrow in the same transaction. Each loan changes `lent`, and an
action that sets a field is used alone, as we saw in chapter 6. And every borrower needs the same UTxO, the pool, so
they have to go one after the other. Many people can still deposit or withdraw together, but loans are made one by
one.

If your protocol doesn't need a common pool, let each position stand by itself, like the options in chapter 8. Then
nobody has to wait for anybody.

> **Decision: a loan can't begin or end without its pool.** Could a loan not prove by itself where it comes from? It
> could, with a chain of transactions that leads back to the pool, or with a script of its own. We chose to put the
> loan and its pool in one script. The part for the loan is tiny: it only checks that the part for the pool runs,
> which then looks after both. The price is that everybody waits for the pool. There is also a limit: an action that
> uses both has to end the loan, so in this version Carol can't repay a part of it. A loan can still change on its
> own, as long as it doesn't touch what the pool counts.

## Try it

1. This contract repeats one of the mistakes of chapter 4, and all promises are proved. Which one?
2. After the end date, `seize` lets anyone pay the debt and take the Gold. Why doesn't the pool simply keep the
   Gold? Try to write this action, and see what the compiler says.

<details>
<summary>Answer to 1</summary>

It is the violin again. Nobody limits `until`. Mallory can borrow everything until the year 5000, and `seize` won't
help before that. `exit` doesn't notice, because it only makes a promise for a pool that has lent nothing.

When someone chooses a time, limit it on both sides. Here, a loan can't already be over, and can't last longer than
30 days:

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

</details>

<details>
<summary>Answer to 2</summary>

Here is a small version of the contract, with an action `take` that puts the Gold in the pool:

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

The pool only holds Usd. You could add `pledge` to its `holds`, but that would only be the beginning. The pool would
then have Usd *and* Gold. What is a share worth now? You need a price for the Gold to say it. And the promise `fair`
can't be true any more, because a pool that gets Gold instead of Usd may well have lost something.

With `seize`, someone else takes this risk, and the pool only ever deals with Usd. But that has a weak side too. If
the Gold loses so much of its value that nobody wants to pay the debt for it, the loan stays forever, and the pool
still counts it as money. A real lending protocol needs an answer to this.

</details>

Next: [Who may act](10-people.md)
