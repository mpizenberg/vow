# 4. Time is an interval

A script never learns what time it is. It only sees the validity interval of the transaction: "somewhere
between 2000 and 3000". Whoever builds the transaction chooses this interval, so whoever submits it chooses
what the script knows. This chapter is about not being fooled by that.

## Time as a right

A generous boss pays a worker 2 Usd for each millisecond of work.

```vow
# salary.vow
protocol Salary

state Job(worker: Party, boss: Party, money: Asset, rate: Int, start: Time, drawn: Int)
  holds money, staked by boss

draw(n) by worker
  require drawn + n <= rate * time since start
  job -> worker : n money
  job becomes job(drawn: drawn + n)

promise paced: only draw lowers job.money
```

`require` adds a condition. `time since start` is the time that has passed since `start`. If the interval is
1500 to 1600 and `start` is 1000, is that 500 or 600?

```console
$ vow rules salary.vow
Job: draw
  hints 
  fact approved
  fact net:job.money + job.rate * now.from - job.rate * job.start - job.drawn >= 0
  fact -1 - net:job.money >= 0
  change job.money: net:job.money
  becomes Job
  sets job.drawn: -net:job.money + job.drawn
```

The script uses `now.from`, the start of the interval. So it is 500, the shortest time possible. For the
worker time is a right, so the doubt counts against them.

```
# salary.journey
boss creates job(worker, boss, Usd, 2, 1000, 0) holding 10_000 Usd as job
at 1500 to 1600: worker draw(1_000) on job
rejected at 1700 to 1800: worker draw(500) on job
at 1700 to 1800: worker draw(400) on job
```

```console
$ vow play salary.vow salary.journey
Job 422 bytes
line 2: fee 179229, 542 bytes, cpu 0, mem 0
line 3: fee 204122, 870 bytes, cpu 21063224, mem 45269
line 4: fee 202374, 870 bytes, cpu 9439461, mem 29496
line 5: fee 204122, 870 bytes, cpu 21067138, mem 45269
total fee 789847
```

## Time as a burden

A lot starts at a high price that falls until someone buys. The buyer would like the price to be as low as
possible:

```vow
# lot.vow
protocol Clearance

state Lot(seller: Party, high: Int, drop: Int, start: Time) staked by seller

buy by anyone, after start
  caller -> seller : high - drop * time since start ada, rounding for seller
  lot -> caller : rest

cancel by seller
  lot -> seller : rest

promise full: buy -> seller : high - drop * time since start ada
promise mine: seller can cancel
```

`rounding for seller` is needed although nothing is divided. An interval is an uncertain amount too, and
someone has to gain the difference. Here it means the highest price at any moment of the interval:

```console
$ vow check lot.vow
full: proved for every `Lot` that passes its test
mine: proved for every `Lot` that passes its test

$ vow rules lot.vow
Lot: buy
  hints 
  fact now.from - lot.start >= 0
  fact lot.high - lot.drop * now.from + lot.drop * lot.start >= 0
  fact paid:0:ada - lot.high + lot.drop * now.from - lot.drop * lot.start >= 0
  pays ada: paid:0:ada

Lot: cancel
  hints 
  fact approved
```

The line above it says that the price isn't negative. **A flow can't be below zero.** Once the price would
be, nobody can buy, so an auction like this needs an end or a lowest price.

An early version of the compiler decided from the formula which end of the interval to check, and an
attacker always bought at the lowest price. Now the rule is simple. A condition on time must hold *at every
moment* of the interval. If the compiler can see which end is worse, the script checks that end. If the
direction depends on other numbers, it checks both.

This works because something that changes evenly has its worst moment at one of the two ends. If time is
multiplied by itself, the worst moment could be in the middle, and the compiler says so:

```console
$ sed 's/drop \* time since start ada, r/drop * time since start * time since start ada, r/' lot.vow > wrong.vow; vow check wrong.vow
wrong.vow:6:1: `buy` multiplies the time by itself. A script only knows an interval, and can't tell what happens inside it.
```

## Storing the time

The boss wants to restart the clock. There is no `now` to store, so this fails:

```vow
# restart.vow
protocol Salary

state Job(worker: Party, boss: Party, money: Asset, rate: Int, start: Time) holds money, staked by boss

restart by boss
  job becomes job(start: start + time since start)
```

```console
$ vow check restart.vow
restart.vow:7:3: `job.start` can't store the time, because a script only knows an interval. Take it as a parameter, and say `before` or `after` it.
```

The error gives the solution. The caller proposes a moment, and `after` bounds it on one side:

```
restart(moment: Time) by boss, after moment
  job becomes job(start: moment)
```

> **Decision: no current time, at all.** A keyword `now` that meant "the start of the interval" would be
> shorter. It would also be wrong half of the time, and look right every time. Without it, whoever writes
> the contract has to say which side is bounded, which leads to the next problem.

## A theft that is proved safe

Eve rents out a violin by the day. The renter chooses when the rental starts:

```vow
# violin.vow
protocol Violin

state Shelf(owner: Party, price: Money) staked by owner
state Rented(owner: Party, price: Money, until: Time) staked by owner

rent(start: Time) by anyone, before start
  caller -> owner : price
  shelf becomes rented(owner, price, start + 86_400_000)

expire by anyone, after until
  rented becomes shelf(owner, price)

promise paid: rent -> owner : price
promise returned: anyone can expire
```

```console
$ vow check violin.vow
paid: proved
returned: proved for every `Rented` that passes its test
```

Both promises are proved, and Eve can still lose her violin. Can you see how? `before start` stops a rental
from starting in the past. Nothing stops it from starting in the year 3000, for the price of one day.
`returned` is true. The violin will come back, a thousand years from now.

The fix is to bound both sides: `rent(start: Time) by anyone, before start, after start - 86_400_000`. Two
of our own protocols had this bug, and an adversary found it. **The compiler can't know that a thousand
years is wrong. It proves what you promise, not what you meant.** Chapter 7 returns to this.

> **Inside the compiler.** Conditions of a state (`where`, in chapter 8) may mention time only if they stay
> true once they are: `time since start >= 0` is accepted, `time since start <= 100` is an error. The
> compiler relies on what a state says without checking it again, so nothing in a state may silently stop
> being true.

## Try it

Let the boss take back what the worker hasn't earned, after an end date. Decide what should happen to money
that was earned and not drawn. Then write a promise for the worker.

<details>
<summary>One answer</summary>

```vow
# notice.vow
protocol Salary

state Job(worker: Party, boss: Party, money: Asset, rate: Int, start: Time, drawn: Int, end: Time)
  holds money, staked by boss,
    where drawn <= rate * (end - start), job.money >= rate * (end - start) - drawn

draw(n) by worker, before end
  require drawn + n <= rate * time since start
  job -> worker : n money
  job becomes job(drawn: drawn + n)

dismiss by anyone, after end
  job -> worker : rate * (end - start) - drawn money
  job -> boss : rest

promise earned: dismiss -> worker : rate * (end - start) - drawn money
promise sole: only draw, dismiss lower job.money
promise free: anyone can dismiss
```

```console
$ vow check notice.vow
earned: proved
sole: proved
free: proved for every `Job` that passes its test
```

Each condition is there because something goes wrong without it:

- `before end`, and `drawn <= ...`. A worker who draws after the end takes more than they earned until then.
  The flow to them in `dismiss` would be below zero, so it is refused, and the worker empties the job.
- `by anyone`. The worker can't draw after the end. If only the boss could `dismiss`, they could keep the
  last wages waiting forever.
- `job.money >= ...`. The boss could promise wages and not lock them. `where` holds as long as the state
  exists: actions must preserve it, and a wallet can test it before the work starts (chapter 7).

`free` is the promise that finds these. Without the conditions:

```console
$ sed 's/, before end//; s/staked by boss,$/staked by boss/; /^    where/d' notice.vow > wrong.vow; vow check wrong.vow | grep free
free: NOT PROVED for dismiss, for example with job.end = 1, job.rate = 1, job.start = 1, job.drawn = 50001, a transaction valid from 2 to 3.
```

</details>

Next: [Shares of a pool](05-claims.md)
