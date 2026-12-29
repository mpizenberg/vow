# 4. Time is an interval

A script never learns what time it is. It only sees the validity interval of the transaction: "somewhere
between 2000 and 3000". Whoever builds the transaction chooses this interval, so whoever submits it chooses
what the script knows. A finite interval includes its start and excludes its end. Vow uses the
end itself as a conservative bound when computing amounts.

| Validity interval | `before 5000` | `after 5000` |
| --- | --- | --- |
| [4900, 5000) | yes | no |
| [4900, 5100) | no | no |
| [5000, 5100) | no | yes |

A transaction straddling a deadline fits neither side. Two transactions can meet at the deadline
without overlapping. We'll use that property for a covered option.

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

`time since start` is the time that has passed since `start`. If the interval is 1500 to 1600 and `start` is
1000, is that 500 or 600?

```console
$ vow rules salary.vow
Job: draw
  no hints
  fact approved by job.worker
  fact net:job.money + job.rate * now.from - job.rate * job.start - job.drawn >= 0
  fact -1 - net:job.money >= 0
  change job.money: net:job.money
  becomes Job
  sets job.drawn: -net:job.money + job.drawn
```

The first payment can be at most 1,000 Usd. Notice how little `paced` promises on its own. It
lists the one action that can reduce the balance. Deleting the `require` would leave it true.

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
Job 429 bytes
line 2: fee 179_273, 543 bytes, cpu 0, mem 0
line 3: fee 204_380, 872 bytes, cpu 21_326_218, mem 46_063
line 4: fee 202_619, 872 bytes, cpu 9_570_248, mem 30_228  rejected by Job script
line 5: fee 204_380, 872 bytes, cpu 21_326_218, mem 46_063
total fee 588_033
```

## Time as a burden

A lot starts at a high price that falls until someone buys. The buyer would like the price to be as low as
possible:

```vow
# lot.vow
protocol Clearance

state Lot(seller: Party, high: Int, drop: Int, start: Time) staked by seller

buy by anyone, after start
  anywhere -> seller : high - drop * time since start ada, rounding for seller
  lot -> anywhere : rest

cancel by seller
  lot -> seller : rest

promise full: buy -> seller : high - drop * time since start ada
promise recovered: seller can cancel
```

`rounding for seller` is needed although nothing is divided. An interval is an uncertain amount too, and
someone has to gain the difference. Here it means the highest price at any moment of the interval:

```console
$ vow check lot.vow
full: proved for every `Lot` that passes its test
recovered: proved for every `Lot` that passes its test

$ vow rules lot.vow
Lot: buy
  no hints
  fact now.from - lot.start >= 0
  fact lot.high - lot.drop * now.from + lot.drop * lot.start >= 0
  fact paid:0:ada - lot.high + lot.drop * now.from - lot.drop * lot.start >= 0
  pays ada: paid:0:ada to lot.seller

Lot: cancel
  no hints
  fact approved by lot.seller
```

The second fact checks that the price at the **start** of the interval is nonnegative. Once even
that highest price is negative, the transaction fails. An interval can still straddle the zero
crossing. If you want a hard deadline or a floor, write it explicitly, as in
[the Dutch auction](../../protocols/dutch.vow).

How does the compiler find the highest price? It never searches for a maximum. It only accepts conditions
that change evenly with time, like a straight line. The extremes of a straight line over an interval are
always at its two ends, so checking the ends is enough:

- If the compiler can tell which end is worse, the script checks only that one. `drop` isn't
  negative in a lot that passes its test, so this price can only fall, and it is highest at the start.
- If it can't tell, the script checks both. With `high + rise * time since start - drop * time since start`,
  the worse end depends on which of `rise` and `drop` is larger.

When the time is multiplied by itself, the price follows a curve. A curve can have its highest point
between the two ends, where neither check would see it. The compiler doesn't look for that point, and
refuses every such formula, even one that only falls:

```diff
# wrong.vow, from lot.vow
 buy by anyone, after start
-  anywhere -> seller : high - drop * time since start ada, rounding for seller
+  anywhere -> seller : high - drop * time since start * time since start ada, rounding for seller
```

```console
$ vow check wrong.vow
wrong.vow:6:1: `buy` multiplies the time by itself. A script only checks the ends of the interval, and here the worst moment could be between them. Take the moment as a parameter, and say `before` or `after` it.
```

The error proposes a way out: let the buyer name one moment. The price is then an ordinary number, and any
formula works:

```
buy(moment: Time) by anyone, after moment
  require moment >= start
  anywhere -> seller : high - drop * (moment - start) * (moment - start) ada
```

The buyer would like a late moment, and `after moment` only allows one that has passed. The `require` matters too:
squaring makes a moment long before `start` as cheap as one long after it.

## Dividing by the time

`high / time since start` isn't a straight line, and at `start` it means nothing at all. Vow accepts it:

```vow
# decay.vow
protocol Clearance

state Lot(seller: Party, high: Int, start: Time) staked by seller

buy by anyone
  anywhere -> seller : high / time since start ada, rounding for seller
  lot -> anywhere : rest
```

```console
$ vow rules decay.vow
Lot: buy
  hints pay#0
  fact -1 + now.from - lot.start >= 0
  fact now.from * pay#0 - lot.start * pay#0 - lot.high >= 0
  fact -pay#0 + paid:0:ada >= 0
  fact pay#0 >= 0
  pays ada: paid:0:ada to lot.seller
```

The script never divides. It takes the price from the redeemer, as `pay#0`, and checks that
`price * time since start >= high`, which is a straight line again. That is only right for a divisor above
zero, so the first fact, which nobody wrote, says that `time since start` is at least 1. A divisor must be at least 1
at every moment of the interval, so no interval can contain the moment where the price is undefined:

```
# decay.journey
eve creates lot(eve, 5_000_000_000, 1000) holding 1 Violin as fiddle
rejected at 1000 to 1100: bob buy() on fiddle
at 1001 to 1100: bob buy() on fiddle
```

```console
$ vow play decay.vow decay.journey
Lot 206 bytes
line 2: fee 174_565, 436 bytes, cpu 0, mem 0
line 3: fee 187_507, 636 bytes, cpu 2_713_466, mem 14_825  rejected by Lot script
line 4: fee 188_957, 644 bytes, cpu 9_174_520, mem 25_783
total fee 363_522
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

The error gives the solution. Whoever acts proposes a moment, and `after` bounds it on one side:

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

let hour = 3_600_000
let day = 24 * hour

state Shelf(owner: Party, price: Money) staked by owner
state Rented(owner: Party, price: Money, until: Time) staked by owner

rent(start: Time) by anyone, before start
  anywhere -> owner : price
  shelf becomes rented(owner, price, start + day)

expire by anyone, after until
  rented becomes shelf(owner, price)

promise paid: rent -> owner : price
promise returned: anyone can expire
```

Vow has no units: a duration is a number of milliseconds. `let` gives it a name, and the script is the same as with the
number itself.

```console
$ vow check violin.vow
paid: proved
returned: proved for every `Rented` that passes its test
```

Both promises are proved. Can you make Eve wait a thousand years for the next rental?

```
# violin.journey
eve creates shelf(eve, 10 Usd) holding 1 Violin as fiddle
at 1000 to 2000: mallory rent(32_503_680_000_000) on fiddle as rental
rejected at 86_402_000 to 86_403_000: eve expire() on rental
```

```console
$ vow play violin.vow violin.journey
Shelf 429 bytes, Rented 429 bytes
line 2: fee 175_709, 462 bytes, cpu 0, mem 0
line 3: fee 205_056, 885 bytes, cpu 21_693_608, mem 47_411
line 4: fee 195_601, 715 bytes, cpu 8_014_946, mem 30_264  rejected by Rented script
  NEVER USED: Shelf expire
total fee 380_765
```

The `before start` condition prevents backdating. It still lets Mallory book the violin for the
year 3000 at the price of one day.
The token never left the contract. `returned` says someone can put it back on the shelf once
`until` arrives. It says nothing about how soon that is, or whether anyone will do it.

Decide how far ahead a customer may book. That has nothing to do with how long they rent. If they
always take the violin right away, an hour leaves enough time to submit the transaction. Try the same rental:

```diff
# bounded.vow, from violin.vow
-rent(start: Time) by anyone, before start
+rent(start: Time) by anyone, before start, after start - hour
```

```console
$ head -3 violin.journey > attempt.journey; vow play bounded.vow attempt.journey
Shelf 455 bytes, Rented 455 bytes
line 2: fee 175_709, 462 bytes, cpu 0, mem 0
line 3: fee 204_005, 891 bytes, cpu 8_805_911, mem 33_963  UNEXPECTED: rejected by Shelf script
  NEVER USED: Shelf rent
  NEVER USED: Shelf expire
total fee 379_714
```

This time you *want* the `UNEXPECTED` rejection. The same journey still expects the old rental to
succeed. With the new rule, `start` is at most one hour after the lower bound. Add the rental day,
and anyone can call `expire` 25 hours after that bound at the latest. A longer window would let customers
book in advance, but the violin would be off the shelf while it waits for them.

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

Read `where` as a condition on every version of the job. See what each part buys you.

- `before end` closes the draw window as dismissal opens. The bound on `drawn` rules out an
  overdrawn job at creation and prevents a negative final payment. Removing just the deadline
  still leaves that cap, but lets a draw compete with dismissal.
- `by anyone`. The worker can't draw after the end. If only the boss could `dismiss`, they could keep the
  last wages waiting forever.
- `job.money >= ...`. The boss could promise wages and not lock them. `where` holds as long as the state
  exists: actions must preserve it, and a wallet can test it before the work starts (chapter 7).

Remove the funding and accounting conditions together and check `free` again.

```diff
# wrong.vow, from notice.vow
 state Job(worker: Party, boss: Party, money: Asset, rate: Int, start: Time, drawn: Int, end: Time)
-  holds money, staked by boss,
-    where drawn <= rate * (end - start), job.money >= rate * (end - start) - drawn
+  holds money, staked by boss

-draw(n) by worker, before end
+draw(n) by worker
```

```console
$ vow check wrong.vow | grep free
free: NOT PROVED for dismiss, for example with job.end = 0, job.rate = 0, job.start = 0, job.drawn = 1, a transaction valid from 0 to 1.
```

</details>

Next: [Shares of a pool](05-claims.md)
