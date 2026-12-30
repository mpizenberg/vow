# 4. Time is an interval

Alice has a generous boss, who pays her 2 Usd for each millisecond of work. She started at time 1000, and now she
wants to take out what she has earned. She builds a transaction that is valid from 1500 to 1600. How much can she
take?

If it is 1500 now, she has earned 1,000 Usd. If it is 1600, it is 1,200. Which one is it? The script can't know. On
Cardano, a script never learns what time it is. All that it sees is the validity interval: "somewhere between 1500
and 1600". And Alice chose that interval herself. If the script always believed the end, she could write 1500 to
9000 and be paid for work that she hasn't done.

So each time a contract uses the time, there is a doubt, and someone has to bear it. In this chapter, we'll see how
Vow decides who that is. Then we'll meet a contract whose promises are all proved, while its owner loses her violin
for a thousand years.

## When a long time is good for you

Here is Alice's contract with her boss:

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

`drawn` is what Alice has taken so far. Each time, the new total can't be more than her rate multiplied by
`time since start`, which is the time that has passed since she started. So which end of the interval does that use?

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

Look at the second fact. It contains `now.from`, the start of the interval. So for this script, the time is always
the earliest possible one. Alice gets 1,000 Usd, and she has no reason to lie about the interval, since a later end
gives her nothing.

You didn't have to say so. For Alice, a long time is an advantage, because she earns more. The rule in Vow is that
**the doubt always counts against whoever submits the transaction**, so they get the shortest time.

Let's try it. The numbers in the first line are the rate, the start, and the 0 Usd that she has drawn:

```
# salary.journey
boss creates job(alice, boss, Usd, 2, 1000, 0) holding 10_000 Usd as job
at 1500 to 1600: alice draw(1_000) on job
rejected at 1700 to 1800: alice draw(500) on job
at 1700 to 1800: alice draw(400) on job
```

```console
$ vow play salary.vow salary.journey
Job 429 bytes
line 2: fee 179_273, 543 bytes, cpu 0, mem 0
line 3: fee 204_380, 872 bytes, cpu 21_324_261, mem 46_063
line 4: fee 202_619, 872 bytes, cpu 9_570_248, mem 30_228  rejected by Job script
line 5: fee 204_380, 872 bytes, cpu 21_326_218, mem 46_063
total fee 588_033
```

At 1700 she has earned 1,400 Usd in total. She has already taken 1,000, so she can take 400 more, but not 500.

By the way, how much does the promise `paced` tell the boss? Not much. It says that money only leaves through
`draw`. It doesn't say how fast. If you deleted the line with `require`, `paced` would still be true, and Alice
could take everything on the first day. A promise says what it says, and nothing more. We'll come back to this at
the end of the chapter.

## When a long time is bad for you

Now the opposite case. A shop sells what is left of its stock. Each lot starts at a high price, which falls until
someone buys:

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

Say that a lot starts at 5,000 at time 1000, and gets cheaper by 2 for each millisecond. Bob's transaction is valid
from 1500 to 1600. During this time, the price falls from 4,000 to 3,800. Bob would like to pay 3,800, of course.
But the doubt counts against him, so he pays 4,000.

Again, the script uses the start of the interval:

```console
$ vow check lot.vow
full: proved for every well-formed `Lot`
recovered: proved for every well-formed `Lot`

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

The third fact is about the price that Bob pays: `high - drop * (now.from - start)`. And the promise says that the
seller gets the full price at every moment of the interval, so also at the most expensive one.

Why did we have to write `rounding for seller`, when nothing is divided? Because an interval doesn't give one
amount, but a range of them. As in chapter 3, someone gains the difference, and Vow wants you to say who.

The second fact is there because a price can't be negative. If nobody buys for a very long time, the formula falls
below zero, and then the lot can't be bought any more. Only the seller can still take it back. If you don't want
that, give the price a lowest value, as [the Dutch auction](../../protocols/dutch.vow) does.

Let's put the two cases side by side. For a deadline such as 5000, the same idea gives this:

| Validity interval | `before 5000` | `after 5000` |
| --- | --- | --- |
| 4900 to 5000 | yes | no |
| 4900 to 5100 | no | no |
| 5000 to 5100 | no | yes |

The interesting row is the middle one. That transaction may be before or after 5000, so it counts as neither. This
is useful. If one action is allowed `before` a deadline, and another one `after` it, no transaction can ever do
both. The options in chapter 8 depend on this.

## When the price follows a curve

How does the compiler know at which moment the price is highest? It doesn't search for it. As long as the price
changes evenly, it is a straight line, and a straight line is always highest at one of its two ends. So it is enough
to look at the ends:

- If the compiler can tell which end is worse, the script checks only that one. Here `drop` can't be negative, so
  the price can only fall, and the start is the most expensive moment.
- If it can't tell, the script checks both ends. For example, with a `rise` and a `drop` in the same formula, it
  depends on which one is larger.

But suppose that the shop wants its price to fall slowly at first, and faster later. That is easy to write, with the
time multiplied by itself:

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

This is a curve, and a curve can have its highest point somewhere in the middle, where neither check would see it.
This one doesn't, since it only falls. But the compiler doesn't look closer, and refuses all of them.

The error suggests a way out: let the buyer name one moment. Then the price is an ordinary number, and any formula
works:

```
buy(moment: Time) by anyone, after moment
  require moment >= start
  anywhere -> seller : high - drop * (moment - start) * (moment - start) ada
```

Bob would like to name a late moment, because the price is lower then. But `after moment` only accepts a moment that
has already passed, so he can't name one in the future. And what if he goes the other way, and names a moment long
before `start`? When you square a negative number you get a positive one, so the price would be low there too. That
is why we need the `require`.

## Dividing by the time

What about a price that is divided by the time? This one starts very high, and is halved each time the waiting time
doubles:

```vow
# decay.vow
protocol Clearance

state Lot(seller: Party, high: Int, start: Time) staked by seller

buy by anyone
  anywhere -> seller : high / time since start ada, rounding for seller
  lot -> anywhere : rest
```

That isn't a straight line either. And right at the start, it divides by zero. Yet Vow accepts it:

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

This is the trick from chapter 3 again. The script doesn't divide. Bob tells it the price, which is called `pay#0`
here, and it checks that the price multiplied by the time is at least `high`. That is a straight line. This time
there is a hint, because the script can't see this number by itself. But Bob can't gain anything by lying about it,
because it is checked right away.

Multiplying like this only works if the time is above zero. So the compiler has added a condition that nobody wrote,
and you see it in the first fact: at least one millisecond has to have passed.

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

Back to Alice's salary. Her boss wants to restart the clock, so the new start has to be "now":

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

There is no "now" that a script could store. It only knows an interval. So whoever acts has to propose a moment, and
the script can check on which side of it the interval lies:

```
restart(moment: Time) by boss, after moment
  job becomes job(start: moment)
```

> **Decision: no current time, at all.** We could have added a word `now`, which would mean the start of the
> interval. It would be shorter, and wrong half of the time, as you have seen with the two contracts above. Worse,
> it would always *look* right. Without it, you have to think about which side is checked. And you should, as Eve is
> about to find out.

## Everything is proved, and the violin is gone

Eve rents out a violin by the day. While it isn't rented, it is on the shelf. The renter pays, and chooses when the
rental starts. A day later, anyone can put the violin back:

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

There are two new things here. `let` gives a name to a number, so that you can write `day` instead of a long row of
digits. And this contract has two kinds of state. `shelf becomes rented(...)` turns one into the other, with new
fields, and what it held goes along. Chapter 8 says more about this.

```console
$ vow check violin.vow
paid: proved
returned: proved for every well-formed `Rented`
```

Eve is paid for each rental, and she can always get her violin back after it. Both are proved. Still, can you make
her wait a thousand years?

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

Mallory paid for one day. But she chose to start in the year 3000. After a day, Eve tries to take her violin back,
and the script refuses, because the rental hasn't even begun.

`before start` prevents a rental that begins in the past. Nobody thought about the other side. And the promise
`returned` is still true! It says that anyone can put the violin back once `until` has come. It doesn't say when
that will be.

So Eve has to decide how early someone can book. If people take the violin right away, an hour is enough to send the
transaction. So `start` must be at most one hour from now, or in other words, now must be `after start - hour`:

```diff
# bounded.vow, from violin.vow
-rent(start: Time) by anyone, before start
+rent(start: Time) by anyone, before start, after start - hour
```

Mallory tries again. The first command copies only her part of the journey:

```console
$ head -3 violin.journey > attempt.journey; vow play bounded.vow attempt.journey
Shelf 455 bytes, Rented 455 bytes
line 2: fee 175_709, 462 bytes, cpu 0, mem 0
line 3: fee 204_005, 891 bytes, cpu 8_805_911, mem 33_963  UNEXPECTED: rejected by Shelf script
  NEVER USED: Shelf rent
  NEVER USED: Shelf expire
total fee 379_714
```

`UNEXPECTED` is what we want this time. The journey still says that the rental works, and the new script refuses it.
Now Eve can have her violin back at most 25 hours after someone rents it: one hour until the start, and one day for
the rental.

This is the habit to take from this chapter: **when someone chooses a time, limit it on both sides.** The compiler
doesn't tell you if you forget one, because it can't know how long is too long.

## Try it

In `salary.vow`, the boss can never get anything back. Give the job an end date. After that date, the worker gets
what they have earned and not drawn yet, and the boss gets the rest. Who should be able to do this? Write a promise
for the worker.

<details>
<summary>One answer</summary>

```vow
# notice.vow
protocol Salary

state Job(worker: Party, boss: Party, money: Asset, rate: Int, start: Time, drawn: Int, end: Time)
  holds money, staked by boss

draw(n) by worker, before end
  require drawn + n <= rate * time since start
  job -> worker : n money
  job becomes job(drawn: drawn + n)

dismiss by anyone, after end
  job -> worker : rate * (end - start) - drawn money
  job -> boss : rest

promise earned: dismiss -> worker : rate * (end - start) - drawn money
promise sole: only draw, dismiss lower job.money
```

```console
$ vow check notice.vow
earned: proved
sole: proved
```

Two choices in this contract are easy to miss:

- `draw` is only allowed `before end`. Without this, Alice could draw money for the time after her job has ended.
- `dismiss` is `by anyone`. If only the boss could do it, they could wait forever, and Alice would never see her
  last wages. She can't draw them herself any more, because the end has passed.

So Alice gets every Usd that she has earned. Or does she? Say that her job ends, and she wants to be sure that
someone can really `dismiss`. Add one more promise:

```vow
# notice.vow, continued
promise free: anyone can dismiss
```

```console
$ vow check notice.vow | grep free
free: NOT PROVED for dismiss, for example with job.end = 0, job.rate = 0, job.start = 0, job.drawn = 1, a transaction valid from 0 to 1.
```

Read it as a story. The job is over, and it pays nothing for each millisecond. But according to `drawn`, the worker
has already taken 1 Usd. So the contract owes them -1 Usd, which nobody can pay.

You will say that this can't happen, because Alice can't draw what she hasn't earned. But here is something that
can: the boss creates a job that promises 10,000 Usd, and puts 10 in it. No script runs then, as we saw in chapter
1. When the job ends, there isn't enough money to pay her, so nobody can `dismiss`, and she gets nothing.

The contract needs a way to say what a job has to look like. That is one of the subjects of chapter 7, where Alice
looks for work again.

</details>

Next: [Shares of a pool](05-claims.md)
