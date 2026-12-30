# 7. What "proved" means

For six chapters `vow check` has answered `proved`, and you have taken its word for it. Now a friend wants to
put their savings in one of these contracts, and asks you: "It says `proved`, so I can't lose anything, right?"

The honest answer is "almost". A proof is much stronger than any number of tests, but it only answers the
question that was asked, using what the compiler knows. To see what this means in practice, we'll first do a
small proof by hand. Then we'll meet a true promise that can't be proved, a worker who doesn't get paid although
the promise about her wage is proved, and a thief who breaks no promise at all.

## A proof by hand

Go back to `pile.vow` from chapter 3. Alice's order holds the Gold that she sells, and also the Usd that people
have paid so far. She was promised that nobody else can make her order worth less:

```
promise fair: only cancel lowers (order.give * price).amount + order.price.asset
```

Let's try it on one trade. Alice puts 1,000 Gold in the order, at 3/2 Usd each, so the order is worth 1,500 Usd
to her. Bob takes 201 Gold. That costs 301.5 Usd, which is rounded up to 302. What is left is 799 Gold, worth
1,198.5 Usd, and the 302 Usd that Bob paid. Together that makes 1,500.5 Usd. Alice didn't lose anything.

But this was one trade. What if Bob takes 202 Gold? What if the price is 7/5, or if forty people buy in the same
transaction? You could write journeys for the rest of your life without trying everything.

So let's use letters instead of numbers. Say that `g` Gold leaves the order, `u` Usd comes in, and the price is
`p/q`. The order loses Gold worth `g * p/q`, and gains `u`. Alice is fine if what comes in is worth at least as
much as what leaves:

    u  >=  g * p/q

The chain has no fractions, so multiply both sides by `q`:

    u * q  >=  g * p

This is what we would like to be true. Now look at what the script checks:

```console
$ vow rules pile.vow | grep price.num
  fact net:order.price.asset * order.price.den + net:order.give * order.price.num >= 0
```

`net:` means "how much this changes". The Usd in the order changes by `u`, and the Gold by `-g`, because it
leaves. The price `p/q` is stored as `num` and `den`. Put our letters in, and the line says
`u * q - g * p >= 0`. That is exactly what we wanted.

And that is a proof. The script refuses every transaction for which this line is false, so none of the
transactions that it accepts can make the order worth less. We never said how much Gold was taken, at what price
or by how many people, so it is true for all amounts, all prices and any number of people.

This is what `proved` tells you: **no transaction that the scripts accept can break the promise.** For a promise
with `can`, such as `maker can cancel`, it is the other way around: whenever its time window is open, the
scripts do accept that person's transaction. The first kind protects you from thieves. The second protects you
from being stuck.

We did skip over one detail. Multiplying both sides by `q` only works if `q` is above zero. Who says that it is?
Keep this question in mind.

## What the compiler knows

The compiler works as we just did. It starts from a list of facts, each saying that some quantity is not
negative, and tries to reach the promise by multiplying these facts and adding them up. For Alice's order, one
fact was enough. Other proofs combine several.

The facts come from three places only:

- what the script checks, as listed by `vow rules`,
- what the state says about itself, for example that a price has a divisor above zero,
- what is true of everything on the chain, such as that no UTxO holds a negative amount.

If you know something that isn't on this list, the compiler doesn't. And it may fail to put together facts that
it does have. Here is a sale with a strange price, and a promise that asks for a little less than the price:

```vow
# square.vow
protocol Square

state Sale(seller: Party, x: Int, y: Int) staked by seller

buy by anyone
  anywhere -> seller : x * x + y * y ada
  sale -> anywhere : rest

promise paid: buy -> seller : 2 * x * y ada
```

```console
$ vow check square.vow
paid: NOT PROVED for buy. I found no transaction that breaks it, so it may still be true.
```

It is true. The difference between the two amounts is `(x - y) * (x - y)`, and a square is never negative. You
see that at once if you remember it from school. The compiler doesn't know this trick, so it tells you the only
thing that it can: it found no proof, and no example against it either. So `NOT PROVED` can mean "this is
false", but also "I don't know".

> **Decision: a small prover of our own.** The usual choice is an existing solver, SAT or SMT. But contracts
> mostly multiply unknown numbers, for prices, shares and rounding, and that is where these tools struggle. A
> SAT solver works on single bits, and is already lost when it has to multiply two unknown numbers of 64 bits.
> The integers of a Cardano script have no size limit at all. So Vow's prover knows how to multiply and add
> inequalities, and very little else. The price is what you just saw: some true promises stay unproved.

> **Inside the compiler.** Finding a proof is hard, and checking one is easy. So they are done by two separate
> pieces of code. The search takes about 100 lines of guesses about what to try next, and it could have bugs.
> But every proof that it finds goes to [a checker of about 40 lines](../../src/Proof.roc), which does the
> multiplications again and refuses the proof if they don't work out. A bug in the search can make you miss a
> proof. It can't give you a false one.

## Does the compiler know what you know?

Here is a more common case. This pool never earns anything. You put in some Gold, you get as many shares, and
each share gives you back one Gold:

```vow
# plain.vow
protocol Plain(asset: Asset)

state Pool holds asset
claim share of Pool as "PLAIN"

open(n) by anyone
  anywhere -> new pool : n asset
  pool -> anywhere : n share

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s asset

promise backed: keeps pool.asset >= share.supply
promise exit: anyone can redeem(s)
```

`keeps` is new. It promises that something is true when the state is created, and stays true for as long as the
state exists. So `backed` says that there is always enough Gold for all the shares. In that case everyone can
get their Gold back, which is what `exit` says. Both should be easy:

```console
$ vow check plain.vow
backed: proved
exit: NOT PROVED for redeem, for example with share.supply = 2, redeem.s = 1, pool.asset = 0, a transaction valid from 0 to 1.
```

Read the example as a story. Two shares are out, and the pool is empty. Someone returns a share, and there is no
Gold to give them.

But this can't happen! The compiler has just proved it, one line above. The trouble is that it proves each
promise separately, and never uses one to prove another. To prove `exit`, it looks at what the state says about
itself, and `state Pool holds asset` doesn't say how much. So it has to consider every pool that you can
imagine, including this one, which no transaction could ever lead to.

You know something that the compiler doesn't. Tell it, by adding a `where` to the state:

```diff
# sound.vow, from plain.vow
-state Pool holds asset
+state Pool holds asset, where pool.asset >= share.supply
```

```console
$ vow check sound.vow
backed: proved
exit: proved
```

Now the pool itself says that it has enough Gold, and every proof can use that. In return, every action has to
keep it true. Here the compiler can prove that `redeem` does, because it takes one Gold and one share at a time,
so the script stays the same. Where the compiler can't prove it, the script checks it. For example, if you added
an action that lets a manager take Gold out, the script would refuse to let them take too much.

`keeps` and `where` look alike, but they are for different readers:

- A **promise** with `keeps` is for the people who use the contract. It tells them what they can rely on. It
  changes nothing in the script, and it doesn't help to prove anything else.
- A **`where`** is for the compiler. It is part of what the state *is*, so all proofs rely on it and all actions
  have to respect it.

> **Decision: promises never change a script.** If promises could add checks, you couldn't tell a contract that
> is right from one that was repaired by its promises. And if you deleted a promise, you would get a different
> script, at a different address.

## Has anyone checked the state?

In the proof of `exit`, we relied on the `where` of the pool. That is fine, because the pool issues shares. Its
minting policy ran when the pool was created, and refused to mint them unless the `where` was true.

Most states don't issue anything. Then no script runs when someone creates one, as we saw in chapter 1. So who
checks those?

Take a boss who hires Alice for a fixed wage. She doesn't want to work first and hope for the best, so the boss
locks the money before she starts, and anyone can pay her at the end:

```vow
# wages.vow
protocol Wages

state Job(worker: Party, boss: Party, money: Asset, wage: Int, end: Time)
  holds money, staked by boss

pay by anyone, after end
  job -> worker : wage money
  job -> boss : rest

promise paid: pay -> worker : wage money
promise free: anyone can pay
```

```console
$ vow check wages.vow
paid: proved
free: NOT PROVED for pay, for example with job.end = 0, job.wage = 1, job.money = 0, a transaction valid from 0 to 1.
```

Again, ask whether the example can happen. The wage is 1, and there is no money in the job. This time, yes!
Nothing stops the boss from promising 1,000 Usd and locking only 10:

```
# wages.journey
boss creates job(alice, boss, Usd, 1_000, 5000) holding 10 Usd as job
rejected at 5000 to 5100: alice pay() on job
```

```console
$ vow play wages.vow wages.journey
Job 324 bytes
line 2: fee 179_185, 541 bytes, cpu 0, mem 0
line 3: fee 198_289, 785 bytes, cpu 19_229_181, mem 36_768  rejected by the ledger (invalid output), Job script
  NEVER USED: Job pay
total fee 179_185
```

Alice has done the work, and nobody can pay her. Yet look at `paid`: it is proved, and it is even true. Every
`pay` gives her the full wage. There just can't be one. This is why a payment promise should come with a `can`
promise, like `free`.

As before, we can say in the state what we expect from it:

```diff
# funded.vow, from wages.vow
 state Job(worker: Party, boss: Party, money: Asset, wage: Int, end: Time)
-  holds money, staked by boss
+  holds money, staked by boss, where job.money >= wage
```

```console
$ vow check funded.vow
paid: proved
free: proved for every well-formed `Job`
```

The answer isn't just `proved`, because the boss can still do the same thing. No script runs when they create
the job, so no script can refuse it, whatever we write in the contract. All that the compiler can say is this:
*if* the job is what the `where` says, then anyone can pay Alice.

We call such a state **well-formed**: what it contains makes sense. Its `where` is true, its numbers are not
negative, nothing is divided by zero, and the people it names can be paid or can approve.

Alice doesn't have to check this by hand. The compiler writes a small program that looks at a state and says
whether it is well-formed. You find it next to the scripts in the output of `vow build`. Her wallet runs it
before she starts to work. It runs on her computer and not on the chain, so it costs nothing. `vow play` runs it
too, on every state that a journey creates:

```
# funded.journey
rejected: boss creates job(alice, boss, Usd, 1_000, 5000) holding 10 Usd as trap
boss creates job(alice, boss, Usd, 1_000, 5000) holding 1_000 Usd as job
at 5000 to 5100: alice pay() on job
```

```console
$ vow play funded.vow funded.journey
Job 324 bytes
line 2: fee 179_185, 541 bytes, cpu 0, mem 0  rejected: Job is not well-formed
line 3: fee 179_273, 543 bytes, cpu 0, mem 0
line 4: fee 196_504, 745 bytes, cpu 18_829_180, mem 36_824
total fee 375_777
```

Be careful when you read `rejected` on line 2. On the real chain, that job would exist. What saves Alice is that
her wallet tells her not to work for it. **A wallet that skips this check gives up the guarantee.**

Now we can answer the question from the beginning: who says that `q` is above zero? Nobody does. Mallory can
create an order with a price of 3/0. That is why the compiler said `fair: proved for every well-formed Order` in
chapter 3, and not just `proved`.

And don't read too much into the word. A job that pays 1 Usd for a year of work is well-formed too. The check
says that the state makes sense, not that it is a good deal.

> **Decision: say it when a promise needs this check.** Vow could make every state safe to use by giving each
> one a token, since a minting policy would then check it when it is created. But then every order on an
> exchange would pay for running that script. So Vow leaves the check to wallets, where it is free, and says so
> in the verdict. The [decisions](../decisions.md#what-no-script-makes-may-not-be-well-formed) have the details.
> When a state does have a claim, like the pool, the check is done on chain. What is left for the wallet is to
> make sure that it looks at the real pool, by its shares as in chapter 5, and not only by its address.

## Does the promise say what you mean?

In chapter 2, Alice let an agent, Mallory, raise the price of her painting. Mallory "raised" it from 50 ada to
the same number of Junk, a worthless token that she had made herself, and paid with that. We caught this with a
promise, `sole`.

Another author writes the same shop, with the same mistake. But they store the price in two fields, `money` for
the asset and `price` for the number:

```vow
# raise.vow
protocol Shop

state Sale(seller: Party, agent: Owner, money: Asset, price: Int) staked by seller

buy by anyone
  anywhere -> seller : price money
  sale -> anywhere : rest

raise(n, to: Asset) by agent
  require n >= price
  sale becomes sale(money: to, price: n)

promise paid: buy -> seller : price money
promise sole: only buy lowers sale.price
```

```console
$ vow check raise.vow
paid: proved
sole: proved
```

This time `sole` is proved as well. Is the painting safe?

```
# raise.journey
alice creates sale(alice, mallory, Usd, 50) holding 1 Monet as monet
mallory raise(50, Junk) on monet
mallory buy() on monet
```

```console
$ vow play raise.vow raise.journey
Sale 436 bytes
line 2: fee 177_117, 494 bytes, cpu 0, mem 0
line 3: fee 199_728, 778 bytes, cpu 17_287_466, mem 40_345
line 4: fee 192_891, 666 bytes, cpu 7_928_287, mem 18_956
total fee 569_736
```

No. Mallory did it again, and all scripts accepted. Both proofs are correct, too. `sole` says that `sale.price`
never goes down, and it went from 50 to 50. What Alice meant is that nobody can make the painting cheaper. But
that `price` counts `money` is only clear to you and me. To the compiler, `price` is a number, and `money` is
something else that the sale stores.

In chapter 2, the price was a `Money`. This type says that the number and the asset belong together, so the
compiler could see that Mallory had replaced ada by Junk. **When a number counts something, use the type that
says what it counts.**

No tool can find this kind of mistake for you. The compiler compares the contract with your promise. Only you
can compare your promise with what you wanted. So read each promise again as if you were the thief, and ask:
what could I still do without breaking it?

## What no proof covers

Some things are out of reach for any contract, in any language:

- A token can lose its value, and its issuer may be able to freeze it.
- An oracle can lie.
- Someone else can spend the state just before you do, and then your transaction fails.
- A state with a list can grow until it doesn't fit in a transaction.
- Your transaction may use another contract too, and that one can be broken.

If your protocol depends on something like this, say so with `assumes`, for example
`promise honest: assumes "the oracle is honest"`. The compiler doesn't check it, and can't. It answers `assumed`, and `vow build` lists
it with the other promises, so that people know what they rely on.

There is one more thing, and this one is about Vow itself. The proofs are about the rules that you see with
`vow rules`. Each time you compile, Vow checks that the script does the same as these rules. That the rules mean
the same as your source is only tested. Chapter 13 explains both.

## What to tell your friend

| `vow check` says | What it means | What to do |
| --- | --- | --- |
| `proved` | No transaction can break the promise. With `can`: nothing in the scripts stops that person | Check that the promise says what you mean |
| `proved for every well-formed Job` | The same, for states that make sense | Use a wallet that checks this first |
| `NOT PROVED`, with a `vow counterexample` command | The compiler built a transaction that breaks the promise, and the script accepted it | Correct the contract, or the promise if it asks for too much |
| `NOT PROVED`, with only an example | With these numbers, what the compiler knows is not enough | If it can really happen, correct the contract. If not, say why in a `where` |
| `NOT PROVED`, without an example | There may be a reason in the message. If not, the compiler doesn't know | Don't rely on it, even if it may be true |
| `assumed` | Nobody checked it | Decide whether you believe it |

In the third case, look at the state that the transaction starts from. The script accepts the transaction, but
like the empty pool above, that state may be one that can't exist. A `where` is the solution there too.

So you can tell your friend: "Nobody can break these promises, whatever they send to the chain. Here is what the
promises say, here is what your wallet has to check before you put money in, and here is what we have to
believe." That is much more than most contracts can offer, and it isn't the same as "you can't lose anything".

## Try it

`raise.vow` has another problem. Mallory can raise the price so high that nobody will ever buy the painting.
Which promise would have warned Alice? Write it, and change the contract so that it is proved.

<details>
<summary>Answer</summary>

If nobody buys, Alice wants her painting back, and `raise.vow` has no action for that. The painting would be
stuck. So she needs a `can` promise, and a `cancel` to make it true:

```diff
# back.vow, from raise.vow
+cancel by seller
+  sale -> seller : rest

+promise recovered: seller can cancel
```

```console
$ vow check back.vow
paid: proved
sole: NOT PROVED for cancel, for example with sale.price = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
recovered: proved for every well-formed `Sale`
```

`recovered` is proved. But why does `sole` fail now? A sale that has ended doesn't exist any more, and for a
promise, all its fields then count as zero. So when Alice cancels, the price goes from 1 to 0, and `sole` only
allows `buy` to lower it. Nothing is wrong with the contract. The promise has to name every action that ends the
sale, so write `only buy, cancel lower sale.price`, as we did in chapter 2.

Here is a habit worth keeping: for each person who has something in a state, write a `can` promise that says how
they get it out. If you can't write it, you have found a way to get stuck.

</details>

Next: [A state that becomes another](08-becoming.md)
