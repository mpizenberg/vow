# 2. Paying someone

Alice sells a painting for 50 ada. She doesn't want to be awake when a buyer comes, so she locks it in a contract:
whoever pays her gets the painting.

In chapter 1, the script didn't care where the ada went. Now it has to, because the buyer builds the transaction,
and Alice isn't there to look at it. If the script forgets to check something, she wakes up without the painting and
without the 50 ada. We'll look at three ways in which that could happen. The last one gets through although
everything is proved.

```vow
# shop.vow
protocol Shop

state Sale(seller: Party, price: Money) staked by seller

buy by anyone
  anywhere -> seller : price
  sale -> anywhere : rest

cancel by seller
  sale -> seller : rest
```

`buy` has two flows. The price goes from anywhere to the seller. The script doesn't care who pays, but it checks
that she gets it. And what is in the sale goes anywhere, which means that the buyer decides. If nobody wants the
painting, Alice can `cancel` and take it back.

There are three new words in the line of the state:

- `Party` is an address. In chapter 1, Bob was an `Owner`: he could approve, and that was enough. Alice also has to
  be *paid*, so we need to know at which address.
- `Money` is an amount of some asset, for example `50 Usd`. The number and the asset stay together. This will matter
  at the end of the chapter.
- `staked by seller` keeps Alice's staking credential in the address of the UTxO. So any ada that she puts in still
  counts for her stake pool and her vote while the painting is for sale. Nobody else can change that. Chapter 10
  comes back to it.

## Two paintings for the price of one

Alice sells two paintings, for 50 ada each. Bob wants both, and buys them in one transaction:

```
# shop.journey
alice creates sale(alice, 50_000_000 ada) holding 1 Monet as monet
alice creates sale(alice, 50_000_000 ada) holding 1 Degas as degas
bob buy() on monet, bob buy() on degas
```

You may already see the danger. The script runs twice, once for each painting, and both runs look at the same
transaction. The first one asks: "Is there an output that pays Alice 50 ada?" There is. The second one asks the same
question, and finds the same output. Both are happy, and Bob has two paintings for 50 ada. This is called *double
satisfaction*, and it is the best known mistake in Cardano contracts.

Vow prevents it by marking each payment. The datum of the output that pays Alice says which UTxO it is for. An
output marked for the Monet can't pay for the Degas, so Bob needs two outputs. You don't have to think about it,
because every payment is checked like this.

```console
$ vow play shop.vow shop.journey
Sale 221 bytes
line 2: fee 174_301, 430 bytes, cpu 0, mem 0
line 3: fee 174_301, 430 bytes, cpu 0, mem 0
line 4: fee 198_333, 830 bytes, cpu 14_720_067, mem 35_624
  NEVER USED: Sale cancel
total fee 546_935
```

Below the last transaction, `NEVER USED` tells you that no line of the journey tried to `cancel`. This isn't a
mistake in the contract. It is a reminder that this part of the script hasn't been tested.

The mark protects Alice from Vow contracts. But what if Bob's transaction also uses some other contract, written by
someone else, that isn't as careful? That contract may look for an output that pays Alice 50 ada, and find ours. It
would count our payment as its own, and Alice would lose what the *other* contract owes her. Our script can't
prevent this, because it has no say in what other scripts accept. All that the compiler can do is to say so.
`vow build` lists what a contract has to assume:

```console
$ vow build shop.vow | grep -A 4 assumptions
  "assumptions": [
    "Another contract in the same transaction may count a payment of this protocol as its own",
    "The issuers of the assets don't freeze or seize them",
    "Anyone can lock assets in a new `Sale` with any fields, so whoever uses one checks first that it is well-formed"
  ]
```

> **Decision: payments go straight to people.** We could have avoided this risk. If each payment stayed in a
> contract until Alice collects it, no careless contract could mistake it for its own. But collecting takes one more
> transaction, which costs at least 155,381 lovelace, and checking a direct payment costs a few thousand. We chose
> the cheap way, which is also what people expect, and pay for it with this assumption.

> **Inside the compiler.** Alice must get *at least* 50 ada, and not exactly 50. The exact check would cost the
> same, but it would refuse honest transactions. For example, an output that pays in Usd also needs some ada,
> because the ledger asks for it. And the script compares the whole address at once. This is cheaper than comparing
> its parts, and it can't forget the staking part, which contracts written by hand sometimes do.

## Changing the price

Nobody buys, so Alice wants to lower her price. She could cancel and create a new sale, but it is easier to change
the one that she has. That is what `becomes` does:

```vow
# shop.vow, continued
reprice(to: Money) by seller
  sale becomes sale(price: to)
```

Everything that you don't mention stays as it was: the seller, and the painting. An action can take parameters,
which are chosen by whoever uses it. Here Alice chooses `to`.

Why isn't it called `price`, like the field? Try it:

```diff
# wrong.vow, from shop.vow
-reprice(to: Money) by seller
-  sale becomes sale(price: to)
+reprice(price: Money) by seller
+  sale becomes sale(price: price)
```

```console
$ vow check wrong.vow
wrong.vow:14:9: `price` is already a field of `sale`. Choose another name.
```

> **Decision: a name means one thing.** In most languages, the inner `price` would hide the outer one, and Vow used
> to do the same. Then someone who was asked to attack Vow wrote `require price >= order.price` in an action on an
> `order`. It looks like a check on the buyer's price. But the buyer's parameter was also called `price`, and it hid
> the one of the order, so the script compared the buyer's number with itself, and stopped nobody. Now you have to
> find a second name from time to time, and this mistake can't happen.

What does the script check when Alice changes the price?

```console
$ vow rules shop.vow
Sale: buy
  no hints
  fact -sale.price.amount + paid:0:sale.price.asset >= 0
  pays sale.price.asset: paid:0:sale.price.asset to sale.seller

Sale: cancel / reprice
  no hints
  fact approved by sale.seller
```

Look at the second rule. `cancel` and `reprice` have become one, and the only thing that it checks is Alice's
approval. It doesn't even check that the new sale is well made! Has the compiler forgotten something? No. With her
approval, Alice could take the painting out and start again with any price. So a check of the new price would
protect nobody, and she would pay for it in each transaction.

## What Alice wants to know

The buyer sees the painting before paying. Alice, on the other hand, has to trust the contract while she sleeps. So
the promises are for her. She wants to be paid if someone buys, and to get her painting back if nobody does:

```vow
# shop.vow, continued
promise paid: buy -> seller : price
promise recovered: seller can cancel
```

`paid` looks like a flow, but it starts with an *action*: each time someone uses `buy`, the seller gets at least the
price.

```console
$ vow check shop.vow
paid: proved
recovered: proved for every well-formed `Sale`
```

Both are proved, and this shop is safe. But these promises have a second purpose. One day somebody is going to
change the contract, and run `vow check` again. If their version has a mistake, will the promises notice?

Let's find out. Alice travels a lot, and would like someone to follow the market for her. So the next version has an
agent, who can raise the price while she is away. Of course, the agent must never lower it:

```vow
# agent.vow
protocol Shop

state Sale(seller: Party, agent: Owner, price: Money) staked by seller

buy by anyone
  anywhere -> seller : price
  sale -> anywhere : rest

cancel by seller
  sale -> seller : rest

reprice(to: Money) by seller
  sale becomes sale(price: to)

raise(to: Money) by agent
  require to.amount >= price.amount
  sale becomes sale(price: to)

promise paid: buy -> seller : price
promise recovered: seller can cancel
```

The agent only approves and never gets paid by the contract, so an `Owner` is enough. `require` is a condition that
the script checks. Here, the new amount can't be lower than the old one.

```console
$ vow check agent.vow
paid: proved
recovered: proved for every well-formed `Sale`
```

Everything is still proved, and the script does refuse a lower amount. Yet Mallory, who is Alice's agent, can get
the painting for almost nothing. **Can you see how?** Take a minute before you open the answer.

<details>
<summary>Answer</summary>

A `Money` is a number *and* an asset, and `raise` only compares the numbers. So Mallory creates a worthless token of
her own, which she calls Junk. She "raises" the price from 50 ada to the same number of Junk. Then she buys the
painting, and pays with her Junk.

```
# agent.journey
alice creates sale(alice, mallory, 50_000_000 ada) holding 1 Monet as monet
mallory raise(50_000_000 Junk) on monet
mallory buy() on monet
```

```console
$ vow play agent.vow agent.journey
Sale 496 bytes
line 2: fee 175_841, 465 bytes, cpu 0, mem 0
line 3: fee 200_784, 781 bytes, cpu 17_399_842, mem 40_616
line 4: fee 194_050, 669 bytes, cpu 8_322_869, mem 20_660
  NEVER USED: Sale cancel / reprice
total fee 570_675
```

Every script accepts, and Alice has lost her Monet.

</details>

What about the promises? They are both still true. The buyer did pay the price that was in the sale. And Alice could
have cancelled, if she had been faster than Mallory. The trouble is that neither of them says anything about what
else can happen to the price *before* somebody buys.

So Alice needs one more promise. The price is what she is owed, so she wants to know who can make it lower. `buy`
can, since it ends the sale and pays her. `cancel` and `reprice` can, because she approves them. Nobody else should:

```vow
# agent.vow, continued
promise sole: only buy, cancel, reprice lower sale.price.amount
```

```console
$ vow check agent.vow
paid: proved
recovered: proved for every well-formed `Sale`
sole: NOT PROVED for raise, which can make `sale.price.amount` count another asset, `raise.to.asset`. `vow counterexample` gives a transaction that does it.
```

The compiler has found Mallory's trick. If an action can change what the number counts, then comparing the old
number with the new one means nothing. So `sole` also requires that the asset stays the same, and `raise` doesn't
check that.

The promise only finds the problem. To solve it, the action needs one more line:

```diff
# fixed.vow, from agent.vow
 raise(to: Money) by agent
   require to.amount >= price.amount
+  require to.asset == price.asset
```

```console
$ vow check fixed.vow
paid: proved
recovered: proved for every well-formed `Sale`
sole: proved
```

Keep this pattern in mind, because you will need it in almost every contract. **A promise that someone gets paid
needs a second one, which says that no other action makes the debt smaller.** Our first shop doesn't have the
problem, but its next author could add it, so it should have the promise too:

```vow
# shop.vow, continued
promise sole: only buy, cancel, reprice lower sale.price.amount
```

```console
$ vow check shop.vow
paid: proved
recovered: proved for every well-formed `Sale`
sole: proved
```

Is Alice safe from every future author now? Not completely. Imagine an action that changes the *seller* and leaves
the price alone. The next buyer pays the full price, but to someone else. `paid` and `sole` would both be true. So
when you review a contract, also ask who can change the person who gets paid.

> **Decision: two promises instead of a stronger one.** Could the compiler not notice by itself that `raise` gets
> around the payment? We tried. It listed all actions that change a sale without paying the seller. But correct
> contracts have such actions too, like `cancel` and `reprice`. So a new theft would only have added one name to a
> list that nobody reads twice, while a promise that fails is hard to miss. The
> [measurements](../decisions.md#flows-also-say-how-states-end-and-what-people-are-owed) are in the decisions.

## Try it

1. A gallery shows the paintings, and takes a fixed fee on each sale, which the buyer pays. Add it, with a promise
   for the gallery.
2. What happens if the gallery sells a painting of its own, so that the gallery and the seller are the same person?

<details>
<summary>Answer</summary>

```vow
# gallery.vow
protocol Gallery(gallery: Party, fee: Money)

state Sale(seller: Party, price: Money) staked by seller

buy by anyone
  anywhere -> seller : price
  anywhere -> gallery : fee
  sale -> anywhere : rest

cancel by seller
  sale -> seller : rest

promise paid: buy -> seller : price
promise earned: buy -> gallery : fee
promise sole: only buy, cancel lower sale.price.amount
```

```console
$ vow check gallery.vow
paid: proved
earned: proved
sole: proved
```

`gallery` and `fee` are parameters of the *protocol*. They are the same for all sales, because they are part of the
script. You could also make them fields of each sale. Then every seller would choose their own
fee, and most would choose zero. The [reference](../reference.md#a-parameter-a-field-or-a-fact) helps you choose. A journey sets them on its first lines, for example with
`given fee = 1_000_000 ada`.

If the gallery is also the seller, it gets two outputs, one for the price and one for the fee. That may look
wasteful. But an early version of the compiler accepted one output for both, because it took for granted that two
names are two people. It was double satisfaction again, inside a single action. Now each payment has its own output,
whoever it goes to.

</details>

Next: [Amounts that don't divide](03-rounding.md)
