# 2. Paying someone

Alice sells a painting at a fixed price. Whoever pays her gets it.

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

What is new:

- `Party` is an address: someone who can approve, like the `Owner` of chapter 1, and who can also be paid.
  An `Owner` can't be paid, because it doesn't say at which address.
- `Money` is an amount of an asset, such as `50 Usd`. The compiler stores it as a policy, a name and a
  number.
- `staked by seller` puts Alice's staking credential in the address of the UTxO, so her ada keeps its
  delegation and its vote while it is for sale. If her own address has none, neither has the sale. Without
  `staked by`, the address has no staking credential. Either way, a transaction that keeps the state can't
  change that. Otherwise, whoever builds it could vote with Alice's ada. Chapter 10 shows how to
  let Alice pick someone else.
- `sale -> seller : rest` gives what is left to someone by name. If anyone else could `cancel`, the script
  would check that the seller gets it. Here the seller approves, so it doesn't: what people pay to
  themselves is their business.

`Sale` has no `holds`. That word lists the assets whose *amounts* matter to the protocol. Here the state
holds whatever Alice puts in, and it only ever leaves as a whole.

## Two sales, one payment

Alice sells two paintings at the same price, and Bob buys both in one transaction:

```
# shop.journey
alice creates sale(alice, 50_000_000 ada) holding 1 Monet as monet
alice creates sale(alice, 50_000_000 ada) holding 1 Degas as degas
bob buy() on monet, bob buy() on degas
```

You know the danger. Each script looks for an output that pays Alice 50 ada. If both find the same one, Bob
gets two paintings for the price of one. This is double satisfaction, the best known bug of Cardano
contracts.

For these sales Vow requires one payment output per input. The output's datum is the reference
of the UTxO being spent. An output that carries the reference of the
Monet can't pay for the Degas.

```console
$ vow play shop.vow shop.journey
Sale 221 bytes
line 2: fee 174_301, 430 bytes, cpu 0, mem 0
line 3: fee 174_301, 430 bytes, cpu 0, mem 0
line 4: fee 198_333, 830 bytes, cpu 14_720_067, mem 35_624
  NEVER USED: Sale cancel
total fee 546_935
```

`NEVER USED` is not an error of the contract. It says that the journey never tried `cancel`, so that part of
the script has not been run. A journey is only as good as what it covers.

> **Decision: payments go straight to people.** The alternative was to leave every payment in the protocol
> until its owner collects it. That is the safest way, because even a careless contract in the same
> transaction can't mistake the payment for one of its own. But collecting takes another transaction, which
> costs at least 155,381 lovelace. Checking a direct payment costs a few thousand. So Vow pays directly and
> marks the output. **One risk remains: another contract in the same transaction may be fooled by this
> output, and count it as its own.** The compiler can't prevent that, so `vow build` lists it as an
> assumption:

```console
$ vow build shop.vow shop.journey | grep -A 4 assumptions
  "assumptions": [
    "Another contract in the same transaction may count a payment of this protocol as its own",
    "The issuers of the assets don't freeze or seize them",
    "Anyone can lock assets in a new `Sale` with any fields, so whoever uses one runs its test first"
  ]
```

> **Inside the compiler.** A payment is checked with "at least", not "exactly". Requiring the exact amount
> costs the same, but it would refuse honest transactions, such as one that adds the ada that the ledger
> wants in every output. The address and the datum are compared as whole values, because one comparison is
> cheaper than several, and can't forget a field. The staking part of an address is a field that
> hand-written contracts do forget.

## Changing a state

Alice wants to change her price. A state changes with `becomes`:

```vow
# shop.vow, continued
reprice(to: Money) by seller
  sale becomes sale(price: to)
```

Fields that are not mentioned stay as they are, and so does everything that the state holds. Actions can
take parameters, with a type. A natural mistake is to call this one `price`:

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

> **Decision: a name means one thing.** Most languages let the inner `price` hide the outer one. Vow did
> too, until an adversary who was asked to attack it wrote `require price >= order.price`, which compared
> the buyer's number with itself. The rule costs you a second name now and then.

Look at the rules again:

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

`cancel` and `reprice` share one rule, and all it checks is Alice's approval. The compiler noticed that with
it she could take everything and start again with any price. So checking the new price would protect nobody.
She pays for the smaller script.

## Promising a payment

The buyer trusts the painting they see. Alice has to trust the contract. So these promises are for her:

```vow
# shop.vow, continued
promise paid: buy -> seller : price
promise recovered: seller can cancel
```

A payment promise uses the same arrow as a flow, with an *action* on the left: every `buy` gives the seller
at least the price.

```console
$ vow check shop.vow
paid: proved
recovered: proved for every `Sale` that passes its test
```

The shop is safe. But promises are also there for its next version, which will be another contract with
another hash, and whose author may only run `vow check` again. Would these two promises catch a mistake
there?

Suppose that sellers ask for help with their prices. In the next version, each sale names an agent who can
raise the price while the seller is away, but never lower it:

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

The agent is an `Owner` and not a `Party`, because they approve and the contract never pays them. `require`
adds a condition that the script checks: here, that the new amount is at least the old one.

```console
$ vow check agent.vow
paid: proved
recovered: proved for every `Sale` that passes its test
```

Both promises are proved, and the script refuses a lower amount. Still, Mallory, the agent of Alice, can get
the painting for next to nothing. **Can you see how?** Look for it before you open the answer.

<details>
<summary>Answer</summary>

A `Money` is an amount *of an asset*, and `raise` only looks at the amount. So Mallory makes a worthless
token, Junk, and "raises" the price from 50 ada to the same number of Junk. Then she pays it.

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

Every script accepts.

</details>

The two promises are still true. Every `buy` pays the price, and Alice can cancel, if she is faster than the
agent. They say nothing about the other actions. So add a third promise, `sole`, which lists the actions
that may lower the price: `buy`, which pays it, and the two that Alice approves.

```vow
# agent.vow, continued
promise sole: only buy, cancel, reprice lower sale.price.amount
```

```console
$ vow check agent.vow
paid: proved
recovered: proved for every `Sale` that passes its test
sole: NOT PROVED for raise, which can make `sale.price.amount` count another asset, `raise.to.asset`. `vow counterexample` gives a transaction that does it.
```

The compiler finds what the author missed. An amount of another asset can't be compared with the old one, so
a promise about an amount also says that its asset stays the same. The missing line goes in the action:

```diff
# fixed.vow, from agent.vow
 raise(to: Money) by agent
   require to.amount >= price.amount
+  require to.asset == price.asset
```

```console
$ vow check fixed.vow
paid: proved
recovered: proved for every `Sale` that passes its test
sole: proved
```

A promise never changes a script. It is the new `require` that stops Mallory, and `sole` that tells you to
write it. So **a payment promise needs a companion that says that no other action gets around it.** Our shop
deserves one too:

```vow
# shop.vow, continued
promise sole: only buy, cancel, reprice lower sale.price.amount
```

```console
$ vow check shop.vow
paid: proved
recovered: proved for every `Sale` that passes its test
sole: proved
```

Even `sole` has a limit. If a new action could replace the seller while keeping the price, neither
promise would protect Alice. Check who can change the recipient too.

> **Decision: two promises instead of a stronger one.** We tried to make the compiler list all actions that
> avoid a payment. A new theft would only have added a name to a list that nobody reads twice, where a
> promise fails. The [measurements](../decisions.md#flows-also-say-how-states-end-and-what-people-are-owed)
> are in the decisions.

## Try it

1. A gallery takes a fixed fee on each sale. Add it, with a promise for the gallery.
2. What if the gallery and the seller are the same person?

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

`gallery` and `fee` are parameters of the protocol: they are fixed when the scripts are compiled. A journey
gives them with `given fee = 1_000_000 ada`.

If the gallery is also the seller, they get two outputs. An early version of the compiler accepted one
output for both debts, because it assumed that two names mean two people. Now every payment has an output of
its own.

</details>

Next: [Amounts that don't divide](03-rounding.md)
