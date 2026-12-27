# 2. Paying someone

Alice sells a painting at a fixed price. Whoever pays her gets it.

```vow
# shop.vow
protocol Shop

state Sale(seller: Party, price: Money) staked by seller

buy by anyone
  caller -> seller : price
  sale -> caller : rest

cancel by seller
  sale -> seller : rest
```

What is new:

- `Party` is an address: someone who can approve, like the `Owner` of chapter 1, and who can also be paid.
  An `Owner` can't be paid, because it doesn't say at which address.
- `Money` is an amount of an asset, such as `50 Usd`. The compiler stores it as a policy, a name and a
  number.
- `staked by seller` puts Alice's staking credential in the address of the UTxO, so her ada keeps its
  delegation and its vote while it is for sale.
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
Sale 223 bytes
line 2: fee 174301, 430 bytes, cpu 0, mem 0
line 3: fee 174301, 430 bytes, cpu 0, mem 0
line 4: fee 198405, 830 bytes, cpu 14816067, mem 36224
  NEVER USED: Sale cancel
total fee 547007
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

```console
$ sed 's/reprice(to: Money)/reprice(price: Money)/; s/price: to/price: price/' shop.vow > wrong.vow; vow check wrong.vow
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
  pays sale.price.asset: paid:0:sale.price.asset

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
adjust the price while the seller is away. The agent is an `Owner` and not a `Party`, because they approve
and the contract never pays them. We also try a third promise, `sole`. It lists the actions that may lower
the price: `buy`, which pays it, and the two that Alice approves.

```vow
# agent.vow
protocol Shop

state Sale(seller: Party, agent: Owner, price: Money) staked by seller

buy by anyone
  caller -> seller : price
  sale -> caller : rest

cancel by seller
  sale -> seller : rest

reprice(to: Money) by seller
  sale becomes sale(price: to)

adjust(to: Money) by agent
  sale becomes sale(price: to)

promise paid: buy -> seller : price
promise recovered: seller can cancel
promise sole: only buy, cancel, reprice lower sale.price.amount
```

```console
$ vow check agent.vow
paid: proved
recovered: proved for every `Sale` that passes its test
sole: NOT PROVED for adjust, which can change the asset that `sale.price.amount` counts, for example with adjust.to.amount = 3, a transaction valid from 49 to 100. `vow counterexample` gives a transaction that does it.
```

Alice wanted help with a number. She gave away the painting: the agent can set the price to nothing, then
buy. The compiler found a way that is easier to miss: a `Money` is an amount *of an asset*, so the new price
can be a few units of a token that the agent made this morning.

The first two promises are still true. Every `buy` pays the price, and Alice can cancel, if she is faster
than the agent. They say nothing about the other actions, so on their own they would have let this version
through. `sole` stops it, with an example. So **a payment promise needs a companion that says that no other
action gets around it.** Our shop deserves one too:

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
  caller -> seller : price
  caller -> gallery : fee
  sale -> caller : rest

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
