# 10. Who may act

A sailing club keeps 900 ada in a contract. Alice, Bob and Carol run the club. Any of them should be able to pay for
small things, like a new rope. But nobody should be able to empty the fund alone. How do you write "two of the
three", and how much harm can one of them do?

Up to now, one person approved each action, or anyone could do it. Real contracts need more: groups, other
contracts, people who have to be paid back, and people who don't want to be recognized. We'll take them one after
the other, and each time ask who could get stuck, or be cheated.

## Two out of three

```vow
# treasury.vow
protocol Treasury

let hour = 3_600_000

state Fund(owners: List<Key>, limit: Int, day: Time, spent: Int) holds ada

close by 2 of owners
  fund -> anywhere : rest

pay(n, to: Party) by 1 of owners
  require spent + n <= limit
  fund -> to : n ada
  fund becomes fund(spent: spent + n)

renew(today: Time) by anyone, after today
  require today >= day + 24 * hour
  fund becomes fund(day: today, spent: 0)

promise closable: 2 of owners can close
promise careful: only close, pay lower fund.ada
promise slow: only close, renew lower fund.spent
```

`by 2 of owners` means that two people from this list have to approve. (If the people aren't in a list, you can also
name them: `by 2 of [a, b, c]`.) With two approvals, they can take everything. With one, a person can `pay`, but
only up to the `limit`. The fund remembers in `spent` what they have paid today. A day later, anyone can `renew` it,
and then they can spend the limit again.

The owners are a `List<Key>`. A `Key` is the simplest kind of person. They can sign, and that is all. Until now we
used `Owner`, who can also be a script, and `Party`, who can also be paid. The club only needs signatures.

```
# treasury.journey
alice creates fund([alice, bob, carol], 100_000_000, 0, 0) holding 900_000_000 ada as fund
bob pay(60_000_000, dan) on fund
rejected: bob pay(60_000_000, dan) on fund
at 86_400_000 to 86_500_000: bob renew(86_400_000) on fund
bob pay(60_000_000, dan) on fund
rejected: alice close() on fund
alice and bob close() on fund

rejected: mallory creates fund([mallory], 100_000_000, 0, 0) holding 900_000_000 ada as lonely
```

```console
$ vow check treasury.vow
closable: proved for every well-formed `Fund`
careful: proved
slow: proved

$ vow play treasury.vow treasury.journey
Fund 606 bytes
line 2: fee 171_881, 375 bytes, cpu 0, mem 0
line 3: fee 206_902, 857 bytes, cpu 23_321_191, mem 52_703
line 4: fee 204_737, 857 bytes, cpu 10_194_221, mem 31_582  rejected by Fund script
line 5: fee 195_600, 632 bytes, cpu 13_975_413, mem 40_090
line 6: fee 207_078, 861 bytes, cpu 23_321_191, mem 52_703
line 7: fee 188_195, 511 bytes, cpu 4_355_855, mem 16_031  rejected by Fund script
line 8: fee 194_441, 642 bytes, cpu 6_767_292, mem 21_372
line 10: fee 169_241, 315 bytes, cpu 0, mem 0  rejected: Fund is not well-formed
total fee 975_902
```

Bob pays Dan 60 ada for the rope. A second payment would exceed the limit of 100, so he has to wait for the next
day. Then Alice tries to close the fund alone, and can't. `alice and bob` do it together, so both of them sign.

The last line is a fund with a single owner. Two of the owners could never approve anything, because there aren't
two. It isn't well-formed, so a wallet would warn you before you put money into it.

So a well-formed fund always needs two people to agree, right? Look at this list:

```
# twins.journey
alice creates fund([alice, alice, carol], 100_000_000, 0, 0) holding 900_000_000 ada as fund
alice close() on fund
```

```console
$ vow play treasury.vow twins.journey
Fund 606 bytes
line 2: fee 171_881, 375 bytes, cpu 0, mem 0
line 3: fee 188_676, 511 bytes, cpu 6_765_335, mem 21_372
  NEVER USED: Fund pay
  NEVER USED: Fund renew
total fee 360_557
```

Alice is in the list twice, so she counts twice, and closes the fund alone. The contract does what it says: two
*entries* of the list have approved. Whether they are two different people depends on the list. So before the club
puts its money in, everybody should look at the names in it. A good wallet would do this for them.

> **Inside the compiler.** Couldn't Alice cheat like this with a correct list, and point to her own entry twice? No.
> The transaction says which entries approve, and their positions have to increase. The script doesn't compare the
> entries with each other, though. This would cost something each time that anyone uses the fund, to prevent a
> mistake that you can see once, when it is created.

## When a contract is the owner

What if the club's money should belong to another contract, for example a vote of all its members? Then the owner
isn't a key but a script. A script can't sign, but it can *run*. An `Owner` can be either of the two. If it is a
key, it approves by signing. If it is a script, it approves by running in the same transaction, and accepting it.
(To make it run, the transaction withdraws zero ada from the script's reward account.)

So the other contract decides whether to approve. It can be written in any language. This is how a Vow contract
works together with the rest of the world.

## Paying back someone you don't know

Alice auctions a violin. People bid in Usd, and leave their bid in the contract. When someone bids more, the one
before gets their money back:

```vow
# auction.vow
protocol Auction

state Lot(seller: Party, item: Asset, money: Asset, bidder: Party, until: Time)
  holds item, money, staked by seller

raise(n, who: Party) by anyone, before until
  require n > lot.money
  anywhere -> lot : n money
  lot -> bidder : lot.money money
  lot becomes lot(bidder: who)

settle by anyone, after until
  lot -> seller : lot.money money
  lot -> bidder : rest

promise refunded: raise -> bidder : lot.money money
promise rising: only settle lowers lot.money
```

The bidder has to be a `Party`, because they get paid. And `who` is chosen by whoever bids. Do you see what a thief
could do with this?

Mallory bids 1 Usd, and as her address she gives something that isn't one, for example a key hash that is too short.
The next bidder would have to pay her back, but the ledger refuses an output to such an address. So nobody can ever
outbid her. The auction can't end either, because the violin would have to go to her. She doesn't gain anything, but
Alice gets neither her violin nor any money.

Does our contract allow this?

```console
$ vow check auction.vow
refunded: proved for every well-formed `Lot`
rising: proved for every well-formed `Lot`

$ vow rules auction.vow | awk -v RS= '/Lot: raise/'
Lot: raise
  no hints
  fact -now.until + lot.until >= 0
  fact -1 + net:lot.money >= 0
  fact raise.who is an address
  fact paid:0:lot.money - lot.money >= 0
  change lot.money: net:lot.money
  becomes Lot
  pays lot.money: paid:0:lot.money to lot.bidder
```

It doesn't. One of the facts is `raise.who is an address`. You haven't written it, because the compiler adds it to
every action that stores a `Party`.

How can a script know that an address is real? It uses the ledger. Whoever bids has to include an output for `who`
in the same transaction. The ledger accepted this output, so the address is real, and the next payment to it will
work too. Normally this costs nothing, because the bidder gets some change anyway.

> **Decision: let the ledger check addresses.** The script could also look at the address itself, and check that
> everything has the right length. That takes about 100 bytes of script, and everybody would pay for them in each
> transaction. In the journey of [`loans`](../../protocols/loans.vow), this came to 80,000 lovelace, instead of
> 29,000. But there is one odd effect. If you bid in the name of a friend who has nothing to do with the
> transaction, your friend gets a small present. An `Owner` never needs to be paid, and may be a script that can't
> be, so for owners the script does look at the length.

## Who votes with the ada?

Ada in a contract can still be delegated to a stake pool, and it can vote. Who decides about that? In chapter 2 we
wrote `staked by seller`, and it was Alice, because the ada was hers. The compiler puts her staking credential in
the address of the UTxO. This also makes it easy for her wallet to find all her sales.

Sometimes the contract doesn't care who it is. Here is a jar for tips:

```vow
# jar.vow
protocol Tips

state Jar(owner: Owner) holds ada, staked by anyone

tip(n) by anyone
  require n >= 1
  anywhere -> jar : n ada

empty by owner
  jar -> anywhere : rest
```

`staked by anyone` lets the person who creates the jar choose. Alice has two of them. She lets Carol vote with the
first one, and nobody with the second:

```
# jar.journey
alice creates jar(alice) staked by carol holding 5_000_000 ada as kitchen
alice creates jar(alice) holding 5_000_000 ada as garden
bob tip(2_000_000) on kitchen, bob tip(2_000_000) on garden
alice empty() on kitchen, alice empty() on garden
```

```console
$ vow play jar.vow jar.journey
Jar 299 bytes
line 2: fee 170_253, 338 bytes, cpu 0, mem 0
line 3: fee 169_021, 310 bytes, cpu 0, mem 0
line 4: fee 196_379, 722 bytes, cpu 23_523_004, mem 52_832
line 5: fee 186_528, 561 bytes, cpu 7_107_392, mem 25_394
total fee 722_181
```

When Bob puts a tip in, he builds the transaction, and creates the UTxO with the new amount. Could he put his own
staking credential there, and vote with Alice's ada? No. The script compares the whole address with the old one, so
the choice stays for as long as the jar exists.

And if you write nothing? Then nobody votes, and nobody can delegate. For a pool, this is the only fair choice,
because the ada belongs to everyone in it.

> **Decision: nobody, unless you say so.** The compiler could have left the choice open. Then whoever creates a pool
> could vote with all the ada that others put into it, and nothing in the source would tell you.

Two details for later. If the staker should be able to change, or if a rule has to mention them, make it a field, as
in `voter: Owner` and `staked by voter`. And with `staked by anyone`, if an *action* creates the state, then whoever
builds that transaction makes the choice. That may be a stranger. So use a field if it matters.

## Someone who doesn't want to be recognized

Alice receives gifts from many people. If every gift names her key, everybody can add up what she gets, and see
where it goes. She would prefer that nobody can tell which gifts are hers. But she still has to prove that they are,
or she couldn't spend them.

```vow
# purse.vow
protocol Hidden

state Purse(owner: Stealth)

spend by owner
  purse -> anywhere : rest

promise spendable: owner can spend
```

A `Stealth` is an owner who looks different each time. Here is how it works. Alice has a secret number `x`, and
publishes two values, `g` and `g^x`. Nobody can compute `x` from them. When Bob wants to give her something, he
picks a random number `d`, and stores `g^d` and `g^xd`. The next person picks another `d`, and stores two completely
different values. Only someone who knows `x` can see that both belong to the same person. To spend the gift, Alice
proves that she knows `x`, without telling it.

```
# purse.journey
bob creates purse(alice) holding 100_000_000 ada as gift
rejected: bob spend() on gift
alice spend() on gift
```

```console
$ vow check purse.vow
spendable: proved for every well-formed `Purse`

$ vow play purse.vow purse.journey
Purse 143 bytes
line 2: fee 171_881, 375 bytes, cpu 0, mem 0
line 3: fee 207_350, 673 bytes, cpu 267_306_216, mem 16_277  rejected by Purse script
line 4: fee 207_357, 673 bytes, cpu 267_322_216, mem 16_377
total fee 379_238
```

Bob made the purse, so he knows `d`. But he doesn't know `x`, and can't spend it.

Be careful with the word "hidden", though. Bob knows whom he paid. And if Alice spends two gifts in one transaction,
or receives a very unusual amount, others can guess that they belong together. It also costs more: look at the CPU
of the last line, and compare it with the box of chapter 1. Almost all of it is spent on this proof.

> **Decision: a type, not a function.** Our first idea was a function `proves(...)` to call in a `require`. As a
> type, `Stealth` works wherever one owner approves, so any protocol can have hidden owners. It can't be part of a
> group, and it can't be used in `staked by`. The proofs of promises didn't change at all, because all they have to
> know is that someone approved. The idea comes from [Seedelf](https://github.com/logical-mechanism/Seedelf-Wallet),
> and [seedelf.vow](../../protocols/seedelf.vow) is that whole wallet in a few lines.

## Which one to use

| Type | It is | It approves by | It can be paid | Use it for |
| --- | --- | --- | --- | --- |
| `Key` | a key hash | signing | no | people who only sign, such as the officers of a club |
| `Owner` | a key or a script | signing or running | no | anyone who has something in a contract, and may be a contract too |
| `Party` | an address | the same, with the payment part | yes | whoever has to be paid |
| `Stealth` | two points of a curve | proving a secret | no | someone who doesn't want to be recognized |

Take the simplest one that does what you need. Each of the others asks something more, either from the script or
from whoever uses it.

## Try it

In `treasury.vow`, one person can pay up to the limit each day. So can they never pay more than one limit within 24
hours?

<details>
<summary>Answer</summary>

They can. Bob pays 100 ada just before midnight, so to speak. A second later the day is over, he renews, and he pays
another 100. That is two limits within seconds, and perhaps the club can live with that.

But there is something worse. `renew` requires a `today` that is a day later than the last one, and that has already
passed. It doesn't have to be *today*. Say that nobody has used the fund for ten days. Then Bob can renew it with
the date of nine days ago, pay the limit, renew it with the date of eight days ago, pay again, and so on. In a few
minutes he spends ten limits. No promise is broken, because we never promised anything about this.

It is the lesson from chapter 4 once more: when someone chooses a time, limit it on both sides.

```diff
# bound.vow, from treasury.vow
-renew(today: Time) by anyone, after today
+renew(today: Time) by anyone, after today, before today + hour
```

```console
$ vow check bound.vow
closable: proved for every well-formed `Fund`
careful: proved
slow: proved
```

And why did we need `after today`? Without it, Bob could go the other way. He renews the fund with tomorrow's date
and pays the limit, then with the date after it, and so on. The dates never run out, so he could empty the fund in
one evening.

</details>

Next: [Facts from outside](11-facts.md)
