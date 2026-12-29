# 10. Who may act

So far, people were a `Party` or an `Owner`. This chapter has all the ways to say who.

| Type | Stored as | Can approve | Can be paid |
| --- | --- | --- | --- |
| `Key` | a key hash | by signing | no |
| `Owner` | a key or a script | by signing, or by running | no |
| `Party` | an address | with its payment part, like an `Owner` | yes |
| `Stealth` | two points of a curve | by proving a secret | no |

Take the least that works. An agent that signs for a treasury is a `Key`. An owner that may be another
contract, such as a multisig, is an `Owner`. Only someone who will be paid has to be a `Party`.

## Several people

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

`by 2 of owners` takes a group from a list. `by 2 of [a, b, c]` names it on the spot, and `by a, b` needs
everybody.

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
closable: proved for every `Fund` that passes its test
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
line 10: fee 169_241, 315 bytes, cpu 0, mem 0  rejected by Fund test
total fee 975_902
```

`alice and bob` act together, so both sign. The first one gets the ada. Alice alone is refused.

The last line is about a fund with one owner. `2 of owners` could never close it, so its test refuses it.
Does a passing test mean two different people have to agree? Try a fund with three entries.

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

Alice alone can close this fund. A wallet offering *two distinct signers* must also check that the
keys in the list are distinct. Read the actual list before funding the account.

If an `Owner` is a script, it approves by *running* in the same transaction, which a withdrawal of zero from
its reward account makes it do. This is how a Vow contract asks another contract, written in any language,
for permission.

> **Inside the compiler.** The redeemer gives the position of each member in the list. The positions have to
> increase. Otherwise one owner could give their position twice and be two people. A person who appears
> twice *in the list* does count twice. The list is the owner's choice, and checking it would cost everybody
> something.

## People that a state remembers

In an auction, each new bid pays back the one before:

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

Mallory wants to stop the auction. Suppose she could bid one unit and provide an address with a
short payment hash. The next bidder couldn't pay her back. Settlement would also have to send
the item to that impossible address. Both ways out would be blocked.

```console
$ vow check auction.vow
refunded: proved for every `Lot` that passes its test
rising: proved for every `Lot` that passes its test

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

`a real value` in the rule for `raise` is the answer: **a `Party` that an action stores must get something
in the same transaction**, if only their change. The ledger accepted this output, so it will accept the next
one.

> **Decision: let the ledger check addresses.** The script could check the shape of the address itself. This
> takes about 100 bytes of script, which every user would pay for in every transaction. Over the journey of
> [`loans`](../../protocols/loans.vow), that was 80,000 lovelace against 29,000. The cost is odd when you
> meet it: if you name someone who takes no part in the transaction, they get a small gift.

An `Owner` may be a script that never gets paid, so for owners the script does check the shape.

## Whose ada is it?

`staked by` decides who delegates and votes with the ada of a state. It names a field, and if that field is
an `Owner`, it isn't in the datum at all: the address of the UTxO holds it. So all positions of a person can
be found by their stake credential.

Often the protocol doesn't care who that is, or if there is anyone at all. It only has to respect the choice:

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

With `staked by anyone`, whoever creates the state picks a staking credential, or none. Alice lets Carol vote
with one jar, and nobody with the other:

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

Bob fills both jars, but he can't change who votes with them. The choice lasts as long as the state, even if it
becomes a state of another kind that is `staked by anyone`. It takes no field, because the address holds it. If an
action needs to change it, or a rule needs to name that person, use a field: `voter: Owner` and `staked by voter`.

When an action creates the state, whoever builds that transaction picks, and that may be a stranger. Name a
field if it should be someone in particular.

Without `staked by`, nobody decides. That is the default because the ada of a pool belongs to everyone. If
the choice were open, whoever creates the pool could vote with all of it, and nothing in the source would say so.

> **Decision: never give it to nobody in silence.** The staking part is compared in every new state, like
> the rest of the address. If it were not, someone who continues your order could put their own credential
> there, and vote with your ada.

## Someone who stays hidden

Alice wants to receive several gifts without putting the same public identifier on every purse.

```vow
# purse.vow
protocol Hidden

state Purse(owner: Stealth) holds ada

spend by owner
  purse -> anywhere : rest

promise spendable: owner can spend
```

```
# purse.journey
bob creates purse(alice) holding 100_000_000 ada as gift
rejected: bob spend() on gift
alice spend() on gift
```

```console
$ vow check purse.vow
spendable: proved for every `Purse` that passes its test

$ vow play purse.vow purse.journey
Purse 143 bytes
line 2: fee 171_881, 375 bytes, cpu 0, mem 0
line 3: fee 207_350, 673 bytes, cpu 267_306_216, mem 16_277  rejected by Purse script
line 4: fee 207_357, 673 bytes, cpu 267_322_216, mem 16_377
total fee 379_238
```

Alice publishes two points, `g` and `g^x`, where only she knows `x`. Bob picks a random `d` and stores
`(g^d, g^xd)`. With fresh randomness, two purses don't display the same owner.
Bob still knows whom he paid, and amounts or later spending can reveal connections. To spend,
Alice proves that she knows `x` without telling it.

Bob made this purse, and the second line of the journey shows that he can't spend it. He knows `d`, but not
`x`, so his proof is wrong.

It costs much more than a signature: compare the CPU with chapter 1. Nearly all of it is arithmetic on the
curve.

> **Decision: a type, not a function.** The first idea was a builtin `proves(...)` to call in a `require`.
> As a type, a `Stealth` goes wherever one owner approves, so any protocol can have hidden owners. It can't
> be in a group or in `staked by`. The proofs of promises did not change at all: they only know that someone
> approved. This idea comes from [Seedelf](https://github.com/logical-mechanism/Seedelf-Wallet), and
> [seedelf.vow](../../protocols/seedelf.vow) is the whole wallet.

## Try it

In `treasury.vow`, one owner can pay up to the limit each day. Is it true that they can never pay more than
one limit in 24 hours?

<details>
<summary>Answer</summary>

No. They can pay the limit just before `renew` is possible, then renew, and pay it again: two limits within
seconds. It is worse after a quiet time. `after today` stops a date in the future, not an old one. After ten
idle days they can renew ten times in a row, and pay a limit each time. No promise is broken, because none
said this.

To stop the second, bind `today` from both sides, as in chapter 4:

```diff
# bound.vow, from treasury.vow
-renew(today: Time) by anyone, after today
+renew(today: Time) by anyone, after today, before today + hour
```

```console
$ vow check bound.vow
closable: proved for every `Fund` that passes its test
careful: proved
slow: proved
```

And why `after today` at all? Without it, someone could renew with a `today` a thousand years from now. Once
that period's limit is spent, nobody could pay again, except by closing the fund.

</details>

Next: [Facts from outside](11-facts.md)
