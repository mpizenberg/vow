# 8. A state that becomes another

Alice has 1,000 Gold, and one Gold is worth 1.50 Usd today. Bob thinks that the price is going to rise. He doesn't
want to buy the Gold now, in case he is wrong. So he makes Alice an offer: "I give you 5 ada today. In return, I can
buy your Gold for 1.50 Usd each until the end of the month, if I still want it."

If Gold rises to 2 Usd, Bob buys all of it for 1,500 Usd and sells it for 2,000. If it falls, he does nothing, and
has only lost his 5 ada. Alice keeps those in any case. This is called an *option*. The 5 ada are its *premium*,
1.50 Usd is its *strike*, and Alice is its *writer*.

What could go wrong? Bob has paid, and then the Gold isn't there. Or Alice waits until the end of the month, and
can't get her Gold back. Or Bob buys it without paying her. In this chapter, we'll write the option and rule these
out one by one. We'll need one state that turns into another, and we'll see what this means for the scripts.

## Before and after the sale

At first, Alice only makes an offer. She can take it back, and nobody has a right to anything. Once somebody has
paid the premium, she can't do that any more. So the same Gold goes through two phases, with different people,
different actions and different rules. In Vow, these are two kinds of state:

```vow
# call.vow
protocol Call

state Listed(writer: Party, premium: Money, give: Asset, strike: Price, until: Time)
  holds give, staked by writer

state Written(writer: Party, give: Asset, strike: Price, until: Time)
  holds give, staked by writer

claim call of Written

cancel by writer
  listed -> writer : rest

buy by anyone, before until
  anywhere -> writer : premium
  listed becomes written(writer, give, strike, until)
  written -> anywhere : listed.give call

exercise(n) by anyone, before until
  anywhere -> written : n call
  anywhere -> writer : n * strike, rounding for writer
  written -> anywhere : n give

lapse by writer, after until
  written -> writer : rest

promise covered: anyone can exercise(n)
```

The important line is in `buy`: `listed becomes written(...)`. We saw it in chapter 4 with the violin. The offer is
gone, and there is a `Written` in its place, which holds the same Gold.

`Written` has a claim, `call`. (An option to buy is a *call option*.) Bob gets one for each Gold, so 1,000 of them.
To use his right, he returns some claims with `exercise`, pays the strike, and takes the Gold. He can also use only
a part, or sell the claims to someone else. As with the shares in chapter 5, whoever returns a claim has the right,
and the contract doesn't need to know who that is.

If the month ends and there is Gold left, Alice takes it back with `lapse`.

## Is there enough Gold for Bob?

Bob has paid 5 ada for a right. So the first promise is his: whoever has a claim can use it. That is `covered`, and
it is already in the file.

```console
$ vow check call.vow
covered: NOT PROVED for exercise, for example with exercise.n = 1, written.give = 0, call.supply = 2, written.strike.den = 1, written.strike.num = 0, written.until = 1, a transaction valid from 0 to 1.
```

In this example, there are 2 claims and no Gold. You know that this can't happen, because `buy` gives out exactly as
many claims as there is Gold. But the compiler looks at each action by itself. When it looks at `exercise`, all that
it knows is what `Written` says about itself, and that is nothing. We met the same problem in chapter 7, and the
solution is the same, a `where`:

```diff
# option.vow, from call.vow
 state Written(writer: Party, give: Asset, strike: Price, until: Time)
-  holds give, staked by writer
+  holds give, staked by writer, where written.give == call.supply
```

Now a `Written` always has one Gold for each claim. What about the other promises? A good way to find them is to go
through the people, and to ask what each of them could lose. Alice could lose her Gold, or not be paid for it. She
wants to get it `back` after the end, and to be `paid` for each Gold that leaves. And as we learned in chapter 2, a
promise about a payment needs a companion, `sole`, which says that there is no other way to take the Gold:

```vow
# option.vow, continued
promise back: writer can lapse
promise paid: exercise -> writer : (call.supply - final call.supply) * strike
promise sole: only exercise lowers call.supply
promise apart: never exercise with lapse
```

The last one is for both. At no moment can Bob use his right while Alice takes the Gold away.

```
# option.journey
alice creates listed(alice, 5_000_000 ada, Gold, 3/2 Usd, 5000) holding 1_000 Gold as offer
at 100 to 200: bob buy() on offer as option
at 300 to 400: bob exercise(400) on option
rejected at 4900 to 5100: bob exercise(100) on option
at 5000 to 5100: alice lapse() on option
```

```console
$ vow check option.vow
covered: proved
back: proved
paid: proved
sole: proved
apart: proved

$ vow play option.vow option.journey
Listed 618 bytes, Written 1_019 bytes
line 2: fee 177_601, 505 bytes, cpu 0, mem 0
line 3: fee 241_740, 1_161 bytes, cpu 48_713_854, mem 124_908
line 4: fee 222_843, 1_046 bytes, cpu 33_115_840, mem 65_253
line 5: fee 219_294, 1_044 bytes, cpu 9_240_601, mem 35_098  rejected by Written script
line 6: fee 203_462, 644 bytes, cpu 16_168_480, mem 57_080
  NEVER USED: Listed cancel
  NEVER USED: Written last exercise
total fee 845_646
```

In this story, Bob uses 400 of his claims, and then waits too long. His second try is valid from 4900 to 5100, so it
may be too late, and it is refused. Then Alice takes the remaining 600 Gold. Bob still has 600 claims, but there is
nothing left to get for them.

## Who checks the `where`?

"Where the compiler can't prove it, the script checks it." That was the deal with `where` in chapter 7. So what does
the script check in our option? There are two actions to look at. `exercise` changes the Gold and the claims, and
could break the equality. `buy` has to make it true in the first place.

```console
$ vow rules option.vow | awk -v RS= '/Written: exercise/'
Written: exercise
  no hints
  fact 4611686018427387903 - call.supply >= 0
  fact written.until - now.until >= 0
  fact -1 + net:call >= 0
  fact paid:0:written.strike.asset * written.strike.den - net:call * written.strike.num >= 0
  change call: net:call
  change written.give: -net:call
  pays written.strike.asset: paid:0:written.strike.asset to written.writer
```

You won't find it here. For each claim that comes back, one Gold leaves, so both get smaller by the same number. If
they were equal before, they are equal after. The compiler has proved this, so the script doesn't have to check it,
and Bob doesn't have to pay for it.

```console
$ vow rules option.vow | awk -v RS= '/Written: buy/'
Written: buy
  no hints
  fact written.until - now.until >= 0
  fact written.writer is an address
  fact written.give.policy is at most 64 bytes
  fact written.give.name is at most 64 bytes
  fact written.strike.asset.policy is at most 64 bytes
  fact written.strike.asset.name is at most 64 bytes
  fact written.give is not call
  fact -1 + written.strike.den >= 0
  fact written.give - call.supply == 0
  fact 4611686018427387903 - call.supply >= 0
  fact written.strike.num >= 0
```

Here it is: `written.give - call.supply == 0`. When the state is created, there is nothing before it to rely on, so
it has to be checked.

The other lines make sure that the new state is well-formed: the writer is an address, the price has a divisor above
zero, and hashes and names aren't longer than they can be. One of them is surprising: `written.give is not call`.
Could Alice sell an option on claims of the option itself? If she could, the same tokens would be counted once as
Gold and once as claims, and every rule about the two would be wrong.

> **Inside the compiler.** Each rule starts with all the checks that a very careful person could think of. Then the
> compiler tries to prove each one from the others, and drops it if it can. The same prover does both jobs: it
> proves your promises, and it makes scripts smaller. So a check that people often forget is there from the start,
> and only leaves with a proof.

> **Inside the compiler.** A `where` can also mention the time, but only if it stays true when time goes by.
> `time since start >= 0` is accepted. `time since start <= 100` isn't, because it would become false one day
> without any transaction. No script would run at that moment, and all proofs that rely on it would be wrong.

## Two scripts that can't see each other

`Listed` and `Written` each have a script of their own:

```console
$ vow build option.vow | grep '\.spend"\|\.mint"\|"hash": "\|_hash'
      "title": "call.listed.spend",
          "title": "written_hash",
      "hash": "4a397f8724113fed812459f0ef75adf2c852db273747a3542644f4ab",
      "title": "call.written.spend",
      "hash": "1860ac1cacb3c69292cbfb02d011f7811c263a93feda1611ad2b039f"
      "title": "call.written.mint",
      "hash": "1860ac1cacb3c69292cbfb02d011f7811c263a93feda1611ad2b039f"
```

> **Decision: one script for each kind of state.** Whoever uses a script pays 15 lovelace for each of its bytes,
> even for those that don't run. With a single script, Bob would pay for the code of `cancel` and `buy` each time
> that he uses his option. There are two exceptions. If two states can turn into each other in both directions, they
> share a script. Otherwise each script would have to contain the hash of the other. The states in the next chapter
> also share one.

`Written` appears twice with the same hash, because its script has two jobs: it runs when someone spends the state,
and when someone mints its claims.

`Listed` makes a `Written` when Bob buys, so its script has to know the hash of the other one. That is the
`written_hash` in the list: a value that the script still needs. Whoever puts the contract on the chain gives it. `vow play`
did so for us.

Separate scripts are cheaper, but they have a consequence that is easy to miss. When Bob buys, the script of
`Written` runs because claims are minted. It sees the new state, but it can't tell whether there really was a
`Listed` before. Anyone could mint claims without buying anything. So it checks again all that it can see: the Gold
is there, the claims match, the time is right. The one thing that it can't check is the premium, because the premium
is written in the offer.

Is that a problem? Say that Mallory creates a `Written` directly, and pays no premium. Then she has to lock 1,000
Gold herself, because the `where` is checked. She gets claims on her own Gold, and has robbed nobody.

But now suppose that the premium goes to someone else, a friend of Alice. Then Mallory could be her own writer, skip
the premium, and the friend would get nothing. For the friend this *is* a loss, and no script would notice. So the
compiler refuses such a contract:

```diff
# wrong.vow, from option.vow
-buy by anyone, before until
-  anywhere -> writer : premium
+buy(friend: Party) by anyone, before until
+  anywhere -> friend : premium
```

```console
$ vow check wrong.vow
wrong.vow:15:1: `buy` issues claims, but the script that issues them can't tell whether this payment was made. Only someone whom the old state names can be paid here.
```

## A token without a name

In chapter 5, the shares had a name, `vGOLD`. Here we wrote `claim call of Written`, without a name. Why not call
the token `CALL`?

Alice lists an option on her Gold and goes to sleep. During the night, Bob buys it. Carol lists another one, at a
much higher strike, and Dan buys that. Now there are two options from the same script, so their claims have the same
policy. If both were called `CALL`, they would be the same token. So Dan could take his cheap claims to Alice's
option, and buy her Gold at the good price that Bob has paid for.

The vault didn't have this problem, because its script only ever opens one pool. The next vault gets another script.
Could each option have its own script as well? No, because Alice is asleep when Bob buys. Her `Listed` has to check
that the Gold goes to the right script, so it has to know that script already when she makes her offer. Therefore
all options share one, and the compiler refuses to give them a name:

```diff
# wrong.vow, from option.vow
-claim call of Written
+claim call of Written as "CALL"
```

```console
$ vow check wrong.vow
wrong.vow:10:1: Another state can become a `Written` any number of times, so `call` can't have one name. Leave out `as`.
```

So what do people see in their wallets? Without `as`, the name of the token is a hash of the UTxO that was spent to
create the state. A UTxO can only be spent once, so each option gets a different name. It isn't pretty, but for a
right that ends in a month, it is good enough.

A shared script also has an advantage. Say that Dana writes a lending contract, and wants to accept the shares of
any vault as a pledge, even of vaults that open next year. If they all come from one script, they all have the same
policy, and her contract can recognize it. If each vault has a script of its own, she would have to know the
policies of the future. Her contract couldn't tell a new vault from one of Mallory's.

> **Decision: a name is for a state that stands alone.** Choose a name if people are going to look at the token for
> years, and no contract has to recognize the next pool. It is also cheaper. The long hash is part of every
> transaction, and without it, each action of the vault costs 3,000 to 5,000 lovelace less. Leave the name out if a
> contract creates the state, or if others have to trust states that don't exist yet.

## Letting the buyer choose

Alice could offer several options at once: a cheap one with a high strike, and a more expensive one with a low
strike. The buyer picks what they like. For this, a state can hold a list, and `type` says what is in it:

```diff
# menu.vow, from option.vow
-state Listed(writer: Party, premium: Money, give: Asset, strike: Price, until: Time)
+type Terms(premium: Money, strike: Price, until: Time)
+
+state Listed(writer: Party, give: Asset, menu: List<Terms>)

-buy by anyone, before until
-  anywhere -> writer : premium
-  listed becomes written(writer, give, strike, until)
+buy(t in menu) by anyone, before t.until
+  anywhere -> writer : t.premium
+  listed becomes written(writer, give, t.strike, t.until)
```

`t in menu` means that the buyer picks one element of the list, which is called `t` in this action.

```
# menu.journey
alice creates listed(alice, Gold, [Terms(5 Usd, 3/2 Usd, 5000), Terms(3 Usd, 2 Usd, 9000)]) holding 1_000 Gold as offer
at 100 to 200: bob buy(1) on offer as option
at 6000 to 6100: bob exercise(1_000) on option
```

```console
$ vow check menu.vow
covered: proved
back: proved
paid: proved
sole: proved
apart: proved

$ vow play menu.vow menu.journey
Listed 630 bytes, Written 1_019 bytes
line 2: fee 182_397, 614 bytes, cpu 0, mem 0
line 3: fee 244_012, 1_200 bytes, cpu 50_050_364, mem 129_752
line 4: fee 209_450, 762 bytes, cpu 21_201_951, mem 64_583
  NEVER USED: Listed cancel
  NEVER USED: Written exercise
  NEVER USED: Written lapse
total fee 635_859
```

The numbering starts at zero, so `buy(1)` picks the *second* offer. Bob pays only 3 Usd, but his strike is 2 Usd.
And he can still use the option at 6000, when the first one would have ended already.

> **Inside the compiler.** The transaction says which position Bob picked, and the script reads only that element.
> It doesn't matter how long the list is. But the list may also be empty. So if you promise that `anyone can buy`,
> the compiler can't prove it, because there may be nothing to pick.

## Try it

Alice makes a mistake in `buy`. It gives out two claims for each Gold instead of one. Which of the five promises
fail? Guess before you look.

<details>
<summary>Answer</summary>

```diff
# wrong.vow, from option.vow
 buy by anyone, before until
   anywhere -> writer : premium
   listed becomes written(writer, give, strike, until)
-  written -> anywhere : listed.give call
+  written -> anywhere : 2 * listed.give call
```

```console
$ vow check wrong.vow
covered: proved
back: proved
paid: proved
sole: proved
apart: proved
```

None of them! Is this contract safe, then? Let's see what happens when Bob tries to buy:

```console
$ head -3 option.journey > buy.journey

$ vow play wrong.vow buy.journey
Listed 627 bytes, Written 1_019 bytes
line 2: fee 177_601, 505 bytes, cpu 0, mem 0
line 3: fee 241_588, 1_159 bytes, cpu 48_272_349, mem 122_013  UNEXPECTED: rejected by Written script
  NEVER USED: Listed cancel
  NEVER USED: Listed buy
  NEVER USED: Written exercise
  NEVER USED: Written last exercise
  NEVER USED: Written lapse
  NEVER USED: Written buy
total fee 419_189
```

The two scripts don't agree. `Listed` wants Bob to get 2,000 claims for 1,000 Gold. `Written` has its `where`, and
refuses to mint more claims than there is Gold. So no transaction can ever satisfy both, and nobody can buy this
option. The `where` has prevented a theft, but Alice's offer is useless.

The five promises didn't notice, because they are all about people who already have an option. They are still true,
since a `Written` can also be created directly. Nobody promised that you can *get* one from an offer. So that is
what is missing. Let's write it for Alice's offer, which has 1,000 Gold, and add it to both contracts:

```vow
# option.vow, continued
promise sold: anyone can buy when listed.give == 1000
```

```vow
# wrong.vow, continued
promise sold: anyone can buy when listed.give == 1000
```

```console
$ vow check option.vow | grep sold
sold: proved for every well-formed `Listed`

$ vow check wrong.vow | grep sold
sold: NOT PROVED for buy, for example with listed.strike.den = 1, listed.until = 1, listed.give = 1000, a transaction valid from 0 to 1.
```

`when` limits the promise to offers of this size. Now the mistake is found, and the correct contract passes. The
lesson is that **you also have to promise that people can get in**, and not only that those who are in can get out.

Of course, we'd like to promise this for other sizes too. Why not simply write `anyone can buy`? Because one limit
remains, and we met it in chapter 5: a state never gives out more than half of its claims, which is 2^62 - 1. If
Alice offers more Gold than that, there aren't enough claims for it. The promise has to say so:

```diff
# capped.vow, from option.vow
-promise sold: anyone can buy when listed.give == 1000
+promise sold: anyone can buy when listed.give <= 4_611_686_018_427_387_903
```

```console
$ vow check capped.vow | grep sold
sold: proved for every well-formed `Listed`
```

> **Inside the compiler.** Two scripts have to accept this purchase, so the proof of `sold` covers both. It follows
> the Gold, the fields and the claims from the offer into the new state, and proves that the script of `Written`
> accepts exactly this one.

</details>

Next: [States that belong to a state](09-belonging.md)
