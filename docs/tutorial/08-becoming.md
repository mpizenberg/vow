# 8. A state that becomes another

A covered call: a writer locks Gold and sells the right to buy it at a fixed price, the *strike*, until some
day. First it is an offer. Once someone pays the premium, it is a contract between two sides. The two have
different fields, different actions and different rules, so they are two states.

```vow
# call.vow
protocol Call

state Listed(writer: Party, premium: Money, give: Asset, strike: Price, until: Time)
  holds give, staked by writer

state Written(writer: Party, give: Asset, strike: Price, until: Time)
  holds give, staked by writer

claim Exercise of Written

cancel by writer
  listed -> writer : rest

buy by anyone, before until
  anywhere -> writer : premium
  listed becomes written(writer, give, strike, until)
  written -> anywhere : listed.give Exercise

exercise(n) by anyone, before until
  anywhere -> written : n Exercise
  anywhere -> writer : n * strike, rounding for writer
  written -> anywhere : n give

lapse by writer, after until
  written -> writer : rest

promise covered: anyone can exercise(n)
```

`listed becomes written(...)` replaces one state by another. What the first one held goes to the second. The
buyer gets one claim for each unit of Gold. A claim can be sold, given away, split, or used in another
protocol, and the option never knows who has it.

`covered` is what the buyer pays for: whoever has a claim can use it. Is it true?

```console
$ vow check call.vow
covered: NOT PROVED for exercise, for example with exercise.n = 1, written.give = 0, Exercise.supply = 2, written.strike.den = 1, written.strike.num = 0, written.until = 1, a transaction valid from 0 to 1.
```

In the example, more claims are out than the option has Gold. You know that `buy` hands out exactly
`listed.give` claims. The compiler doesn't use what `buy` does when it looks at `exercise`. It uses what
`Written` says about itself, and that is nothing (chapter 7). So say it:

```vow
# option.vow
protocol Call

state Listed(writer: Party, premium: Money, give: Asset, strike: Price, until: Time)
  holds give, staked by writer

state Written(writer: Party, give: Asset, strike: Price, until: Time)
  holds give, staked by writer, where written.give == Exercise.supply

claim Exercise of Written

cancel by writer
  listed -> writer : rest

buy by anyone, before until
  anywhere -> writer : premium
  listed becomes written(writer, give, strike, until)
  written -> anywhere : listed.give Exercise

exercise(n) by anyone, before until
  anywhere -> written : n Exercise
  anywhere -> writer : n * strike, rounding for writer
  written -> anywhere : n give

lapse by writer, after until
  written -> writer : rest

promise covered: anyone can exercise(n)
promise apart: never exercise with lapse
promise back: writer can lapse
promise paid: exercise -> writer : (Exercise.supply - final Exercise.supply) * strike
promise sole: only exercise lowers Exercise.supply
```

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
apart: proved
back: proved
paid: proved
sole: proved

$ vow play option.vow option.journey
Written 1_019 bytes, Listed 637 bytes
line 2: fee 177_601, 505 bytes, cpu 0, mem 0
line 3: fee 241_894, 1_161 bytes, cpu 48_331_113, mem 123_112
line 4: fee 222_843, 1_046 bytes, cpu 33_115_840, mem 65_253
line 5: fee 219_294, 1_044 bytes, cpu 9_240_601, mem 35_098  rejected by Written script
line 6: fee 203_462, 644 bytes, cpu 16_170_437, mem 57_080
  NEVER USED: Written last exercise
  NEVER USED: Listed cancel
total fee 845_800
```

Each promise belongs to someone. `covered` is for the holder. `back`, `paid` and `sole` are for the writer.
`apart` is for both: at no moment can the one exercise and the other take the Gold. A good way to choose
promises is to go through the people and ask what each of them could lose.

## Where the condition is checked

`where` had a cost in chapter 7: "where the compiler can't prove it, the script checks it". Here, `exercise`
has to preserve it, and `buy` has to make it true.

```console
$ vow rules option.vow | awk -v RS= '/Written: exercise/'
Written: exercise
  no hints
  fact 4611686018427387903 - Exercise.supply >= 0
  fact written.until - now.until >= 0
  fact -1 + net:Exercise >= 0
  fact paid:0:written.strike.asset * written.strike.den - net:Exercise * written.strike.num >= 0
  change Exercise: net:Exercise
  change written.give: -net:Exercise
  pays written.strike.asset: paid:0:written.strike.asset to written.writer
```

There is no such check. The change of `written.give` is `-net:Exercise`, so both sides fall together, and
the compiler proved that. Only the birth of the state checks it:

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
  fact written.give is not Exercise
  fact -1 + written.strike.den >= 0
  fact written.give - Exercise.supply == 0
  fact 4611686018427387903 - Exercise.supply >= 0
  fact written.strike.num >= 0
```

> **Inside the compiler.** Each rule starts with all the checks that anyone could want. Then the compiler
> tries to prove each one from the others and from what the state guarantees, and drops it if there is a
> proof. The same prover serves twice: for your promises, and to make scripts smaller. Checks that are easy
> to forget by hand are there from the start, and leave only with a proof.

The facts with "at most 64 bytes" check that hashes and names have a possible length. "written.give is not
Exercise" matters more than it looks. If the writer could lock *claims of the option itself*, one balance
would have two names, and every rule about the two would count it twice.

## Two scripts, one transition

`Listed` and `Written` have a script each:

```console
$ vow build option.vow option.journey | grep '"states"' | cut -c 1-100
    { "states": ["Written"], "hash": "1860ac1cacb3c69292cbfb02d011f7811c263a93feda1611ad2b039f", "co
    { "states": ["Listed"], "hash": "f3d81721a49382caffe25da7603ee241b503670cec66cca91867b01c", "cod
```

> **Decision: one script for each kind of state.** Whoever uses a script pays 15 lovelace for each of its
> bytes, whether they run or not. With one script, every `exercise` would pay for the code of `cancel` and
> `buy`. There are two exceptions. States that turn into each other *in both directions* share a script,
> since each would have to contain the hash of the other. The states of the next chapter also do.

This has a consequence that is easy to miss. The script of `Written` runs when its claims are minted, but it
can't know whether a `Listed` was really there. It repeats every condition of `buy` that it can see. It
can't see the premium. Whoever makes a `Written` without paying a premium has to lock the Gold themselves,
and is the writer or gives it to them, so nothing is stolen. But if `buy` paid someone *else*, that payment
could be skipped. The compiler refuses it:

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

The shares of the vault had a name, `as "vGOLD"`. `Exercise` has none. What would go wrong if we called it
`"CALL"`?

Alice lists an option on her Gold and goes to sleep. During the night, Bob buys it. Carol lists another one, at a
much higher strike, and Dan buys that. Now there are two options, made by the same script, so their claims have the
same policy. If both were called `CALL`, they would be the same token. Dan could use his to buy Alice's Gold,
at Bob's price.

The vault avoided this by having a script of its own, which opens one pool and no other. An option can't. Alice
sleeps while Bob buys, so her `Listed` has to check for her that the new state goes to the right script. It can only
know a script that existed when she made her offer. So all options share one, and the compiler refuses the name:

```diff
# wrong.vow, from option.vow
-claim Exercise of Written
+claim Exercise of Written as "CALL"
```

```console
$ vow check wrong.vow
wrong.vow:10:1: Another state can become a `Written` any number of times, so `Exercise` can't have one name. Leave out `as`.
```

Without `as`, the name of the token is a hash of the UTxO that was spent to create the state. A UTxO is spent once,
so each option has its own name, and `Written` keeps it in its datum. People see that hash in their wallets. For a
right that ends in a month, this is fine.

Leaving out the name has another use. Say that Dana writes a lending contract, and wants to accept the shares of
any vault as collateral, also of those that open next year. If they all come from one script, they all have
the policy that she knows. If each has its own script, her contract has never heard of the new ones, and can't
tell them from Mallory's.

> **Decision: a name is for a state that stands alone.** Give it one when people will look at the token for years,
> and nobody needs to recognize the next pool. It is also cheaper, by 3,000 to 5,000 lovelace in each action of the
> vault, since the long hash is in every transaction otherwise. Leave it out when a contract creates the
> state, or has to trust states that don't exist yet.

## Offering a choice

A writer may want to offer several terms and let the buyer choose. `type` declares a record, and `t in menu`
picks an element of a list:

```vow
# menu.vow
protocol Call

type Terms(premium: Money, strike: Price, until: Time)

state Listed(writer: Party, give: Asset, menu: List<Terms>)
  holds give, staked by writer

state Written(writer: Party, give: Asset, strike: Price, until: Time)
  holds give, staked by writer, where written.give == Exercise.supply

claim Exercise of Written

cancel by writer
  listed -> writer : rest

buy(t in menu) by anyone, before t.until
  anywhere -> writer : t.premium
  listed becomes written(writer, give, t.strike, t.until)
  written -> anywhere : listed.give Exercise

exercise(n) by anyone, before until
  anywhere -> written : n Exercise
  anywhere -> writer : n * strike, rounding for writer
  written -> anywhere : n give

lapse by writer, after until
  written -> writer : rest

promise covered: anyone can exercise(n)
```

```
# menu.journey
alice creates listed(alice, Gold, [Terms(5 Usd, 3/2 Usd, 5000), Terms(3 Usd, 2 Usd, 9000)]) holding 1_000 Gold as offer
at 100 to 200: bob buy(1) on offer as option
at 6000 to 6100: bob exercise(1_000) on option
```

```console
$ vow check menu.vow
covered: proved

$ vow play menu.vow menu.journey
Written 1_019 bytes, Listed 650 bytes
line 2: fee 182_397, 614 bytes, cpu 0, mem 0
line 3: fee 244_180, 1_200 bytes, cpu 49_663_709, mem 127_956
line 4: fee 209_450, 762 bytes, cpu 21_201_951, mem 64_583
  NEVER USED: Written exercise
  NEVER USED: Written lapse
  NEVER USED: Listed cancel
total fee 636_027
```

Positions start at zero. Bob picks the second offer with `buy(1)`, so he pays 3 Usd and can still
exercise at 6000. The redeemer holds the position and the script reads just that element. A list
can be empty, so a promise that anyone can buy from an arbitrary menu would need more evidence.

## Try it

By mistake, `buy` issues two claims for each unit of Gold. Which promises fail? Predict before you look.

<details>
<summary>Answer</summary>

```diff
# wrong.vow, from option.vow
 buy by anyone, before until
   anywhere -> writer : premium
   listed becomes written(writer, give, strike, until)
-  written -> anywhere : listed.give Exercise
+  written -> anywhere : 2 * listed.give Exercise
```

```console
$ vow check wrong.vow
covered: proved
apart: proved
back: proved
paid: proved
sole: proved
```

All five promises still hold. They describe the rights of people who already have a `Written`
option. The minting policy still demands one claim per unit of Gold. For a nonempty listing, the
two scripts can no longer agree on the new state. And someone can still create a fully backed
`Written` directly. None of those five promises says a buyer can get there from a listing.

Take Alice's exact offer of 1,000 Gold. Predict which script will refuse it. Run just the purchase
so a later attempt to exercise a missing option doesn't obscure the result.

```console
$ head -3 option.journey > buy.journey

$ vow play wrong.vow buy.journey
Written 1_019 bytes, Listed 647 bytes
line 2: fee 177_601, 505 bytes, cpu 0, mem 0
line 3: fee 241_756, 1_159 bytes, cpu 47_881_780, mem 120_217  UNEXPECTED: rejected by Written script
  NEVER USED: Written exercise
  NEVER USED: Written last exercise
  NEVER USED: Written lapse
  NEVER USED: Written buy
  NEVER USED: Listed cancel
  NEVER USED: Listed buy
total fee 419_357
```

The `Listed` script accepts the payment and the output with 2,000 claims issued. The `Written`
policy reads 1,000 Gold backing them and refuses to mint. Both quantities are far below the supply
limit. We can isolate the disagreement by writing a promise for this size of listing.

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
sold: proved for every `Listed` that passes its test

$ vow check wrong.vow | grep sold
sold: NOT PROVED for buy, for example with listed.strike.den = 1, listed.until = 1, listed.give = 1000, a transaction valid from 0 to 1.
```

Now generalize. What is the largest listing the correct protocol can sell? The state must keep
a majority of 2⁶³ − 1 claims, so at most 2⁶² − 1 can go to the buyer.

```diff
# capped.vow, from option.vow
-promise sold: anyone can buy when listed.give == 1000
+promise sold: anyone can buy when listed.give <= 4_611_686_018_427_387_903
```

```console
$ vow check capped.vow | grep sold
sold: proved for every `Listed` that passes its test
```

> **Inside the compiler.** To prove `sold`, the checker expresses the new state's balances, fields
> and supply in terms of the listing and the purchase. It must prove the checks of both the spending
> script and the minting policy for that *same output*. Proving that some well-backed option could
> be minted somewhere would tell this buyer nothing.

</details>

Next: [States that belong to a state](09-belonging.md)
