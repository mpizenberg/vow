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
  caller -> writer : premium
  listed becomes written(writer, give, strike, until)
  written -> caller : listed.give Exercise

exercise(n) by anyone, before until
  caller -> written : n Exercise
  caller -> writer : n * strike, rounding for writer
  written -> caller : n give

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
covered: NOT PROVED for exercise, for example with exercise.n = 50001, written.give = 25000, Exercise.supply = 4611686018427387903, written.strike.den = 51, payment 0 = 0, written.strike.num = 0, written.until = 100050, a transaction valid from 0 to 50.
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
  caller -> writer : premium
  listed becomes written(writer, give, strike, until)
  written -> caller : listed.give Exercise

exercise(n) by anyone, before until
  caller -> written : n Exercise
  caller -> writer : n * strike, rounding for writer
  written -> caller : n give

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
Written 992 bytes, Listed 603 bytes
line 2: fee 177601, 505 bytes, cpu 0, mem 0
line 3: fee 240649, 1160 bytes, cpu 46267727, mem 120734
line 4: fee 221920, 1045 bytes, cpu 29560982, mem 61472
line 5: fee 218982, 1043 bytes, cpu 10541062, mem 35841
line 6: fee 203093, 644 bytes, cpu 17248494, mem 56360
  NEVER USED: Written last exercise
  NEVER USED: Listed cancel
total fee 1062245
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
  hints 
  fact 4611686018427387903 - Exercise.supply >= 0
  fact written.until - now.until >= 0
  fact -1 + net:Exercise >= 0
  fact paid:0:written.strike.asset * written.strike.den - net:Exercise * written.strike.num >= 0
  change Exercise: net:Exercise
  change written.give: -net:Exercise
  pays written.strike.asset: paid:0:written.strike.asset
```

There is no such check. The change of `written.give` is `-net:Exercise`, so both sides fall together, and
the compiler proved that. Only the birth of the state checks it:

```console
$ vow rules option.vow | awk -v RS= '/Written: buy/'
Written: buy
  hints 
  fact written.until - now.until >= 0
  fact a real value
  fact a real value
  fact a real value
  fact a real value
  fact a real value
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

The facts called "a real value" check that hashes and names have a possible length. "written.give is not
Exercise" matters more than it looks. If the writer could lock *claims of the option itself*, one balance
would have two names, and every rule about the two would count it twice.

## Two scripts, one transition

`Listed` and `Written` have a script each:

```console
$ vow build option.vow option.journey | grep '"states"' | cut -c 1-100
    { "states": ["Written"], "hash": "b0f635875c01b6c1ff735b4f866f8cc2c271c3bcdadb68af6b177b43", "co
    { "states": ["Listed"], "hash": "bcf43240c61509674c3fee54f93254bb4176af8ead5937e4a5783e18", "cod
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

```console
$ sed 's/^buy by anyone/buy(friend: Party) by anyone/; s/caller -> writer : premium/caller -> friend : premium/' option.vow > wrong.vow; vow check wrong.vow
wrong.vow:15:1: `buy` issues claims, but the script that issues them can't tell whether this payment was made. Only someone whom the old state names can be paid here.
```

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
  caller -> writer : t.premium
  listed becomes written(writer, give, t.strike, t.until)
  written -> caller : listed.give Exercise

exercise(n) by anyone, before until
  caller -> written : n Exercise
  caller -> writer : n * strike, rounding for writer
  written -> caller : n give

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
Written 992 bytes, Listed 622 bytes
line 2: fee 182397, 614 bytes, cpu 0, mem 0
line 3: fee 242859, 1199 bytes, cpu 47220237, mem 123178
line 4: fee 209181, 762 bytes, cpu 22529100, mem 65295
  NEVER USED: Written exercise
  NEVER USED: Written lapse
  NEVER USED: Listed cancel
total fee 634437
```

The redeemer holds the position of the choice, and the script reads that element. It doesn't look at the
others.

## Try it

By mistake, `buy` issues two claims for each unit of Gold. Which promises fail? Predict before you look.

<details>
<summary>Answer</summary>

```console
$ sed 's/: listed.give Exercise/: 2 * listed.give Exercise/' option.vow > wrong.vow; vow check wrong.vow
covered: proved
apart: proved
back: proved
paid: proved
sole: proved
```

None! `Written` requires as many claims as Gold when it is created. So this `buy` is refused every time.
There are no options, and any promise about all of them is true. Nobody is robbed, but the protocol is
useless. Two things catch it. One is a promise that something *can* happen. Here is the same one for the
correct contract, then for the wrong one:

```console
$ echo "promise sold: anyone can buy when listed.give <= 4_611_686_018_427_387_903" > sold; cat option.vow sold > good.vow; vow check good.vow | grep sold
sold: proved for every `Listed` that passes its test

$ cat wrong.vow sold > bad.vow; vow check bad.vow | grep sold
sold: NOT PROVED for buy, for example with listed.strike.den = 4, listed.until = 101, listed.give = 4611686018427387903, a transaction valid from 49 to 100.
```

(The condition is there because at most half of the claims can go out, so nobody can buy more Gold than
that.)

The other is a journey.

The `buy` is refused, so there is no option for the next line:

```console
$ vow play wrong.vow option.journey
option.journey:4:1: There is no state labelled `option`.
```

A proof that nothing bad can happen is worth little for a contract in which nothing can happen. So always
write a journey, and look at every line that says `UNEXPECTED` or `NEVER USED`.

</details>

Next: [States that belong to a state](09-belonging.md)
