# 5. Shares of a pool

A group of friends put 1,000 Gold in a common pool, and got one share for each. The pool has done well, and now
holds 1,500 Gold. Bob wants to join with 300 Gold. How many shares should he get?

Not 300. There would be 1,300 shares for 1,800 Gold, so his part would be worth 415 Gold. He would have taken 115
from the others, just by joining. Each share is worth 1.50 Gold now, so 300 Gold should buy 200 shares. In the same
way, if Carol leaves and returns 100 shares, she should get 150 Gold.

Up to now, each state belonged to one person. From here on, many people have something in the same one, and they
don't know or trust each other. In this chapter we'll build this pool, find out how one check protects everybody in
it, and see how a script can tell the real pool from a fake.

```vow
# vault.vow
protocol Vault(asset: Asset, share_name: Bytes)

state Pool holds asset
claim share of Pool as share_name

open(n) by anyone
  anywhere -> new pool : n asset
  pool -> anywhere : n share

deposit(n) by anyone
  anywhere -> pool : n asset
  pool -> anywhere : n * share.supply / pool.asset share, rounding for pool

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s * pool.asset / share.supply asset, rounding for pool

promise fair: never lowers pool.asset / share.supply
promise exit: anyone can redeem(s)
```

The new idea is in the line that starts with `claim`. A **claim** is a token that a state gives out and takes back.
Here it is a share of the pool. `share.supply` is the number of shares that people have. `as share_name` is the name
that they see in their wallets. It is a parameter, because a vault for Gold and one for Usd need different names,
and Alice will call hers `vGOLD`.

Now read the actions with Bob's numbers. In `deposit`, `n` is 300 Gold, the supply is 1,000 and the pool has 1,500.
So he gets 300 × 1,000 / 1,500 = 200 shares. In `redeem`, Carol returns 100 shares and gets 100 × 1,500 / 1,000 =
150 Gold.

Why can `anyone` redeem? Because whoever returns a share must have had it. The token is the proof, so there is no
need to know who they are. This also means that shares can be sold, or given away, and the pool doesn't have to
know.

`open` creates the pool, and that is what `new pool` says. In the chapters before, creating a state needed no
action, because no script runs then. Here one does. The shares are tokens that have to be minted, so a minting
policy runs, and it checks what `open` says. Of course, anyone can still send some Gold to the pool's address. But
without the shares, no script will take that for a pool.

```
# vault.journey
given asset = Gold
given share_name = "vGOLD"

alice open(1_000_000) as vault
bob deposit(500_000) on vault
bob deposit(700) on vault, carol deposit(900) on vault, alice redeem(1_000) on vault
bob redeem(500_700) on vault, carol redeem(900) on vault, alice redeem(999_000) on vault
```

```console
$ vow check vault.vow
fair: proved
exit: proved
The scripts of `Vault` only work if `share_name` has 1 to 31 bytes.

$ vow play vault.vow vault.journey
Pool 671 bytes
line 5: fee 197_957, 666 bytes, cpu 14_902_812, mem 36_950
line 6: fee 197_792, 653 bytes, cpu 19_414_266, mem 38_358
line 7: fee 219_308, 1_142 bytes, cpu 19_418_180, mem 38_358
line 8: fee 215_263, 1_072 bytes, cpu 9_585_008, mem 33_918
total fee 830_320
```

`fair` is the promise for those who stay: whatever the others do, the price of a share never falls. `exit` is for
those who want to leave: they always can.

The last line is about `share_name`. We never said what it is, so the compiler proves this for every name that can exist. On
Cardano, a token can't have a name of more than 32 bytes, and the compiler needs one of them for itself. If Alice
chose a longer one, `vow play` would refuse her journey.

In the last line of the journey, everybody leaves. The pool then ends, although no action says so: a pool without
shares and without Gold would be of no use to anyone. There is still the ada that Alice had to put in, because every
UTxO needs some. It couldn't be touched until now, and the script doesn't check where it goes. Whoever builds the
last transaction decides.

## One check for everybody

In line 7, three people used the pool in one transaction. What does the script check for each of them?

```console
$ vow rules vault.vow | head -8
Pool: deposit + redeem
  no hints
  fact 4611686018427387903 - share.supply >= 0
  fact net:share * pool.asset + net:asset * share.supply >= 0
  fact -1 + final share.supply >= 0
  fact 4611686018427387903 - final share.supply >= 0
  change asset: net:asset
  change share: net:share
```

Nothing! There is one rule for `deposit + redeem`, and it doesn't mention anyone. It only looks at how much the pool
has changed. The important fact is the second one:

    net:share * pool.asset + net:asset * share.supply  >=  0

`net:asset` is how much Gold came in, and `net:share` is how many shares came back. They are negative if more went
out.

Try it with Bob and Carol from the beginning. He brings 300 Gold and she takes 150, so `net:asset` is 150. He gets
200 shares and she returns 100, so `net:share` is -100. The pool had 1,500 Gold and 1,000 shares:

    -100 * 1,500  +  150 * 1,000  =  0

That is just enough. If Bob had asked for one more share, the result would be negative, and the script would refuse.

Is this enough for *any* number of people? Use letters instead. Say that all deposits together bring `n` Gold for
`q` shares, and that all withdrawals together return `s` shares for `r` Gold. If each group is treated correctly,
then:

    deposit      q * asset   <=  n * supply
    redeem       r * supply  <=  s * asset
    ----------------------------------------------------------
    their sum    (s - q) * asset + (n - r) * supply  >=  0

`s - q` is `net:share`, and `n - r` is `net:asset`. So the sum is exactly what the script checks. It can't see who
brought what, and it doesn't have to.

There is something else about this line. Write the promise `fair` as "the price of a share afterwards is at least
the price before", and multiply until no division is left. You get the same line again. So in this contract, the
script simply checks the promise. The other facts are about the number of shares, and we'll need them soon.

> **Inside the compiler.** We went from the two actions to their sum. The compiler also has to be sure of the way
> back: whenever the sum is fine, there are amounts `n`, `q`, `r` and `s` that make each action fine. The method
> that it uses, Fourier-Motzkin elimination, guarantees this. So one proof about one inequality is enough for any
> number of people, and the redeemer doesn't need a list of who does what.

## What the script allows without telling you

Say that someone wants to make a present to the pool. Let's add an action for this:

```diff
# gift.vow, from vault.vow
+gift(n) by anyone
+  anywhere -> pool : n asset
```

```console
$ vow rules gift.vow | head -8
Pool: deposit + redeem + gift
  no hints
  fact 4611686018427387903 - share.supply >= 0
  fact net:share * pool.asset + net:asset * share.supply >= 0
  fact -1 + final share.supply >= 0
  fact 4611686018427387903 - final share.supply >= 0
  change asset: net:asset
  change share: net:share
```

Compare it with the rule above. It has another name, and everything else is the same. The script accepted presents
all along! It makes sense, because someone who brings Gold and asks for no shares only makes the others richer.

When you write a contract, it is easy to believe that what you didn't write is impossible. A script only refuses
what fails its checks. So if you want to know what is possible, read the rules, and not only the source.

## Two mistakes that others have made

What if we do give one share for each Gold, as in the question at the beginning? It looks natural, and works as long
as the pool hasn't earned anything:

```diff
# wrong.vow, from vault.vow
 deposit(n) by anyone
   anywhere -> pool : n asset
-  pool -> anywhere : n * share.supply / pool.asset share, rounding for pool
+  pool -> anywhere : n share
```

```console
$ vow check wrong.vow
fair: NOT PROVED for deposit + redeem, for example with redeem.s = 0, share.supply going from 1 to 2, pool.asset going from 2 to 3, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
exit: proved
The scripts of `Vault` only work if `share_name` has 1 to 31 bytes.
```

The example is the smallest pool in which this goes wrong. There is one share, and it is worth 2 Gold. Someone buys
another one for 1 Gold. Now there are 3 Gold for two shares, so each is worth 1.50, and the first owner has lost
half a Gold.

The second mistake is to round in favor of the person who leaves:

```diff
# wrong.vow, from vault.vow
 redeem(s) by anyone
   anywhere -> pool : s share
-  pool -> anywhere : s * pool.asset / share.supply asset, rounding for pool
+  pool -> anywhere : s * pool.asset / share.supply asset, rounding for anywhere
```

```console
$ vow check wrong.vow
fair: NOT PROVED for deposit + redeem, for example with share.supply going from 2 to 1, pool.asset going from 3 to 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
exit: NOT PROVED for deposit + redeem, for example with share.supply = 2, redeem.s = 1, pool.asset = 1, `redeem` moving 1, a transaction valid from 0 to 1.
The scripts of `Vault` only work if `share_name` has 1 to 31 bytes.
```

Two shares are worth 3 Gold together, so each is worth 1.50. Someone returns one, and gets 2 Gold because of the
rounding. The other share is now worth only 1.

`exit` fails too, with 1 Gold for two shares. The first person who leaves would get all of it, and the other would
have a share of nothing. The script doesn't let a pool get into this state, so it refuses, and the first person is
stuck as well.

> **Decision: rounding can still cost a depositor.** Rounding for the pool protects those who are in it. What about
> someone who joins? If a share is worth 1,000 Gold and you deposit 999, you get zero shares for it. On chains with
> accounts, thieves provoke this: they raise the price of a share just before your deposit runs. It is known as the
> *inflation attack*. On Cardano, your wallet knows the exact result before you sign, and if the pool changes in the
> meantime, your transaction fails. So Vow protects the pool, which can't refuse a bad deal, and leaves it to you to
> look at what you sign. Wallets should show it.

## How a pool proves that it is genuine

Alice's friends trust the pool because they know which one it is. But a script doesn't know. Anyone can send Gold to
the address of the vault, with any datum they like, and it will look like a pool. How can a script tell the real
one?

The usual answer is an authentication token: you mint one token, only once, and keep it in the UTxO. Whoever has
this token is the real pool. Then you need a second policy for the shares, which mints some at each deposit and
burns some at each withdrawal.

Vow uses the shares for both. When the pool is created, *all* the shares that will ever exist are minted into it,
2^63 - 1 of them. A deposit moves some of them out, and a withdrawal moves them back. So nothing is minted or burned
in between, and `share.supply` is simply what the pool doesn't have any more.

But what if Mallory opens a second pool with the same script? She would get as many `vGOLD` as Alice's pool has, and
nobody could tell them apart. So this script only ever opens one. When Alice compiles it, one of her own UTxOs is
written into it, and `open` has to spend that one. Only she can do that, and only once.

Now the shares can prove that a pool is real. But it takes some care, and that is what the first fact of the rule is
for, `4611686018427387903 - share.supply >= 0`. It is there to stop a thief. To see how, let's follow one sale, with
small numbers. Say that only 100 shares exist. The pool holds 80 of them, so 20 are out in people's wallets. It also
holds 600 Gold, so each of those 20 is worth 600 / 20 = 30 Gold.

Carol has 5 shares and wants to sell them. Their value changes whenever the vault earns something, and she doesn't
want to update her price each time. So she locks them in a sale contract that asks the vault: it reads the pool as a
reference input, and computes the price of a share as we just did. An honest buyer pays 5 × 30 = 150 Gold.

Mallory, the dishonest agent of chapter 2, is back. She wants Carol's shares for almost nothing. She can't lower the
price in the real pool, as `fair` promises. But Carol's contract only knows the pool that the buyer shows to it. So
she makes a fake one, in which shares look worthless:

1. She buys one real share, for 30 Gold. She now has the token that is supposed to prove that a pool is real.
2. She sends it to the vault's address, with 1 Gold. Nobody can stop her, because no script runs when a UTxO is
   created. It looks like a very poor pool: it holds 1 share, so the other 99 seem to be out, for 1 Gold in all.
3. She buys from Carol, and shows this fake as the pool. Each share seems to be worth 1 / 99 Gold, so the contract
   lets her have all 5 for 1 Gold.

The 5 shares are real. Mallory redeems them at the real pool for 150 Gold, and Carol has lost them.

The mistake was to trust a single share, which anyone can buy. What can Mallory not buy? *More than half* of them.
The vault never lets more than 49 of the 100 out. Even if she bought every share that people have, she couldn't put
51 in her fake. So Carol's contract should ask for a pool with at least 51 shares, and only the real one has them.

This works because the vault keeps its side of the deal, before and after each action. The first fact is the check
before, `4611686018427387903 - share.supply >= 0`, and the last one is the check after: at most half of the shares
are out. The compiler leaves one out only when another check implies it. Keeping them in costs nobody anything: they
are shares that nobody bought, and they give no right to any Gold.

> **Decision: shares are never minted after the start.** This saves one script execution and about 70 bytes in every
> action, and no other token is needed. It has costs that you should know. An explorer shows a supply of 2^63 - 1,
> whatever is really in circulation. And once the last share returns, this vault is over for good: a new one has
> another script, so its `vGOLD` is another token.
>
> There is also a limit: at most 2^62 - 1 shares can be out at once, about 4.6 × 10^18. Here a share never costs
> less than one unit of Gold, so only a pool with more units than that could reach it. All the ada there can ever be
> is 100 times less, in lovelace. A pool that can lose money comes closer, because its shares get cheaper and a
> deposit buys more of them. At the limit, deposits are refused until someone withdraws. It never blocks a
> withdrawal.

## Try it

1. The vault should open to the public on a certain day, so `open` shouldn't be possible before time 5000. There is
   no pool yet at that moment. Does any script check this? Change `open`, and try it with a journey.
2. The pool should keep a fee of 1% on withdrawals. Change `redeem`. Which of the two promises do you expect to
   fail?
3. Write a promise which says that only deposits and withdrawals change the number of shares. The form is
   `only a, b move x`.

<details>
<summary>Answer to 1</summary>

```diff
# launch.vow, from vault.vow
-open(n) by anyone
+open(n) by anyone, after 5000
```

```
# early.journey
given asset = Gold
given share_name = "vGOLD"

rejected at 4900 to 5000: alice open(1_000_000) as vault
at 5000 to 5100: alice open(1_000_000) as vault
```

```console
$ vow play launch.vow early.journey | head -3
Pool 710 bytes
line 5: fee 198_521, 672 bytes, cpu 11_738_751, mem 35_960  rejected by Pool script
line 6: fee 199_136, 672 bytes, cpu 14_845_398, mem 42_739
```

The minting policy checks it. It runs when the shares are minted, which is before any pool exists. For a state
without a claim, like the box in chapter 1, nothing would check it.

</details>

<details>
<summary>Answers to 2 and 3</summary>

```diff
# fee.vow, from vault.vow
 redeem(s) by anyone
   anywhere -> pool : s share
-  pool -> anywhere : s * pool.asset / share.supply asset, rounding for pool
+  pool -> anywhere : s * pool.asset * 99 / (share.supply * 100) asset, rounding for pool

 promise exit: anyone can redeem(s)
+promise steady: only deposit, redeem move share.supply
```

```console
$ vow check fee.vow
fair: proved
exit: NOT PROVED for deposit + redeem, for example with `redeem` moving 0, share.supply = 1, redeem.s = 1, pool.asset = 1, a transaction valid from 0 to 1.
steady: proved
The scripts of `Vault` only work if `share_name` has 1 to 31 bytes.
```

The fee stays in the pool, so the shares of the others are worth more after each withdrawal, and `fair` holds. But
`exit` fails, and the example shows why. There is one share left, and 1 Gold. The last person returns their share,
and should get 99% of one Gold, which rounds down to nothing. So the pool would have 1 Gold, and nobody would own
it. The script doesn't allow that, because a pool can only end when it is empty.

It would be the same with a larger amount. Whoever is last always leaves the fee behind, so they can't leave at all!
We need another way out for them, without a fee. After all, there is nobody left to pay it to:

```vow
# fee.vow, continued
close(s) by anyone
  require s == share.supply
  anywhere -> pool : s share
  pool -> anywhere : rest

promise out: anyone can close(s) when s == share.supply
```

```console
$ vow check fee.vow
fair: proved
exit: NOT PROVED for deposit + redeem, for example with `redeem` moving 0, share.supply = 1, redeem.s = 1, pool.asset = 1, a transaction valid from 0 to 1.
steady: NOT PROVED for close, for example with share.supply = 1, pool.asset = 1, close.s = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
out: proved
The scripts of `Vault` only work if `share_name` has 1 to 31 bytes.
```

`out` is a promise with a condition: `when` says for which pools it has to be true. The last holder can always close
the pool.

`exit` still fails, because it speaks of all withdrawals, and so also of the last one. It needs a condition too. And
now `steady` fails as well, because `close` also changes the number of shares. That is good news: somebody added a
way out, and the promise noticed. Let's correct both:

```diff
# exits.vow, from fee.vow
-promise exit: anyone can redeem(s)
-promise steady: only deposit, redeem move share.supply
+promise exit: anyone can redeem(s) when s < share.supply
+promise steady: only deposit, redeem, close move share.supply
```

```console
$ vow check exits.vow
fair: proved
exit: proved
steady: proved
out: proved
The scripts of `Vault` only work if `share_name` has 1 to 31 bytes.
```

Together, `exit` and `out` cover everybody: those who leave while others stay, and the last one. Someone who can buy
all the shares also gets out without paying the fee, but then they only pay it to themselves anyway.

</details>

Next: [Everyone at once](06-together.md)
