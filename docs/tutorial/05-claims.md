# 5. Shares of a pool

Many people put Gold in a common pool. Each gets shares, and can take their part out at any time.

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

- A **claim** is a token that a state issues and takes back. Issuing shares sends them out of the pool.
  Redeeming shares returns them. `share.supply` counts only those outside the pool.
- `as share_name` gives the token the name that people see in their wallets. It is a parameter, of type `Bytes`,
  because a vault for Gold and one for Usd need different names. Alice's journey below picks `"vGOLD"`. The contract
  itself says `share`, an asset like `asset`. A name that never changes can be written in place: `as "vGOLD"`.
- `new pool` creates the state. In the same action, later flows call it `pool`. Without `new`, `pool` is one that
  already exists. A `Box` or a `Sale` needed no action to create it: no script runs then, so nothing would check
  one. Creating a pool mints its shares, so the minting policy runs, and `open` says what it checks. Anyone
  can still put Gold at the pool's address by hand, but without the shares no script takes it for a pool.
- The Gold of a `deposit` comes from `anywhere`, and the shares go `anywhere`. Bob can bring the Gold while the
  shares go to Carol. The script counts only what enters and leaves the pool.
- `redeem` is `by anyone`. Whoever returns a share had it, and that is all the proof that is needed.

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

$ vow play vault.vow vault.journey
Pool 643 bytes
line 5: fee 197_448, 666 bytes, cpu 14_646_244, mem 35_722
line 6: fee 197_223, 653 bytes, cpu 19_007_599, mem 36_298
line 7: fee 218_739, 1_142 bytes, cpu 19_009_556, mem 36_298
line 8: fee 214_784, 1_072 bytes, cpu 9_434_909, mem 33_086
total fee 828_194
```

The last transaction returns all shares, and the pool ends there. You didn't have to write that. Alice also
put in the ada that the pool's UTxO needed. Nobody could touch it until now, and the script doesn't check where
it goes: whoever builds the last transaction decides. If the pool is in ada, it counts in `pool.asset`, and Alice
got shares for it.

## The check is the promise

Three people can act on the pool in one transaction. What does the script verify for each of them?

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

Nothing. It checks the total. `net:asset` is the change of the Gold in the pool, and `net:share` is the
number of shares that came back, negative if more went out. The second fact is the whole contract:

    net:share * pool.asset + net:asset * share.supply  >=  0

You can derive it on paper. Say that deposits bring `n` Gold for `q` shares, and withdrawals return `s`
shares for `r` Gold.

    deposit      q * asset   <=  n * supply
    redeem       r * supply  <=  s * asset
    ----------------------------------------------------------
    their sum    (s - q) * asset + (n - r) * supply  >=  0

Try line 7. Deposits total 1,600 Gold, Alice takes out 1,000, and the opening price is one Gold
per share. The script sees `net:asset = 600` and `net:share = -600`. The two terms cancel.

The script can't see `n`, `q`, `r` or `s`, or who brought and took what. It sees `n - r` and `s - q`, the net
changes, and that is all it needs. Now write the promise `fair` as "the share price afterwards is at least
the price before", and multiply out the divisions. You get the same line. For this contract, *the script
checks the promise*, and three limits on the number of shares.

> **Inside the compiler.** Eliminating unknown amounts from inequalities is an old method, Fourier-Motzkin
> elimination. It is exact here: numbers `n`, `q`, `r` and `s` exist for a net change if and only if the
> inequality holds. So a proof about this one inequality covers any number of people. There is no induction
> over a list of actions, and no list in the redeemer.

You can see that the check is about the net effect if you add an action that only gives:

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

The name of the rule changed and nothing else. The script already accepted gifts. When you write a contract
by hand, it is easy to believe that what you did not write is impossible. The rules show what the script
really accepts.

## The two classic mistakes

One share per unit of Gold looks natural:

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
```

It works until the pool earns something. Then a share is worth more than one unit, and new shares are too
cheap. Play it on paper with small numbers. Alice opens with 1 Gold and 1 share, then gives the pool
9 Gold for free. Bob deposits 10 Gold. At the old price he should get 1 share. The broken contract
hands him 10, leaving Alice with a claim worth only 20/11 Gold.

The compiler's example is smaller still. The only share is worth 2 Gold. Someone buys another for 1 Gold, and
now each is worth 1.50.

The second mistake is rounding the wrong way:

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
```

> **Decision: rounding can still cost a depositor.** With a high share price, a small deposit can buy zero
> shares. On chains with accounts this is the *inflation attack*: someone raises the price just before a
> victim's deposit runs. Here, the wallet knows the exact result before anyone signs. If the pool changes in
> between, the transaction fails. So Vow protects the pool, which can't refuse, and leaves people to
> look at what they sign. A wallet should show it to them.

## How a pool proves that it is genuine

Anyone can lock Gold at the address of the vault, with any datum. So how does a script know that a pool is
real? The usual answer is an authentication token, minted once and kept in the UTxO. A separate share policy would mint
on deposits and burn on withdrawals.

Vow does both with one token. When a pool is created, *all* the shares that will ever exist are minted into
it: 2^63 - 1 of them. Issuing shares moves some out. `share.supply` is what the pool no longer holds.

What if Mallory opens a second pool with the same script? She would get as many `vGOLD` as Alice's pool has, and
nobody could tell them apart. So this script only ever opens one. When Alice compiles it, one of her own UTxOs is
written into it, and `open` has to spend that one. Only she can, and only once. `by anyone` means that `open` asks
for no other approval.

The facts about the supply are now clear. `-1 + final share.supply >= 0` says that shares remain. When all
of them return, the pool ends, and another rule applies, `last deposit + redeem`, which `head` cut off here.

The first fact is there to stop a thief. To see how, follow one sale, with small numbers: say that only 100
shares exist. The pool holds 80 of them, so 20 are out in people's wallets. It also holds 600 Gold, so each of
those 20 is worth 600 / 20 = 30 Gold.

Carol has 5 shares and wants to sell them. Their value changes whenever the vault earns something, and she doesn't
want to update her price each time. So she locks them in a sale contract that asks the vault: it reads the pool as a
reference input, and computes the price of a share as we just did. An honest buyer pays 5 × 30 = 150 Gold.

Mallory, the dishonest agent of chapter 2, is back. She wants Carol's shares for almost nothing. She can't lower
the price in the real pool, as `fair` promises. But Carol's contract only knows the pool that the buyer shows to
it. So she makes a fake one, in which shares look worthless:

1. She buys one real share, for 30 Gold. She now has the token that is supposed to prove that a pool is real.
2. She sends it to the vault's address, with 1 Gold. Nobody can stop her, because no script runs when a UTxO is
   created. It looks like a very poor pool: it holds 1 share, so the other 99 seem to be out, for 1 Gold in all.
3. She buys from Carol, and shows this fake as the pool. Each share seems to be worth 1 / 99 Gold, so
   the contract lets her have all 5 for 1 Gold.

The 5 shares are real. Mallory redeems them at the real pool for 150 Gold, and Carol has lost them.

The mistake was to trust a single share, which anyone can buy. What can Mallory not buy? *More than half* of them.
The vault never lets more than 49 of the 100 out. Even if she bought every share that people have, she couldn't put 51
in her fake. So Carol's contract should ask for a pool with at least 51 shares, and only the real one has them.

This works because the vault keeps its side of the deal, before and after each action. The first fact is the check
before, `4611686018427387903 - share.supply >= 0`, and the last one is the check after: at most half of the shares
are out. The compiler leaves one out only when another check implies it. Keeping them in costs nobody anything:
they are shares that nobody bought, and they give no right to any Gold.

> **Decision: shares are never minted after the start.** This saves one script execution and about 70 bytes
> in every action, and no other token is needed. It has costs that you should know. An explorer shows a
> supply of 2^63 - 1, whatever is really in circulation. And once the last share returns, this vault is over for
> good: a new one has another script, so its `vGOLD` is another token.
>
> There is also a limit: at most 2^62 - 1 shares can be out at once, about 4.6 × 10^18. Here a share never costs
> less than one unit of Gold, so only a pool with more units than that could reach it. All the ada there can ever
> be is 100 times less, in lovelace. A pool that can lose money comes closer, because its shares get cheaper and
> a deposit buys more of them. At the limit, deposits are refused until someone withdraws. It never blocks a withdrawal.

## Try it

Set a launch time on `open`. Which script can enforce it when there is no pool input yet?

```diff
# launch.vow, from vault.vow
-open(n) by anyone
+open(n) by anyone, after 5000
```

```diff
# launch.journey, from vault.journey
-alice open(1_000_000) as vault
+at 5000 to 5100: alice open(1_000_000) as vault
```

```console
$ vow play launch.vow launch.journey | head -2
Pool 683 bytes
line 5: fee 198_642, 672 bytes, cpu 14_588_830, mem 41_511
```

```
# early.journey
given asset = Gold
given share_name = "vGOLD"

at 4900 to 5000: alice open(1_000_000) as vault
```

```console
$ vow play launch.vow early.journey | head -2
Pool 683 bytes
line 5: fee 198_078, 672 bytes, cpu 11_638_609, mem 35_428  UNEXPECTED: rejected by Pool script
```

The minting policy sees the lower bound, even on the first transaction. The second journey
still expects success, so opening early produces `UNEXPECTED`. Now change the exits.

1. The pool should take a fee of 1% on withdrawals. Change `redeem`. Which promise could break? To repair
   it, you may need `when`, which limits a promise to states in which a condition holds: `anyone can
   redeem(s) when s < share.supply`.
2. Write a promise that says that only deposits and withdrawals change the number of shares. `only a, b move
   x` is the form.

<details>
<summary>Answers</summary>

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
```

The fee stays in the pool, so the price of the remaining shares rises, and `fair` holds. But `exit` is not
proved, and the example shows why. Redeeming the only share would pay out `floor(1 × 99/100) = 0` Gold. The
last unit would remain with no share giving a right to it. A pool only ends when it is empty, so this
withdrawal is refused.

Whoever is last can't return their last share. One way out is an action of their own, without the fee:

```vow
# fee.vow, continued
last(s) by anyone, alone
  require s == share.supply
  anywhere -> pool : s share
  pool -> anywhere : rest

promise out: anyone can last(s) when s == share.supply
```

```console
$ vow check fee.vow
fair: proved
exit: NOT PROVED for deposit + redeem, for example with `redeem` moving 0, share.supply = 1, redeem.s = 1, pool.asset = 1, a transaction valid from 0 to 1.
steady: NOT PROVED for last, for example with share.supply = 1, pool.asset = 1, last.s = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
out: proved
```

`exit` still fails, as it should: it speaks of every withdrawal, also of the last. Add `when s <
share.supply` to it. And `steady` fails now, because `last` changes the supply too. It has done its job: it
told you that the list of ways in and out has grown.

```diff
# exits.vow, from fee.vow
-promise exit: anyone can redeem(s)
-promise steady: only deposit, redeem move share.supply
+promise exit: anyone can redeem(s) when s < share.supply
+promise steady: only deposit, redeem, last move share.supply
```

```console
$ vow check exits.vow
fair: proved
exit: proved
steady: proved
out: proved
```

The two `can` promises now cover every positive return up to the outstanding supply. The last
holder pays no fee. A holder who can buy up all the shares can use that exception too.

</details>

Next: [Everyone at once](06-together.md)
