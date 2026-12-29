# 5. Shares of a pool

Many people put Gold in a common pool. Each gets shares, and can take their part out at any time.

```vow
# vault.vow
protocol Vault(asset: Asset)

state Pool holds asset
claim Share of Pool

open(n) by anyone
  anywhere -> new pool : n asset
  pool -> anywhere : n Share

deposit(n) by anyone
  anywhere -> pool : n asset
  pool -> anywhere : n * Share.supply / pool.asset Share, rounding for pool

redeem(s) by anyone
  anywhere -> pool : s Share
  pool -> anywhere : s * pool.asset / Share.supply asset, rounding for pool

promise fair: never lowers pool.asset / Share.supply
promise exit: anyone can redeem(s)
```

- A **claim** is a token that a state issues and takes back. Issuing shares sends them out of the pool.
  Redeeming shares returns them. `Share.supply` counts only those outside the pool.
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
Pool 652 bytes
line 4: fee 202_413, 770 bytes, cpu 14_362_685, mem 40_479
line 5: fee 201_289, 733 bytes, cpu 22_450_631, mem 39_107
line 6: fee 223_861, 1_246 bytes, cpu 22_454_545, mem 39_107
line 7: fee 216_055, 1_096 bytes, cpu 9_667_529, mem 34_182
total fee 843_618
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
  fact 4611686018427387903 - Share.supply >= 0
  fact net:Share * pool.asset + Share.supply * net:asset >= 0
  fact -1 + final Share.supply >= 0
  fact 4611686018427387903 - final Share.supply >= 0
  change asset: net:asset
  change Share: net:Share
```

Nothing. It checks the total. `net:asset` is the change of the Gold in the pool, and `net:Share` is the
number of shares that came back, negative if more went out. The second fact is the whole contract:

    net:Share * pool.asset + Share.supply * net:asset  >=  0

You can derive it on paper. Say that deposits bring `n` Gold for `q` shares, and withdrawals return `s`
shares for `r` Gold.

    deposit      q * asset   <=  n * supply
    redeem       r * supply  <=  s * asset
    ----------------------------------------------------------
    their sum    (s - q) * asset + (n - r) * supply  >=  0

Try line 6. Deposits total 1,600 Gold, Alice takes out 1,000, and the opening price is one Gold
per share. The script sees `net:asset = 600` and `net:Share = -600`. The two terms cancel.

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
  fact 4611686018427387903 - Share.supply >= 0
  fact net:Share * pool.asset + Share.supply * net:asset >= 0
  fact -1 + final Share.supply >= 0
  fact 4611686018427387903 - final Share.supply >= 0
  change asset: net:asset
  change Share: net:Share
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
-  pool -> anywhere : n * Share.supply / pool.asset Share, rounding for pool
+  pool -> anywhere : n Share
```

```console
$ vow check wrong.vow
fair: NOT PROVED for deposit + redeem, for example with redeem.s = 0, Share.supply going from 1 to 2, pool.asset going from 2 to 3, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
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
   anywhere -> pool : s Share
-  pool -> anywhere : s * pool.asset / Share.supply asset, rounding for pool
+  pool -> anywhere : s * pool.asset / Share.supply asset, rounding for anywhere
```

```console
$ vow check wrong.vow
fair: NOT PROVED for deposit + redeem, for example with Share.supply going from 2 to 1, pool.asset going from 3 to 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
exit: NOT PROVED for deposit + redeem, for example with Share.supply = 2, redeem.s = 1, pool.asset = 1, `redeem` moving 1, a transaction valid from 0 to 1.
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
it: 2^63 - 1 of them. Issuing shares moves some out. `Share.supply` is what the pool no longer holds.

The facts about the supply are now clear. `-1 + final Share.supply >= 0` says that shares remain. When all
of them return, the pool ends, and another rule applies, `last deposit + redeem`, which `head` cut off here.

The first fact is about safety. `4611686018427387903 - Share.supply >= 0` means that the pool holds more
than half of its shares. At most half can be out at once, so nobody else can hold as many, and nobody can fake
a pool.

> **Decision: shares are never minted after the start.** This saves one script execution and about 70 bytes
> in every action, and no other token is needed. It has costs that you should know. An explorer shows a
> supply of 2^63 - 1, whatever is really in circulation. And the token name comes from the reference of an input
> spent to create the pool, so it can't be called `vGOLD`. For a token that people see in their wallets, that
> is a real loss.
>
> There is also a limit: at most 2^62 - 1 shares can be out at once, about 4.6 × 10^18. Here a share never costs
> less than one unit of Gold, so only a pool with more units than that could reach it. All the ada there can ever
> be is 100 times less, in lovelace. A pool that can lose money comes closer, because its shares get cheaper and
> a deposit buys more of them. At the limit, deposits are refused until someone withdraws. It never blocks a withdrawal.

> **Inside the compiler.** An earlier version let all shares go out. An adversary opened a pool of a
> worthless asset, took all its shares, and put them back at the vault's address next to a datum of their
> choice. That made a perfect fake. The rule about half closed it. The proof that most shares stay is part
> of every action, and can be left out only when another check implies it.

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
line 4: fee 203_535, 776 bytes, cpu 15_473_569, mem 45_912
```

```
# early.journey
given asset = Gold

at 4900 to 5000: alice open(1_000_000) as vault
```

```console
$ vow play launch.vow early.journey | head -2
Pool 683 bytes
line 4: fee 202_954, 776 bytes, cpu 12_471_206, mem 39_597  UNEXPECTED: rejected by Pool script
```

The minting policy sees the lower bound, even on the first transaction. The second journey
still expects success, so opening early produces `UNEXPECTED`. Now change the exits.

1. The pool should take a fee of 1% on withdrawals. Change `redeem`. Which promise could break? To repair
   it, you may need `when`, which limits a promise to states in which a condition holds: `anyone can
   redeem(s) when s < Share.supply`.
2. Write a promise that says that only deposits and withdrawals change the number of shares. `only a, b move
   x` is the form.

<details>
<summary>Answers</summary>

```diff
# fee.vow, from vault.vow
 redeem(s) by anyone
   anywhere -> pool : s Share
-  pool -> anywhere : s * pool.asset / Share.supply asset, rounding for pool
+  pool -> anywhere : s * pool.asset * 99 / (Share.supply * 100) asset, rounding for pool

 promise exit: anyone can redeem(s)
+promise steady: only deposit, redeem move Share.supply
```

```console
$ vow check fee.vow
fair: proved
exit: NOT PROVED for deposit + redeem, for example with `redeem` moving 0, Share.supply = 1, redeem.s = 1, pool.asset = 1, a transaction valid from 0 to 1.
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
  require s == Share.supply
  anywhere -> pool : s Share
  pool -> anywhere : rest

promise out: anyone can last(s) when s == Share.supply
```

```console
$ vow check fee.vow
fair: proved
exit: NOT PROVED for deposit + redeem, for example with `redeem` moving 0, Share.supply = 1, redeem.s = 1, pool.asset = 1, a transaction valid from 0 to 1.
steady: NOT PROVED for last, for example with Share.supply = 1, pool.asset = 1, last.s = 1, a transaction valid from 0 to 1. `vow counterexample` gives a transaction that does it.
out: proved
```

`exit` still fails, as it should: it speaks of every withdrawal, also of the last. Add `when s <
Share.supply` to it. And `steady` fails now, because `last` changes the supply too. It has done its job: it
told you that the list of ways in and out has grown.

```diff
# exits.vow, from fee.vow
-promise exit: anyone can redeem(s)
-promise steady: only deposit, redeem move Share.supply
+promise exit: anyone can redeem(s) when s < Share.supply
+promise steady: only deposit, redeem, last move Share.supply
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
