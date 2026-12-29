# 14. Decisions to question

You know the language now. This chapter goes through the choices that shape it the most, with what each one
costs. Some follow from evidence. Others are a matter of taste, or of who you think will use Vow. The
[decisions](../decisions.md) have the measurements.

## The foundations

**One moment.** Everything else rests on this: totals, netting, proofs for any number of people. Its cost is
that some familiar designs have to be thought through again, as the price in chapter 6. The evidence is
good: 25 protocols, and none needed steps. *What would change it:* a common protocol that can't be stated
without an order.

**No escape hatch.** You can't write a check that Vow has no words for. There is no inline UPLC, no builtin
to call, no general recursion. This is what makes "proved" cover the whole contract. But a protocol that
needs one unusual check can't use Vow at all. `Stealth` shows what happens then: the check had to become a
part of the language. There is one side door: an `Owner` can be a script in another language, which approves
by running (chapter 10). *Ask yourself* who decides what gets in, and whether a clearly marked "unproved"
check would be better than no contract.

**The compiler writes everything.** Datum layouts and redeemers are derived, and so are token names unless you
choose one. It rules out whole classes of mistakes, and it means that a Vow contract can't follow a standard
that fixes these things. A claim can't be a CIP-68 token, and a programmable token can't be in the CIP-113 registry. *Ask yourself*
whether Vow should be able to speak other people's formats, and at what cost in simplicity.

## Choices that users will notice

**Claims are minted once, all of them** (chapter 5). It is cheaper and proves that a state is genuine. But
explorers show a supply of 2^63 - 1. For a claim that lives a day this is fine. For a share that people hold for
years and trade, it may matter more than 70 bytes in each transaction.

**A name or a shared script** (chapter 8). A claim with a name belongs to the only state that its script will ever
create. Without one, its name is a hash, and other contracts can recognize states that don't exist yet. *Ask
yourself* who will build on your protocol, because you can't change this once it is in use.

**Payments go straight to people** (chapter 2). It saves a transaction for each payment. It leaves a risk
with careless contracts in the same transaction. Vow says so in the output of `vow build`, but will anyone
read it?

**States without claims need a test** (chapter 7). Of the promises in this repository, about a quarter hold
only for states that pass one. A wallet that skips the test loses the guarantee, and nobody will notice. The
alternative costs a script run for each new order. *Ask yourself* whether this should be the choice of each
protocol: one word on a state, to pay for the check on chain.

**No beacon tokens.** The Fallen Icarus protocols can be found by a query for a token. For a Vow
listing without a claim, an indexer searches the script address and filters by datum. If you already
know a pool’s claim, you can also find the pool by its balance of that token.

## Limits that protocols will meet

**One state of a kind in an action** (chapter 12). It keeps scripts small and has prevented bugs. But a
person with a hundred holdings can't join them. For tokens in wallets, this is serious.

**A pool is one UTxO** (chapter 9). Many can act in one transaction, if someone collects their requests. Vow
has no notion of such a request yet, nor a state that is spread over several UTxOs. The design document
lists both as open.

**An `Int` has no asset.** You saw in chapter 2 that a promise notices when a `Money` changes its asset, and
that it can't when the number and the asset are two fields. [`loans`](../../protocols/loans.vow) in this
repository has `asset` and `due` side by side. No action changes `asset`, so it is right, but if one did, no
promise would say so. *Ask yourself* whether the compiler should warn when a flow moves `n asset` and both
are fields.

**No proofs about sums over a list** (chapter 12), because the prover has no induction.

## What is not finished

**Nobody outside has audited it.** Four adversaries attacked the compiler, and each found something. The
last of them found one theft, the last protocol that was written showed another, and writing this tutorial a
third. Expect more.

**There is no library for wallets.** `vow build` says what goes in a redeemer. Someone still has to write
the code that builds the transactions, runs the tests and computes the rounding.

**The step from source to formula is only tested** (chapter 13). An interpreter of the language, written
from the reference alone, was compared with the scripts once, on 731 generated protocols, and found a theft.
It could become a permanent part of `./verify`.

**Contracts can't be upgraded.** The language has no word for it. A state can move to a new protocol only by
an action that gives it back to someone, who then starts again.

## What this tutorial left out

The [reference](../reference.md) also has `Bytes`, the parts of an asset (`asset.policy`, `asset.name`),
`owner.hash`, `Duration`, `let` with parameters, and the exact limits of lists and stored bytes.

## The last lovelace

Alice's gallery wants to buy the Monet from chapter 2 for a public museum. Visitors pledge ada.
If the campaign reaches 100 ada, anyone can send the pot to the museum. Otherwise each holder can
return their pledges for a refund. Paying the museum and buying the painting are separate transactions.
The campaign can't guarantee the museum buys anything.

You're reviewing a one-character change to the [crowdfunding protocol](../../protocols/crowdfunding.vow).
A reviewer says the new version is safe because it never pays the wrong amount and nobody can both
withdraw and refund. Are those the promises you need?

```diff
# galleryfund.vow, from ../protocols/crowdfunding.vow
 withdraw by anyone, after until
-  require Pledge.supply >= goal
+  require Pledge.supply > goal
```

```console
$ grep -E '^  require|^promise' galleryfund.vow
  require Pledge.supply > goal
  require Pledge.supply < goal
promise backed: keeps campaign.money == Pledge.supply
promise refundable: anyone can refund(n) when Pledge.supply < goal
promise delivered: anyone can withdraw when Pledge.supply >= goal
promise exclusive: never withdraw with refund
promise funded: withdraw -> owner : Pledge.supply money
promise sole: only withdraw, refund lower campaign.money
```

Before you run the checker, write a three-row table for the last lovelace. Who can act after the
deadline at 99,999,999, 100,000,000 and 100,000,001 lovelace? Which row would you put in a journey?

<details>
<summary>Review and repair</summary>

| Pledged at the deadline | Refund | Withdraw |
| ---: | --- | --- |
| 99,999,999 | yes | no |
| 100,000,000 | no | no |
| 100,000,001 | no | yes |

At exactly the goal the museum cannot collect and the holders cannot get a refund. No further
contribution can rescue them. The deadline closed that route. See which promise spots the gap.

```console
$ vow check galleryfund.vow
backed: proved
refundable: proved
delivered: NOT PROVED for withdraw, for example with campaign.money = 1, campaign.until = 0, Pledge.supply = 1, campaign.goal = 1, a transaction valid from 0 to 1.
exclusive: proved
funded: proved
sole: proved
```

Now build it. Bob and Carol reach the goal together in the last interval. Dan has no special role.
He should be able to trigger the payout, with the museum receiving every lovelace.

```
# galleryfund.journey
given money = ada

alice open(10_000_000, 100_000_000, 5000, museum) as fund
at 4000 to 5000: bob contribute(50_000_000) on fund, carol contribute(40_000_000) on fund
rejected at 5000 to 5100: bob refund(50_000_000) on fund
at 5000 to 5100: dan withdraw() on fund
```

```console
$ vow play galleryfund.vow galleryfund.journey
Campaign 936 bytes
line 4: fee 213_994, 913 bytes, cpu 18_549_798, mem 53_094
line 5: fee 221_507, 1_086 bytes, cpu 20_117_164, mem 49_420
line 6: fee 205_038, 746 bytes, cpu 9_825_471, mem 36_115  rejected by Campaign script
line 7: fee 203_378, 681 bytes, cpu 13_774_383, mem 51_977  UNEXPECTED: rejected by Campaign script
  NEVER USED: Campaign withdraw
  NEVER USED: Campaign refund
  NEVER USED: Campaign last refund
total fee 638_879
```

Restore the inclusive threshold. Keep the promises and the journey identical.

```console
$ vow check ../protocols/crowdfunding.vow
backed: proved
refundable: proved
delivered: proved
exclusive: proved
funded: proved
sole: proved

$ vow play ../protocols/crowdfunding.vow galleryfund.journey
Campaign 936 bytes
line 4: fee 213_994, 913 bytes, cpu 18_549_798, mem 53_094
line 5: fee 221_508, 1_086 bytes, cpu 20_121_078, mem 49_420
line 6: fee 205_038, 746 bytes, cpu 9_827_428, mem 36_115  rejected by Campaign script
line 7: fee 204_729, 681 bytes, cpu 21_907_978, mem 65_227
  NEVER USED: Campaign refund
  NEVER USED: Campaign last refund
total fee 640_231
```

The two unused rules suggest your next test. Take one lovelace off Carol's pledge. Bob can then
refund, and Alice and Carol can return the remaining claims together. Try it without changing the
protocol.

```
# shortfall.journey
given money = ada

alice open(10_000_000, 100_000_000, 5000, museum) as fund
at 4000 to 5000: bob contribute(50_000_000) on fund, carol contribute(39_999_999) on fund
rejected at 5000 to 5100: dan withdraw() on fund
at 5000 to 5100: bob refund(50_000_000) on fund
at 5100 to 5200: alice refund(10_000_000) on fund, carol refund(39_999_999) on fund
```

```console
$ vow play ../protocols/crowdfunding.vow shortfall.journey
Campaign 936 bytes
line 4: fee 213_994, 913 bytes, cpu 18_549_798, mem 53_094
line 5: fee 221_508, 1_086 bytes, cpu 20_121_078, mem 49_420
line 6: fee 203_378, 681 bytes, cpu 13_772_930, mem 51_977  rejected by Campaign script
line 7: fee 206_709, 746 bytes, cpu 20_519_564, mem 51_716
line 8: fee 207_522, 771 bytes, cpu 14_867_481, mem 53_799
  NEVER USED: Campaign withdraw
total fee 849_733
```

The reviewer's two claims were true. `exclusive` ruled out **both** exits at once. Only the two
`can` promises together ruled out **neither**. When you review your next contract, draw the same
table for each boundary and ask who can still get out.

</details>

## If you have an hour

Read three protocols, in this order: [vesting](../../protocols/vesting.vow),
[loans](../../protocols/loans.vow), [programmable](../../protocols/programmable.vow). For each, write down
who can lose what *before* you read the promises. Then compare.

Where your list is longer than the promises, you have found something: a missing promise, or something that
Vow can't say. Both are worth knowing.
