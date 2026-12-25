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

**The compiler writes everything.** Datum layouts, token names and redeemers are derived. It rules out whole
classes of mistakes, and it means that a Vow contract can't follow a standard that fixes these things. A
claim can't be a CIP-68 token, and a programmable token can't be in the CIP-113 registry. *Ask yourself*
whether Vow should be able to speak other people's formats, and at what cost in simplicity.

## Choices that users will notice

**Claims are minted once, all of them** (chapter 5). It is cheaper and proves that a state is genuine. But
explorers show a supply of 2^63 - 1, and names are hashes. For a claim that lives a day this is fine. For a
share that people hold for years and trade, it may matter more than 70 bytes in each transaction.

**Payments go straight to people** (chapter 2). It saves a transaction for each payment. It leaves a risk
with careless contracts in the same transaction. Vow says so in the output of `vow build`, but will anyone
read it?

**States without claims need a test** (chapter 7). Of the promises in this repository, about a quarter hold
only for states that pass one. A wallet that skips the test loses the guarantee, and nobody will notice. The
alternative costs a script run for each new order. *Ask yourself* whether this should be the choice of each
protocol: one word on a state, to pay for the check on chain.

**No beacon tokens.** The Fallen Icarus protocols can be found by a query for a token. States of Vow can
only be found at the address of their script, and filtered by an indexer that reads datums.

## Limits that protocols will meet

**One state of a kind in an action** (chapter 12). It keeps scripts small and has prevented bugs. But a
person with a hundred holdings can't join them. For tokens in wallets, this is serious.

**A pool is one UTxO** (chapter 9). Many can act in one transaction, if someone collects their requests. Vow
has no notion of such a request yet, nor a state that is spread over several UTxOs. The design document
lists both as open.

**An `Int` has no asset.** You saw in chapter 7 that a promise notices when a `Money` changes its asset, and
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

## If you have an hour

Read three protocols, in this order: [vesting](../../protocols/vesting.vow),
[loans](../../protocols/loans.vow), [programmable](../../protocols/programmable.vow). For each, write down
who can lose what *before* you read the promises. Then compare.

Where your list is longer than the promises, you have found something: a missing promise, or something that
Vow can't say. Both are worth knowing.
