# 14. Decisions to question

You know the language now. Would you put your own money in a contract written in it? And would you build your next
protocol with it?

These are two different questions. For the first one, you need to know what could still go wrong. For the second
one, you need to know what Vow can't do, and whether that matters to you. So this chapter goes through the choices
that shape the language the most, and says what each of them costs. For some there is good evidence. Others are a
matter of taste, and you may well decide differently. The [decisions](../decisions.md) have the measurements.

After that, there is a last contract for you to review.

## What everything else rests on

**A transaction is one moment.** This is why a hundred people can trade at one price, and why one proof covers all
of them. In return, some designs that you know from elsewhere don't work, and you have to think again, as we did
with the exchange in chapter 6. So far this has always been possible. Of the 25 protocols in this repository, none
needed one thing to happen after another. A common protocol that can't be written without an order would show that
this choice is wrong.

**There is no way around the language.** In some languages you can write a piece of low-level code when you need
something special. In Vow you can't. That is why `proved` is about the whole contract, and not about the whole
contract except for a few lines that nobody understands. But if your protocol needs a single check that Vow has no
words for, you can't write it at all. Hidden owners were such a case, and we had to add `Stealth` to the language.
The only side door is an `Owner` that is a script in another language, as in chapter 10. *Ask yourself:* who should
decide what gets into the language? Would a check that is clearly marked as "unproved" be better than no contract?

**The compiler writes everything.** You choose neither the datum nor the redeemer, and the names of tokens only
sometimes. This rules out many mistakes. It also means that a contract can't follow a standard that prescribes these
things. For example, wallets show a picture for a token that follows CIP-68, and a claim can't do that. *Ask
yourself:* should Vow be able to speak the formats of others, even if it gets more complicated?

## What people will notice

**A token with an enormous supply** (chapter 5). All shares are minted at the start, because this is cheaper, and
proves that the pool is real. But if you look up `vGOLD` in an explorer, it says that there are 2^63 - 1 of them.
For an option that ends in a month, nobody will care. For a share that people keep for years, somebody will ask
about it every week.

**A name that is a hash** (chapter 8). If you give a claim a name, its script creates only one state, and no other
contract can know the next one in advance. If you don't, others can build on it, but people see a hash in their
wallets. *Ask yourself:* who is going to build on your protocol? You can't change this later.

**Payments that go straight to people** (chapter 2). They save a transaction each time. But a careless contract in
the same transaction can count such a payment as its own. Vow says so in the output of `vow build`. Will anyone read
it?

**States that may not make sense** (chapter 7). A sale or a job is created without any script, so only a wallet can
check that it is well-formed. About a quarter of the promises in this repository depend on this. If a wallet doesn't
check, its users lose the guarantee, and nobody will notice until it is too late. *Ask yourself:* should each
protocol be able to choose? One word could ask for a check on the chain, and every new order would pay for a script.

**States that are hard to find.** Some protocols on Cardano put a special token in each UTxO, a *beacon*, so that
anyone can find all offers by looking for this token. A sale in Vow has none, so you have to look at everything at
the address of the script, and read each datum. A pool is easier, because you can look for its shares.

## Where you may get stuck

**One state of each kind in an action** (chapter 12). This keeps scripts small, and has prevented several thefts.
But whoever receives a hundred payments of a programmable token has a hundred UTxOs, and can't join them. For tokens
that people use every day, this is a serious limit.

**A pool is one UTxO** (chapter 9). Many people can use it in one transaction, but somebody has to collect their
requests and build that transaction. Vow has nothing for this yet. A pool can't be split over several UTxOs either.
The design document lists both as open questions.

**A number doesn't know what it counts** (chapter 7). If you store a price as a `Money`, the compiler notices when
its asset changes. If you store a number and an asset in two fields, it can't. Even
[`loans`](../../protocols/loans.vow) in this repository does this, with `asset` and `due`. No action there changes
the asset, so all is well, but no promise would tell you if one did. *Ask yourself:* should the compiler warn you
about this?

**Nothing about the sum of a list** (chapter 12). You can promise something for each person in a list, but not for
all of them together.

## What isn't finished

**Nobody outside the project has audited it.** We asked four attackers to break the compiler, and each of them found
something. Since then, we have found three more thefts by ourselves, one of them while we wrote this tutorial. You
should expect that there are others.

**Wallets have to do a lot by themselves.** `vow build` tells them what goes in datums and redeemers. But somebody still
has to write the library that builds the transactions, checks the states, and computes the rounding.

**The step from the source to the formula is only tested** (chapter 13). Once, we had an interpreter of the language
written from the [reference](../reference.md) alone, and compared it with the scripts of 731 generated protocols. It
found a theft. This could become a permanent part of our tests.

**You can't upgrade a contract.** If you find a mistake after you deploy it, the only way is an action that gives
everything back, and then people start again with the new version.

## The last lovelace

One more contract, and this time you are the reviewer.

Alice's gallery wants to buy a Monet for a public museum, and asks visitors for money. They put ada in a
[crowdfunding contract](../../protocols/crowdfunding.vow) until a certain day. If there are 100 ada by then, anyone
can send all of it to the museum. If not, everyone can take their money back.

Somebody proposes to change a single character:

```diff
# galleryfund.vow, from ../protocols/crowdfunding.vow
 withdraw by anyone, after until
-  require pledge.supply >= goal
+  require pledge.supply > goal
```

```console
$ grep -E '^  require|^promise' galleryfund.vow
  require pledge.supply > goal
  require pledge.supply < goal
promise backed: keeps campaign.money == pledge.supply
promise refundable: anyone can refund(n) when pledge.supply < goal
promise delivered: anyone can withdraw when pledge.supply >= goal
promise exclusive: never withdraw with refund
promise funded: withdraw -> owner : pledge.supply money
promise sole: only withdraw, refund lower campaign.money
```

They tell you: "It never pays the wrong amount, and nobody can both withdraw and get a refund. So it is safe." Both
of these are true. Are they enough?

Before you run anything, think about the deadline. Who can do something if there are 99,999,999 lovelace in the
contract at that moment? And with 100,000,000? And with 100,000,001? Write down a small table.

<details>
<summary>What goes wrong</summary>

| Lovelace at the deadline | Can people get a refund? | Can the museum get the money? |
| ---: | --- | --- |
| 99,999,999 | yes | no |
| 100,000,000 | no | no |
| 100,000,001 | no | yes |

If the campaign reaches its goal *exactly*, nobody can do anything. The museum gets nothing, the visitors get
nothing back, and it is too late to add one more lovelace. The money is stuck forever. And 100 ada isn't an unlikely
amount. The last visitor will probably give just what is missing.

Do the promises notice it?

```console
$ vow check galleryfund.vow
backed: proved
refundable: proved
delivered: NOT PROVED for withdraw, for example with campaign.money = 1, campaign.until = 0, pledge.supply = 1, campaign.goal = 1, a transaction valid from 0 to 1.
exclusive: proved
funded: proved
sole: proved
```

`delivered` does. It says that anyone can withdraw when the goal is reached, and with this change, that is no longer
true.

Here is the same thing as a story. Bob and Carol bring the campaign to exactly 100 ada, and Dan tries to send the
money to the museum:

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
Campaign 965 bytes
line 4: fee 214_485, 913 bytes, cpu 18_702_082, mem 53_858
line 5: fee 222_039, 1_086 bytes, cpu 20_365_448, mem 50_784
line 6: fee 205_494, 746 bytes, cpu 9_873_471, mem 36_415  rejected by Campaign script
line 7: fee 203_854, 681 bytes, cpu 13_870_383, mem 52_577  UNEXPECTED: rejected by Campaign script
  NEVER USED: Campaign withdraw
  NEVER USED: Campaign refund
  NEVER USED: Campaign last refund
total fee 640_378
```

Now take the original contract, with `>=`, and keep the promises and the journey as they are:

```console
$ vow check ../protocols/crowdfunding.vow
backed: proved
refundable: proved
delivered: proved
exclusive: proved
funded: proved
sole: proved

$ vow play ../protocols/crowdfunding.vow galleryfund.journey
Campaign 965 bytes
line 4: fee 214_485, 913 bytes, cpu 18_702_082, mem 53_858
line 5: fee 222_039, 1_086 bytes, cpu 20_367_405, mem 50_784
line 6: fee 205_494, 746 bytes, cpu 9_873_471, mem 36_415  rejected by Campaign script
line 7: fee 205_205, 681 bytes, cpu 22_002_021, mem 65_827
  NEVER USED: Campaign refund
  NEVER USED: Campaign last refund
total fee 641_729
```

Dan's transaction works, and the museum gets the money. `NEVER USED` tells us what we haven't tried yet: the
refunds. So let Carol give one lovelace less:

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
Campaign 965 bytes
line 4: fee 214_485, 913 bytes, cpu 18_702_082, mem 53_858
line 5: fee 222_039, 1_086 bytes, cpu 20_367_405, mem 50_784
line 6: fee 203_854, 681 bytes, cpu 13_868_930, mem 52_577  rejected by Campaign script
line 7: fee 207_241, 746 bytes, cpu 20_767_848, mem 53_080
line 8: fee 207_998, 771 bytes, cpu 14_963_481, mem 54_399
  NEVER USED: Campaign withdraw
total fee 851_763
```

This time Dan can't withdraw, and everybody gets their money back.

What was wrong with the reviewer's argument? "Nobody can both withdraw and get a refund" is the promise `exclusive`.
It rules out that *both* are possible. Nobody asked whether *neither* is. Only the two promises with `can` say this,
`refundable` and `delivered`, and only together: whatever the amount is, one of them applies.

So when you review a contract, find the places where one rule ends and the next one begins. Then try the number just
below, the number itself, and the one just above. For each of them, ask who can still get out.

</details>

## If you have an hour

You have learned the most important part if you read a contract and first ask who could lose something. So here is
an exercise for that. Read three protocols: first [vesting](../../protocols/vesting.vow), then
[loans](../../protocols/loans.vow), and then [programmable](../../protocols/programmable.vow). Before you look at
the promises, write down for each person what they could lose. Then compare your list with the promises.

If there is something on your list that no promise mentions, you have found a promise that is missing, or something
that Vow can't express. We would like to know about both.

This tutorial doesn't cover every word of the language. The [reference](../reference.md) has the rest, for example
how to compare the parts of an asset, how a `let` can take parameters, and the exact limits of what a state can
store.
