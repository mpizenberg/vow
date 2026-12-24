# Decisions

Significant choices, the alternative rejected, and the evidence. Fees are in lovelace, at the
mainnet parameters of December 2026 (protocol version 11).

## What a transaction costs

| Item | Price |
| --- | --- |
| Any transaction | 155,381 |
| One byte of transaction | 44 |
| One byte of referenced script | 15 |
| One evaluation step | 7 |
| One primitive operation with its steps | 30 to 40 |
| Comparing two whole outputs | about 100 |

A 3 KB script costs 45,000 before it runs, and a well-written check costs 3,000 to run. So
**script bytes and transaction bytes matter more than execution**, and an extra transaction costs
more than any script. Most decisions below follow from this table.

## Payments go directly to a fixed address

*Rejected: setting every payment aside until it is collected.*

Collecting needs a script input, a redeemer and usually its own transaction, so it adds 160,000 or
more per payment. That is ten times what a script can save. Flows to a named address therefore pay
it directly, tagged with the reference of the state that owes it, so one payment can never count
for two Vow states. A careless foreign contract could still count it as its own. The certificate
says so. Money for whoever holds a claim cannot be sent to an address, so it stays in a state until
the holder takes it. "Set aside" is then an ordinary state and no longer a concept.

## A script compares whole outputs

*Rejected: checking address, value, datum and reference script one by one.*

The script computes the output it expects from the state it consumes and the numbers in the
redeemer, then compares once. This is cheaper than four checks, and it cannot forget a field.

## The builder supplies positions, the script checks them

*Rejected: searching the transaction in a loop.*

The redeemer says where the consumed state and the payments are. Without loops, scripts are smaller
and each has a finite number of paths, which makes checking the compiled script complete rather
than bounded.

The successor of the input at position `i` must be the output at position `i`. Two inputs can then
never share a successor, without a tag in the datum.

## Actions that add up are checked as totals

*Rejected: a list of actions in the redeemer, folded by the script.*

Contributions that add up need only one check on the net change. The unknown individual amounts are
eliminated when compiling, by Fourier-Motzkin elimination. For the vault, any mix of deposits and
withdrawals reduces to one inequality: `final supply * asset <= final asset * supply`. This also
settles the question of proving promises for any number of simultaneous actions, because the script
accepts exactly the transactions the net check accepts, however many people take part.

## Claims that are not issued stay in their state

*Rejected: minting and burning claims on every action.*

A state is created with the whole supply of its claim, 2^63 - 1 units, and hands out some of them.
The supply in circulation is what the state no longer holds. Issuing and returning claims then moves
tokens instead of minting them, which saves one script run and about 70 bytes per action. The
tokens also identify the state, so it needs no other authentication token.

## One script per kind of state

*Rejected: one script for the whole protocol.*

A transaction pays for every byte of each script it references. Splitting by state means that
exercising an option does not pay for the code that sells one.

## Base tools

- **Roc 0.1.0, built with `--specialize=no`**, because of the open miscompilation roc#13911.
- **Costs are judged by `amaru-uplc`**, the evaluator of the Amaru node, with the chain's own cost
  parameters. Rejected: Aiken 1.1.21, which predates protocol version 11 and prices some builtins
  wrongly; and the official Plutus evaluator, whose built-in prices differ from mainnet for four
  value builtins.
