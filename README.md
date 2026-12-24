# Vow

A language for Cardano protocols where the source says what may happen and what must stay true. The
compiler, written in Roc, derives the scripts, proves the promises, and shows a transaction when a
promise fails.

```
exercise(n) by anyone, before until
  caller -> written : n Exercise
  caller -> writer : n * strike, rounding for writer
  written -> caller : n give

promise covered: anyone can exercise(n) when n <= written.give
```

- [The language](docs/reference.md), in one page
- [Decisions](docs/decisions.md), with what was rejected and why
- [Protocols](protocols), each with a journey that uses it
- The original [design](vow-a-language-for-cardano-protocols.md) and [test bed](vow-a-language-for-cardano-protocols-prime.md)

## Use

`./verify` rebuilds everything, tests it, proves every promise, attacks every script and compares the
fees with Aiken. It needs Roc 0.1.0, Aiken 1.1.24 (`AIKEN=path` if it is not the default), rustup and
Perl, and takes a few minutes.

```sh
roc build src/main.roc --specialize=no --output=vow
./vow check protocols/vault.vow
./vow build protocols/vault.vow protocols/vault.journey
```

## Reading the comparison

- Fees are those of whole journeys, at mainnet prices, with scripts used by reference.
- The Aiken versions in `bench` are written to be as cheap as possible: raw data, unchecked casts,
  positions in redeemers. They are not idiomatic, and no published contract we know is as cheap. They
  make the same checks, which `verify` tests by comparing verdicts on altered transactions.
- Most of a fee is the price of any transaction, 155,381 lovelace plus its bytes. The scripts' part is
  small, so a total that is 1% lower means scripts that are about 10% cheaper.
- `protocols` follow the Fallen Icarus contracts in purpose, not in every feature. They have no beacon
  tokens. Loans have no compounding, no penalty and one kind of collateral. Aftermarket sells one item
  at a time.

## Missing, most important first

1. Four protocols have no Aiken version to compare with: account, insurance, lending and regulated.
2. Held-out protocols, written after the compiler is frozen, to see if the results generalize.
3. Attacks are judged by Vow's own evaluator. The independent one only sees journeys and
   counterexamples.
4. Few journeys mix actions of several people, or put a foreign contract in the same transaction.
5. Published and audited contracts as a third column, where they have the same purpose.
6. Elements of a list are not checked against their type: a menu can offer a price with a denominator
   of zero. Only whoever wrote the menu is harmed.
7. Regulated tokens follow our own roster, not CIP-113.
8. Two states that turn into each other can't be compiled.
