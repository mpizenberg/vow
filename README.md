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
- Why it is [designed](vow-a-language-for-cardano-protocols.md) this way, and the [test bed](vow-a-language-for-cardano-protocols-prime.md)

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
  positions in redeemers. They are not idiomatic. They make the same checks, which `verify` tests by
  comparing verdicts on altered transactions.
- They are much cheaper than audited code. Filling an order costs 3,510 lovelace of work and 6,690 for
  a reference to the script in Vow. The audited cardano-swaps v2 script, on the same trade, costs
  25,578 and 44,805. It also keeps beacon tokens, which ours does not.
- Most of a fee is the price of any transaction, 155,381 lovelace plus its bytes. The scripts' part is
  2 to 11% of a journey. A total that is 1% lower means scripts that are 5 to 25% cheaper.
- `protocols` follow the Fallen Icarus contracts in purpose, not in every feature. They have no beacon
  tokens. Loans have no compounding, no penalty and one kind of collateral. Aftermarket sells one item
  at a time.

- Crowdfunding, dutch, gifts and subscription were held out: written once the compiler was finished,
  and never used to tune it. Three compiled at once. Gifts showed that an amount could have two names
  in a new state, which made a script check it twice. This is fixed for all protocols.

## Missing, most important first

1. Eight protocols have no Aiken version to compare with: account, insurance, lending, regulated, and
   the four held-out ones.
2. Elements of a list are not checked against their type: a menu can offer a price with a denominator
   of zero. Only whoever wrote the menu is harmed.
3. Regulated tokens follow our own roster, not CIP-113.
4. Two states that turn into each other can't be compiled.
