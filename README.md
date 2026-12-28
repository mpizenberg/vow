# Vow

A language for Cardano protocols where the source says what may happen and what must stay true. The
compiler, written in Roc, derives the scripts, proves the promises, and shows a transaction when a
promise fails.

```
exercise(n) by anyone, before until
  caller -> written : n Exercise
  caller -> writer : n * strike, rounding for writer
  written -> caller : n give

promise covered: anyone can exercise(n)
promise proceeds: exercise -> writer : (Exercise.supply - final Exercise.supply) * strike
promise sole: only exercise lowers Exercise.supply
```

The first promise protects the holder. The other two protect the writer. Returning three claims at
a strike of 3/2 must pay the writer at least five units, even if those were the last three claims,
and no other action takes claims back.

- [Learn Vow](docs/tutorial/README.md), a tutorial that also explains why the language is like this
- [The language](docs/reference.md), in one page
- [Decisions](docs/decisions.md), with what was rejected and why
- [Protocols](protocols), each with a journey that uses it
- Why it is [designed](vow-a-language-for-cardano-protocols.md) this way, and the [test bed](vow-a-language-for-cardano-protocols-prime.md)

## Use

`./verify` rebuilds everything, tests it, proves every promise, attacks every script and compares the
fees with Aiken. It needs Roc 0.1.0, Aiken 1.1.24 (`AIKEN=path` if it is not the default), rustup, Zig
0.17.1, Node and Perl, and takes a few minutes. `nix develop` gives a shell with everything it needs.

```sh
roc build src/main.roc --specialize=no --output=vow
./vow check protocols/vault.vow
./vow build protocols/vault.vow protocols/vault.journey
```

With Nix, `nix run github:mpizenberg/vow -- check FILE` does the same without a clone.

`web/build FOLDER` makes a page that runs the compiler in the browser, for any web server. It needs Roc and Zig.
`nix build .#web` makes the same one in `result`.

## Reading the comparison

- Fees are those of whole journeys, at mainnet prices, with scripts used by reference.
- The Aiken versions in `bench` are written to be as cheap as possible: raw data, unchecked casts,
  positions in redeemers. They are not idiomatic. They make the same checks, which `verify` tests by
  comparing verdicts on altered transactions.
- They are much cheaper than audited code. Filling an order costs 3,510 lovelace of work and 6,690 for
  a reference to the script in Vow. The audited cardano-swaps v2 script, on the same trade, costs
  25,578 and 44,805. It also keeps beacon tokens, which ours does not.
- The Seedelf wallet on mainnet pays 28,446 and 9,435 to spend a private payment, and ours 20,230 and 2,175.
  Creating its token costs [about 9,000 more](docs/decisions.md#an-owner-whom-nobody-can-recognize) in ours.
- Most of a fee is the price of any transaction, 155,381 lovelace plus its bytes. The scripts' part is
  2 to 11% of a journey. A total that is 1% lower means scripts that are 5 to 25% cheaper.
- `protocols` follow the Fallen Icarus contracts in purpose, not in every feature. They have no beacon
  tokens. Loans have no compounding, no penalty and one kind of collateral. Aftermarket sells one item
  at a time.
- `marketplace` follows WayUp, which continues JPG Store's contracts. It has listings with royalties, a fee that the
  market can waive, and offers for any item of a collection. A listing can hold several items. An offer
  asks for one, though Vow can also ask for a list of named items, a fixed number of a collection, or one after another
  until enough are sold. Only a number that the seller picks for one sale can't be written.

Two groups of protocols were held out, each written against a compiler that was finished at the time:

- Crowdfunding, dutch, gifts and subscription. Three compiled at once. Gifts showed that an amount could
  have two names in a new state, so that a script checked it twice.
- Bond, bounty and fund. Bond worked at once. Fund had two true promises that weren't proved, because
  amounts were eliminated in a poor order, and a mistake in it was ignored instead of reported.

What they showed is fixed for all protocols. The first group's fees were watched when the optimizer
later improved, so only the second still tells how it does on contracts it has never seen.

## Limits, most important first

`./verify` meets every target of [the goal](GOAL.md). What the targets don't cover:

1. No outside audit. Four adversaries broke the compiler, in twelve ways, then in more than twenty, twice,
   then in three. All are fixed, and what guards each is in
   [decisions](docs/decisions.md#what-an-adversary-found). The last one compared generated protocols with the
   reference, and still found a theft. Writing CIP-113 later showed another, and the [tutorial](docs/tutorial)
   a third, so more may be left.
2. 27 of the 106 promises are about states that anyone can make without a script. They hold for the states that
   pass a [test](docs/decisions.md#a-test-for-states-that-no-script-makes), which a wallet has to run.
3. `programmable` does what CIP-113 is for, but its tokens can't join a CIP-113 registry, and holdings of one
   owner [can't be joined](docs/decisions.md#an-action-is-about-one-state-of-a-kind).
4. Six scripts are larger than Aiken's, though cheaper to use: bond, escrow, launchpad, lending, loans and
   regulated.
5. Compiling the largest contract takes 7 seconds. Checking its promises takes 0.3.
