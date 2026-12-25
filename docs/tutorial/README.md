# Learn Vow

This tutorial teaches Vow from nothing. It assumes that you know Cardano: UTxOs, datums, validity intervals,
what a minting policy is, and preferably what double satisfaction is. It does not assume that you have
written many validators.

Each chapter adds one idea to a small protocol. You break the protocol on purpose, and see what the compiler
says about it. Two kinds of notes go with the lessons:

> **Decision.** Why the language is like this, what the alternative was, and what the choice costs.

> **Inside the compiler.** How the feature becomes a script or a proof. You can skip these.

## Chapters

One state:

1. [A box that opens on a day](01-box.md): state, action, flow, and the idea behind all of them
2. [Paying someone](02-paying.md): double satisfaction, changing a state, and a first promise
3. [Amounts that don't divide](03-rounding.md): partial fills, prices, rounding and counterexamples
4. [Time is an interval](04-time.md): rights, burdens, and why there is no `now`

Many people:

5. [Shares of a pool](05-claims.md): claims, and how a state proves that it is genuine
6. [Everyone at once](06-together.md): one price for a whole transaction
7. [What "proved" means](07-proved.md): and what it doesn't

Larger protocols:

8. [A state that becomes another](08-becoming.md): a covered option
9. [States that belong to a state](09-belonging.md): loans from a pool
10. [Who may act](10-people.md): owners, groups, scripts and people who stay hidden
11. [Facts from outside](11-facts.md): oracles, and rules that a token carries
12. [Lists and totals](12-everyone.md): royalties, and tokens that can't escape

Looking back:

13. [From source to script](13-compiler.md): the whole compiler, on one example
14. [Decisions to question](14-questions.md): what Vow gives up, and what is worth another look

The [reference](../reference.md) has the whole language in one page. The [decisions](../decisions.md) have
the measurements behind most notes.

## Before you start

Build the compiler from the root of the repository, with Roc 0.1.0. Then work in a folder of your own,
`play` for example, which git ignores:

```sh
roc build src/main.roc --specialize=no --output=vow
export PATH="$PWD:$PATH"
mkdir play && cd play
```

A block that starts with a file name is a file to save under that name. If it says `continued`, add it to
the end of that file. Lines that start with `$` are commands to run there, followed by what they print.

All of this is tested: `./verify` saves the same files, runs the same commands, and fails if one of them
prints anything else.
