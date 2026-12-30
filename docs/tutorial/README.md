# Learn Vow

Somebody shows you a pool in which hundreds of people trade, and asks: "Can one of them leave the others worse off?"
How would you find out? You could read the script, try a few transactions, and hope that you thought of everything.
In this tutorial, you'll learn to write such a contract so that a compiler can prove the answer, and to know what
this proof is worth.

We start much smaller, with a birthday present that Bob can't open before the day. By chapter 6, you'll have built
that pool, robbed it with two actions that are harmless by themselves, and repaired it.

You should know how Cardano works: UTxOs, addresses, datums, validity intervals and minting policies. You don't need
to know Vow, or Roc, the language that its compiler is written in.

There are six ideas in Vow. You don't have to learn them now, because each one gets explained when we need it. But
you may want to come back to this table:

| Vow calls it | It is | First used in |
| --- | --- | --- |
| a **state** | a UTxO at the address of a script, with its datum and its assets | [chapter 1](01-box.md) |
| an **action** | something that people may do with a state: who can do it, and when | [chapter 1](01-box.md) |
| a **flow** | value that moves from someone to someone else | [chapter 1](01-box.md) |
| a **promise** | something that must be true, whatever anyone does | [chapter 1](01-box.md) |
| a **claim** | a token that a state gives out, and that gives a right to whoever returns it | [chapter 5](05-claims.md) |
| a **fact** | information that someone else has published, such as a price | [chapter 11](11-facts.md) |

Many examples are broken on purpose. When you see one, stop for a moment and ask who could lose something. You'll
learn more from a wrong guess than from reading on.

Besides the text, there are two kinds of notes. You can skip them and still understand everything else.

> **Decision.** Why the language is the way it is, what else we could have done, and what our choice costs.

> **Inside the compiler.** How something works behind the scenes, for the curious.

## Chapters

One state:

1. [A box that opens on a day](01-box.md): a first contract, a first promise, and the idea behind them
2. [Paying someone](02-paying.md): how a seller can sleep while somebody buys, and an agent who can't be trusted
3. [Amounts that don't divide](03-rounding.md): prices, rounding, and what half a coin can cost
4. [Time is an interval](04-time.md): why a script never knows what time it is, and who bears the doubt

Many people:

5. [Shares of a pool](05-claims.md): one check for everybody, and how to tell a real pool from a fake
6. [Everyone at once](06-together.md): an exchange with one price for all, and a theft with two harmless actions
7. [What "proved" means](07-proved.md): and what you can still lose

Larger protocols:

8. [A state that becomes another](08-becoming.md): an option to buy at today's price
9. [States that belong to a state](09-belonging.md): a pool that lends, and how it recognizes its loans
10. [Who may act](10-people.md): groups, other contracts, and people who don't want to be recognized
11. [Facts from outside](11-facts.md): the price of a dollar, and a token that brings its rules along
12. [Lists and totals](12-everyone.md): paying any number of people, and tokens that can't escape

Looking back:

13. [From source to script](13-compiler.md): what the compiler does, and which step you have to trust
14. [Decisions to question](14-questions.md): what the language costs, and [a last review](14-questions.md#the-last-lovelace)

The [reference](../reference.md) has the whole language on one page. The [decisions](../decisions.md) have the
measurements behind most of the notes.

## Before you start

Build the compiler from the root of the repository, with Roc 0.1.0. Then work in a folder of your own, `play` for
example, which git ignores:

```sh
roc build src/main.roc --specialize=no --output=vow
export PATH="$PWD:$PATH"
mkdir play && cd play
```

Stay in `play` for all chapters, because later ones use files of earlier ones. The first line of a block tells you
what to do with it:

- `# box.vow`: save the block as `box.vow`, including this line. If the file exists already, replace it.
- `# box.vow, continued`: add the block at the end of `box.vow`, after an empty line.
- `# wrong.vow, from box.vow`: copy `box.vow` to `wrong.vow`. In the copy, remove the lines that start with `-`, and
  add those that start with `+`. We use some names such as `wrong.vow` many times.

If a line begins with `$`, run what comes after it. The lines below show what you should see.

There are three commands that you'll use all the time:

- `vow play` tells a story, transaction by transaction, and shows what the scripts say to it.
- `vow rules` shows what the scripts check, so you can see what else would be possible.
- `vow check` tries to prove your promises, and looks for a case in which they fail. A promise that fails isn't an
  error of the command. It is an answer.

In chapter 13, you can run a script with a second, independent program. If you want to do that, build it from `play`
with `(cd ../measure && cargo build --release)`.

The outputs in the chapters are real. `./verify`, at the root of the repository, runs all commands again and
compares them. To write or change a chapter, read [how to write one](STYLE.md) first.
