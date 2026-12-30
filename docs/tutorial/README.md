# Learn Vow

You know how to spend a UTxO. Can you tell whether a hundred people trading against the same pool can
leave its shareholders worse off? In [chapter 6](06-together.md) you'll build that exchange, break it
with two individually safe actions, and prove a repair. By the end you'll be able to review a protocol
from the promises it makes to each person who uses it.

Start with a birthday gift. We assume you know Cardano's addresses, datums, validity intervals and
minting policies. You need no Roc or Vow experience. Here is how to read your first protocol.

| On Cardano | In Vow | Ask yourself |
| --- | --- | --- |
| A UTxO at a script address | **State** | What does its datum say and what does its value back? |
| An allowed spend or creation | **Action** | Who must approve, and when? |
| A change in value | **Flow** | Which output settles this debt? |
| A token issued by a state | **Claim** | What can I get by returning it? |
| A reference input identified by a token | **Fact** | Whose word am I taking? |
| A property to check before deployment | **Promise** | Who loses if it fails? |

Before running each broken example, predict who can lose what. Then look for the smallest transaction
that tells you whether you were right. Two kinds of notes go with the lessons.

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
14. [Decisions to question](14-questions.md), including [a final review of a crowdfunding campaign](14-questions.md#the-last-lovelace)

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

Stay in `play` for all chapters. Save a block headed `# box.vow` as `box.vow`, including the comment,
replacing any previous contents. For `, continued`, append the block with a blank line before it. For
`# wrong.vow, from box.vow`, copy `box.vow` as `wrong.vow`, remove the lines that start with `-`, and add
those that start with `+`. Scratch files such as `wrong.vow` are used many times.

Run lines beginning with `$` without the prompt. The other lines show the expected output. You can skip the
answers in the folded sections.

Use `vow play` to run a particular story, `vow rules` to see which other transactions could pass, and
`vow check` to prove a promise or find where it might fail. Read the verdicts even when the command
exits successfully. A failed promise is a result too, not a failure of the command.

Chapter 13 includes an optional independent replay. Build its evaluator with
`(cd ../measure && cargo build --release)` from `play` if you want to run it.

From the repository root, `./verify` replays the numbered chapters and compares every console transcript.
To write or change a chapter, read [how to write one](STYLE.md) first.
