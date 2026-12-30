# How to write a chapter

Write as you would explain it to one person sitting next to you. They know Cardano, they have read the chapters
before this one, and nothing else. [Chapter 7](07-proved.md) is the example to follow.

## The shape of a chapter

**Open with a question that someone would really ask.** Chapter 7 starts with a friend who wants to know whether
they can lose their savings. Then say in a few lines what the reader is going to see, and start. Definitions and
overviews can wait.

**Go from numbers to letters to names.** First one case with real numbers: Bob takes 201 Gold and pays 302 Usd. Then
the same with letters, to see why it always works. Only then give it a name. People understand a general idea by
working through a particular one, so a shorter path isn't a faster one.

**Let each section raise the question that the next one answers.** The proof multiplies by `q`, and asks who
says that `q` is above zero. If you could swap two sections without anyone noticing, they aren't connected yet.

**Put the summary at the end.** A table of all cases is useful to someone who has met each of them, and noise to
someone who hasn't. Add what to *do* in each case.

## Explaining one thing

**Show who loses what.** "The state may be underfunded" is a fact. "Alice has done the work, and nobody can pay
her" is a reason to keep reading.

**Say why before what.** Show the problem, then the feature that solves it. `where` arrives when the reader has
seen the compiler miss something that they know.

**Bring in one new idea at a time.** If a paragraph needs two new words, it is two paragraphs.

**Show it, don't assert it.** If a command can prove a sentence, run the command. The reader shouldn't have to
believe you.

**Say what to look at.** After an output, tell what it means, as a story: "Two shares are out, and the pool is empty.
Someone returns a share, and there is no Gold to give them."

**Say what the reader is thinking.** "But this can't happen!" Then answer it. An objection that you leave out stays in
their head and hides what follows.

**Let them guess, then answer at once.** "Is the painting safe? No." Never let someone learn a mistake as if it were
the right way.

**Be honest about limits, where they matter.** Say what the reader can still lose, and what they can do about it.

## Sentences

**Write the step that you skipped.** When a sentence has to be read twice, the usual cause is a missing step
between two thoughts, and not a difficult word. Dense text is short to look at and long to read.

**Join sentences with their reasons.** *So*, *because*, *but* and *for example* carry the argument. A row of short
statements without them is as hard to follow as one long sentence.

**Use the words that you would say aloud.** Use a technical word only if the reader has met it, or if you explain it
right there. Then always use the same word for the same thing.

**Use "you" and "we".** *You* try something, *we* work something out together, and Alice, Bob and Mallory do the
rest.

| Instead of | Write |
| --- | --- |
| A replay supplies UPLC and its argument to an evaluator. It does not construct the chain history that would give you those inputs. | The script accepts the transaction, but like the empty pool above, that state may be one that can't exist. |
| But each promise is proved by itself, from what the *state* says, and the state says nothing. | The trouble is that it proves each promise separately, and never uses one to prove another. To prove `exit`, it looks at what the state says about itself, and `state Pool holds asset` doesn't say how much. |
| That this number counts `money` is in your head, not in the source. | But that `price` counts `money` is only clear to you and me. To the compiler, `price` is a number, and `money` is something else that the sale stores. |

## Notes

The chapter has to make sense without its notes. **Decision** says what we chose, what the alternative was and what
the choice costs. **Inside the compiler** is for the curious. How the project got there belongs in the
[decisions](../decisions.md), unless it helps the reader understand the choice.

## Before you finish

- Read it aloud. Rewrite what you wouldn't say to someone.
- For each new word, find the place that explains it. It must come first.
- For each paragraph, ask what the reader would miss without it. If the answer is nothing, delete it.
- Check each statement about the compiler by running it, also those in the text.
- Run `tests/replay VOW docs/tutorial`, which follows the chapters as a reader does and writes what the commands
  print. Then read the outputs again: the text around them may no longer be true.
