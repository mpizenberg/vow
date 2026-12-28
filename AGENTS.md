# Agent instructions

## Writing a protocol

Vow is too new to be in what you learned, and isn't like Aiken. Read [the reference](docs/reference.md) first,
all of it, then the closest of the [protocols](protocols) with its journey. The
[tutorial](docs/tutorial/README.md) explains the traps.

Build the compiler once, and work in `play`, which git ignores:

```sh
roc build src/main.roc --specialize=no --output=vow
mkdir -p play
./vow check play/NAME.vow
./vow play play/NAME.vow play/NAME.journey
```

- **Read the output, not the exit status**, which is 0 even when a promise fails. Look for `NOT PROVED` in
  `check`, and for `UNEXPECTED` and `NEVER USED` in `play`.
- **Write promises before you trust `proved`.** It covers what a promise says and nothing else. For each
  person, ask what they could lose. Whoever has something in a state needs a `can` promise to get it out. A
  payment promise needs an `only ... lower` about the other actions.
- **Try to rob it.** Give the journey `rejected` lines for the wrong person, the wrong time and too much. Bound
  a time that the caller chooses on both sides. Use a `Money` or a `Price` for a number that counts an asset,
  not an `Int`.
- **When a promise fails, fix the protocol.** Don't weaken or remove the promise, or change what a journey
  expects, without saying so to whoever asked for it.
- `vow rules` shows what the scripts check, except who gets a `rest`. A payment promise tells you that.
- A line that starts with `state`, `claim`, `type`, `let` or `promise` is a declaration, so no action can have
  these names.

When you are done, say what is proved, what is only `proved for every ... that passes its test`, which a wallet
has to run, and the assumptions that `vow build` lists. Say also that nobody outside has audited Vow, and that
no library builds the transactions yet.

## Working on the compiler

`./verify` is the whole test suite, and has to pass. For one module, use `roc test src/NAME.roc`. If the
compiler prints something else than before, `tests/replay ./vow docs/tutorial` updates the tutorial. A new
protocol also needs its journey, an Aiken version in `bench/validators`, and its verdicts in
`tests/verdicts.txt`.

## Keep the codebase lean

Every change should leave the repository simpler, or at least no more complex.
Removing is as valuable as adding.

- **Replace, don't accumulate.** When Y replaces X, deleting X is part of the
  change: old code paths, obsolete tests, stale docs and comments, failed
  experiments. Never keep the old thing "for compatibility".
- **No dead code.** Nothing unused, commented out, or kept just in case. Git
  remembers it.
- **One idea, one place.** Look for an existing helper or concept before adding
  one. Two names or two implementations for one idea is a bug.
- **Fix causes, not symptoms.** No special case shielding a bug. Change the design
  so the bug cannot exist.
- **An abstraction must delete more than it adds.** Judge it by its effect on the
  whole system, not on the file it lands in.
- **Old behavior is not sacred.** Break it when that makes things simpler. Tests
  that pin behavior nobody needs go with it. Never remove a test or check that
  guards a promise the project still makes.
- **Comments state only what the code cannot.** They must make sense to someone
  with only the source: no narration, no history, no references to plans.
- **Docs can be wrong.** When docs and code disagree, investigate, then fix
  whichever is wrong. Never preserve complexity because a comment says it is needed.

Before finishing any task, ask: *what did this change make obsolete, and did I
delete it?*

## Simplify on purpose

Complexity also builds up between tasks, where no single change is responsible.
In a long run, nobody else will notice it.

- When something is surprising, duplicated or hard to work with, fix it if it is
  in the area being changed. Otherwise note it in one short list, and delete the
  entry once it is resolved.
- When notes cluster around one area, redesign that area before building more on
  it. The largest reductions come from a better data model or boundary, not from
  local cleanup.
- Regularly stop adding features and reread the whole system, looking for what can
  be merged or removed.
