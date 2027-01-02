# Agent instructions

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

## Check quickly, then completely

- While working, build with `roc build src/main.roc --opt=dev`, which takes a second, and run only the
  module tests, protocols and rows of `tests/broken.tsv` that the change concerns.
- Run `./verify` once, when the change is ready to commit. It checks everything, with every processor.

## Rank problems by what they cause

- **High:** funds can be stolen or locked, or Vow proves or shows something false.
- **Medium:** a valid protocol is refused or compiled wrongly, or a check can't fail.
- **Low:** a deployment that can't work but holds no funds, or a wrong description or message.
- Nobody uses Vow yet. Formats such as `vow/1` change without a new number, and breaking changes need no migration.
- Report slowness only with a measurement on a real protocol. What makes someone wait while they work matters most.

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
