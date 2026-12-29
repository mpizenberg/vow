# Goal: make Vow the best way to write Cardano protocols

Build a working Vow compiler in Roc, from source to UPLC, that makes contracts
shorter, safer and cheaper than Aiken's.

The starting point is `vow-a-language-for-cardano-protocols.md` (the design) and
`vow-a-language-for-cardano-protocols-prime.md` (the test bed). They are not a
fixed spec: improve them when evidence says so. Follow `AGENTS.md` throughout.

## Targets

1. **Real:** compiles the option, vault and exchange, the four Fallen Icarus
   protocols, then at least 8 varied PRIME gaps, including lending, a launchpad,
   smart accounts and programmable tokens.
2. **Cheaper than Aiken:** lower total transaction fees on every benchmark
   scenario, with CPU, memory and script size also reported. A scenario covers
   the whole user journey, including collecting payments that were set aside.
3. **Safe:** promises are proved automatically for any number of simultaneous
   actions, or fail with a replayable transaction. Compiled scripts are checked
   against their source.
4. **Small:** six concepts or fewer. Each protocol is shorter than its Aiken
   version, and the core fits in one short reference document.
5. **Pleasant:** checks feel instant, and errors explain the problem in terms of
   the protocol, not the compiler.

## How to work

- Get one contract through the whole pipeline early, then widen.
- Loop: add a protocol, attack it, measure it, optimize, simplify.
- Tackle the documents' limitations and open questions. Prefer solutions that
  remove a concept. New syntax must serve several unrelated protocols.
- Explore modern language theory: equality saturation, refinement types,
  resource logics, translation validation, partial evaluation,
  superoptimization. Prototype, measure, and keep only what earns its complexity
  in cost, safety, compile speed or developer experience. Record what was
  rejected and why.
- Find the smallest proof method that handles share prices and rounding at full
  Plutus integer size. This is the hardest known proof problem in Vow.

## Foundations

- Pin Roc, basic-cli, [roc-star](https://github.com/lukewilliamboswell/roc-star)
  and [Luke Boswell's rocsat fork](https://github.com/lukewilliamboswell/rocsat).
  Upgrade deliberately, rerunning everything.
- Use roc-star from day one for fuzzing, models, differential tests and
  performance budgets. Test release builds against dev builds, and avoid known
  Roc miscompilations. As of December 2026,
  [roc#13911](https://github.com/roc-lang/roc/issues/13911) affects default
  builds of Roc 0.1.0; `--specialize=no` avoids it.
- Build Vow's prover in Roc: rocsat for logic, plus a dedicated method for
  integer products and rounding. roc-star's own prover stops at 64-bit numbers
  and struggles to multiply two unknowns, so it cannot do this part alone.
- Every proof is replayed by a small separate checker. Z3 may cross-check
  results but is never required or trusted.

## Keeping it honest

- Aiken baselines are the best available: audited open-source code where it
  exists, otherwise carefully optimized. Same behavior and same checks. Fix them
  before optimizing Vow, and improve them if a better one is found.
- Measure with an independent evaluator, not only Vow's own.
- Test every contract with valid, invalid and adversarial transactions, including
  foreign contracts in the same transaction.
- Never drop a check, weaken a promise or special-case a benchmark to win. Keep
  some protocols aside to test that results generalize.
- If a promise in the documents is wrong as written, show why and correct it. The
  exchange's `solvent` is a likely case: `pool.a * pool.b` grows with the square
  of the pool, so it is not a fair measure per unit of `lp`. The exchange also
  lacks actions to add and remove liquidity, which its hardest attack needs.
- Report losses to Aiken as prominently as wins.

## Autonomy

This runs for a long time without human intervention. Do not stop to ask.

- Decide architecture, syntax, theory and order of work yourself.
- Record significant decisions with the alternative rejected and the reason.
- If a target or the "one moment" principle looks unreachable, record the
  smallest example that shows it, choose the best alternative, and continue.
- When blocked, work on the next most valuable item and return later.
- Commit locally whenever something works. Do not push, publish, open issues or
  contact anyone. Keep drafts of upstream bug reports in the repository.

## Done

One command rebuilds everything from a clean checkout, runs all tests and proofs,
and prints the Vow vs Aiken table with every target met. Until then, keep a
ranked list of what is missing and work on the top item.
