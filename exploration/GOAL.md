# Goal: liquidity and trades in one transaction, proved

In `protocols/exchange.vow`, any number of people can trade in one transaction, but adding or removing liquidity
is marked `alone`: it has to wait for a transaction of its own. The mix can be made safe, and there is a short
proof on paper. Vow can't express part of it and can't prove the rest.

Find out whether Vow can, with general improvements that keep the compiler small and checks fast. The result is a
recommendation backed by measurements, and the code that supports it, on a branch.

**Read `exploration/CONTEXT.md` first.** It explains Vow, the problem, the paper proofs, what was measured and
where the code is. Then read `AGENTS.md`, whose rules apply to everything here.

## Three questions

They are separate limits, described in the context file. Each has its own answer and its own commits.

1. **Proving.** Can the prover show `solvent` when liquidity moves next to trades? Start with the smallest failing
   case, one kind of trade with `add` and no fee, then two kinds, then the fee, then `remove`.
2. **Combining.** Can `sell_a` and `sell_b` still share a transaction when the price contains
   `- total remove.n`? Today they are separated without a word. If they can't be combined, how should the
   programmer learn it?
3. **Promises that someone can act.** `anyone can remove(n)` fails for no good reason when `remove` can mix with
   actions whose amounts are in the redeemer. This looks like the easiest one, and is worth fixing even if the
   others fail.

## What success looks like

Best first. Stop at the highest level that is worth its cost, and say why you stopped there.

- **All four actions mix.** `exchange.vow` has no `alone`. `solvent` and `exit` are proved, trades still combine
  with each other, and the last provider can still leave with everything.
- **`add` mixes with trades**, and `remove` stays `alone`.
- **Nothing mixes, and we know why.** The smallest example that a sound, fast and general method can't handle,
  with an explanation. This is a useful result, not a failure.

At any level:

- A false promise still fails. In particular, `remove` mixed with trades at the current price is a theft, and row 18
  of `tests/broken.tsv` guards it. Adapt that row if the source changes, but keep a guard for this theft.
- "Proved" must mean proved for the mix we want. Look at `vow rules` and play a transaction with the mix.
  A promise can be proved only because the compiler separated the actions.
- `Proof.check` stays small and independent of the search. If it learns a new rule, explain in one paragraph why the
  rule is sound.

## Limits

- **General, not special.** No case for exchanges, for products of two reserves, or for one shape of formula. If an
  idea only helps this protocol, record it as rejected.
- **Bounded time.** No search whose time can explode. Measure `vow check` on every protocol before and after, true and
  false promises alike. A true promise of `exchange` takes 0.2 s today, and checks should keep feeling instant. A
  slower failure is a cost too: `add` mixed at the current price takes 5 s to fail.
- **Cost on chain.** Report fees and script sizes against today's `exchange`, and against the Aiken version in
  `bench/`. If the script gets more expensive for people who only trade, say so prominently. `./verify` requires Vow
  to be cheaper than Aiken in every scenario. If the behavior changes, the Aiken version must do the same thing, as
  cheaply as it can.
- **Small.** Count the lines added to `src/`. Prefer a change that replaces an existing rule to one that adds
  a rule beside it.
- **The language.** Prefer no new syntax. Allowing something that exists in one more place is better than a new word.

## How to work

- Create a branch from `main`. Don't merge it, push it or publish anything.
- Before changing code, reproduce the table of the context file, to make sure that you start from the same facts. If
  something differs, trust what you measure and correct the file.
- Think a method through on paper before coding it: what it can prove, what it can't, and what bounds its time. Then
  try it on the smallest case.
- Search for existing work when it helps: proofs that a polynomial is never negative are well studied. Prefer
  methods that give a proof which a few lines can check. Never put anything about the user in a request to
  an outside service.
- Test a promising change on all protocols and on all rows of `tests/broken.tsv` early. A prover that finds more may
  also be slower everywhere, or remove checks from scripts, since scripts leave out whatever is proved.
- Commit on the branch when something works, with concise messages. Run `./verify` before each commit that changes
  `src/` or `protocols/`.

## What to deliver

1. The branch, with one commit for each independent improvement, so that each can be taken or left.
2. If a level is reached: `exchange.vow`, its journey with a transaction that mixes liquidity and trades, the
   Aiken version, `docs/reference.md`, and the section "When a mix is a theft" of `docs/tutorial/06-together.md`, all
   agreeing with each other. That section says what Vow can't do today, and introduces `alone`. If `exchange`
   doesn't need `alone` any more, find another honest example for it, or ask whether the keyword is still needed.
3. In `docs/decisions.md`, a short entry on what was chosen, what was rejected and why.
4. A final message with: the level reached, a before and after table (fees, script size, checking time, lines of
   code), what was tried and dropped, and a clear recommendation to merge or not. Write it for someone who knows
   Cardano and Vow but not the prover.

Delete the `exploration` folder in the last commit: what is worth keeping is then in the documents above.
