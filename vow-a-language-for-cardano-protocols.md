# Vow: a language for Cardano protocols

Dec 24, 2026 · @Matthieu

## Summary

Vow is a language for Cardano protocols. It rests on one idea: **a transaction is an equation, not a program**. Everything in a transaction happens at once, and every contract involved must accept the result.

Developers describe what exists, what may flow and what must stay true. The compiler derives the validators, minting policies, transaction descriptions and proofs. Nobody writes a validator by hand.

The core has six concepts: **state, claim, action, flow, fact and promise**. Vaults, exchanges, smart accounts and lending markets are libraries built from them, not language features.

The design makes three bets:

- **One moment.** Contracts state relations between before and after. There are no steps to order, interrupt or exploit.
- **The code is the specification.** A reader should learn what a protocol does, and what each party can lose, from the source alone.
- **Safe in any company.** A Vow contract keeps its own promises beside any other contract, careless or hostile. It promises nothing about the others.

This document is the reasoning behind the design. The compiler exists: [the reference](docs/reference.md) is the language as built, [the protocols](protocols) are its examples, and [the decisions](docs/decisions.md) explain each departure from this design.

Not built: queued requests, `unique by`, `offers`, signed messages as facts, states spread over several UTxOs.

## Design principles

1. **Follow the ledger.** Vow expresses what Cardano does naturally and imports no idea that depends on step-by-step execution.
2. **Keep the core small.** A new concept must serve several unrelated protocols. Anything else belongs in a library.
3. **Protect only what is ours.** Other contracts can be wrong, hostile or replaced. A promise may depend on them only if it says so.
4. **Users keep control.** Personal positions keep their owner’s delegation and voting rights. Pooled funds issue claims that their holders can redeem.
5. **Power is declared.** Every administrator is a named role, and the compiler lists exactly what that role can do.
6. **Being stuck is as bad as being robbed.** Every state needs a way out, with its conditions stated.
7. **Nothing is trusted silently.** Every promise is marked proved, not proved or assumed, and the list is public.
8. **Contention is visible.** The compiler reports which actions compete for the same UTxO.
9. **Dangerous defaults do not exist.** There is no current time, unrounded division, zero amount, raw datum or unlimited recursion.
10. **Cost is part of the design.** Budgets are declared in the source, and exceeding one fails the build.

## Language model

### One moment

Cardano scripts do not run one after another. They all judge the same complete transaction, and nothing moves while they do so. Vow makes this its basic rule:

- `pool.asset` means the amount **before** the transaction.
- `total sell.n` means the sum **across** the transaction.
- `final pool.asset` means the amount **after** the transaction.

There is no other moment, so Vow has no “then”. Many people can act on the same state in one transaction because their contributions simply add up.

This has three consequences:

- **Flash loans are unnecessary.** Someone can borrow, trade and post the purchased collateral in one transaction, because only the final balance must hold.
- **Order inside a transaction cannot be exploited.** There is no order.
- **Shared limits use final values.** Two withdrawals of 700 from a pool of 1,000 each look valid alone. Vow rejects checks that several actions could pass by relying on the same money.

### Six concepts

| Concept | Example | Meaning | What it prevents |
| --- | --- | --- | --- |
| State | `state Pool holds asset` | Typed data and exact contents, genuine only if created by a valid action | Forged datums, stray assets, unchecked fields |
| Claim | `claim share of Pool` | A transferable token issued by a state; it is created when it leaves that state and destroyed when it returns | Unbacked shares and unsellable positions |
| Action | `redeem(s) by anyone` | Who may act, when, and which flows result | Missing permission or time checks |
| Flow | `anywhere -> pool : n asset` | Value moving from one party or state to another; one end is always `anywhere` or a state of this protocol | Double satisfaction and lost value |
| Fact | `given price: Quote from oracle` | A statement checked in the same transaction | Unverified, stale or replayed information |
| Promise | `promise fair: …` | A property to prove or assume | Hidden behavior |

**Flow is the only way to move value.** Paying, depositing, issuing, burning and withdrawing are all flows, so an action reads like a ledger entry. A flow to someone else, such as `anywhere -> writer`, goes to their address, marked with the state that pays.

**Authority is a fact.** `by owner` means “given the owner’s approval”. The owner may be a key, a group such as `2 of [a, b, c]`, a script, or a smart account with its own spending rules.

Five rules apply everywhere:

- **Amounts are positive.** Deposits that earn no shares and trades that move nothing are rejected.
- **Time is a range.** Elapsed time comes from the validity interval, and the uncertainty always counts against whoever submits. Interest needs no special syntax.
- **Additions combine; transformations do not.** Many deposits can share a transaction. A state can become something else only once.
- **Encodings are derived.** Datums, signed messages and hashes come from types, so two different values never share an encoding.
- **A state is one UTxO.** States that belong to another one hold what must stay separate.

## First example: a covered option

A writer locks an asset and offers a choice of terms. A buyer pays the premium and receives one claim per unit. Each claim can buy one unit at the strike price before expiry, so claims can be split, traded and exercised separately.

*Diagram: A purchased option ends in exactly one of two ways (covered option · 2 live states, 3 outcomes)*

+ Listed
+ Written
+ Exercised (highlighted)
+ Lapsed (highlighted)
+ Withdrawn
+ Listed → Written: buy, by anyone · pays premium, receives claim
+ Listed → Withdrawn: cancel, by writer
+ Written → Exercised: exercise, by holder · before expiry
+ Written → Lapsed: lapse, by writer · after expiry

The source is [option.vow](protocols/option.vow).

For `exercise`, the derived script needs to check only four things:

1. The `Written` state is genuine, and its remaining units equal its remaining claims.
2. The exercised claims are destroyed.
3. The transaction’s validity interval ends before `until`.
4. The full strike is paid to the writer, in an output marked for this option.

The writer has no action on a sold option before expiry. Any earlier action on the option itself would weaken `covered`, because it would consume the UTxO that a pending exercise needs.

## Second example: a shared vault

A vault pools one asset and issues shares. The compiler tracks the share supply, so the pool needs no declared fields.

The source is [vault.vow](protocols/vault.vow).

- **Everyone gets the same price.** All deposits and withdrawals in a transaction use the value before it.
- **No permission is needed to redeem.** Whoever returns a share owned it.
- **Exact contents block silent donations.** Assets sent to the address are not part of the genuine pool and cannot distort the share price.
- **This is only the base case.** Lent-out assets, fees and losses need extra state and a stated order for absorbing losses.

## Third example: an exchange with one price

This exchange gives every trader in a transaction the same price. That price has a simple closed form for a constant-product pool.

The source is [exchange.vow](protocols/exchange.vow).

**What `solvent` must say.** An earlier version promised that no trade lowers `pool.a * pool.b` per unit of `lp`. That is the wrong measure. The product grows with the square of the pool, so withdrawing half of an honest pool divides the product by four but the claims by two, and appears to be a loss. The promise compares with the square of the claims: `never lowers pool.a * pool.b / (lp.supply * lp.supply)`. It is proved for every action, not only trades.

In a small model with no fee, 100,000 random batches never reduced the pool’s product. When trades ran in sequence, a trader’s result varied from 17,470 to 20,790 depending on order. With one price, it was always 19,074.

An attacker who bought just before a victim made 4,751 in sequence. The same attempt inside one batch made nothing.

**Limits of this result.** An executor can still leave orders out, or trade before and after the batch in separate transactions. [Research on batch exchanges](https://arxiv.org/pdf/2610.36635) also shows that one price does not remove every incentive to misreport an order.

**Combinations need their own proof.** Suppose a provider could also withdraw at the old reserves in the same transaction as a large trade. In the model, this could take most of what other providers owned. The compiler therefore proves each promise for every mix of actions. In the exchange, the price of trades therefore counts the liquidity that moves beside them, and all four actions can share a transaction.

## Promises and proofs

Promises are the part of a Vow program that people review. They come in four kinds:

| Kind | Question | Example |
| --- | --- | --- |
| Safety | Can value be taken wrongly? | A maker never receives less than their price |
| Liveness | Can funds get stuck? | After expiry, the writer alone can recover everything |
| Independence | Does it depend on something it should not? | No loan action reads a market price |
| Power | What can each role do? | A curator can lower limits but never withdraw funds |

**Proof method.** A genuine state can come only from valid actions. An invariant therefore holds if every permitted mix of actions preserves it, whatever else the transaction contains.

**Counterexamples are transactions.** A failed proof returns a sequence that can be replayed. For example, an auction with a very low reserve can accept a bid too small to form a valid output, which locks the item.

**Every promise has a public status.** *Proved*, *not proved* or *assumed* goes into the certificate that `vow build` gives with the scripts.

**The compiler is not trusted.** Each compiled script is compared with the formula it comes from, and a small checker replays every proof. Proofs also cut cost: a check already implied by the ledger rules or by another check is removed.

## Composition

Composition belongs to the transaction, not to the language. If every script accepts a transaction, it is valid, so Vow has no composition construct and combining protocols needs no new contract.

*Diagram: Contracts are written once; combinations need no new code (transaction-level composition · from contracts to ledger)*

+ Vow contract · such as an option
+ Existing contract · such as a loan in Aiken
+ Action manifest · derived by the compiler
+ Action manifest · written once per protocol
+ Generic builder (highlighted) · combines chosen actions, balances assets and shows the net result
+ One transaction · signed by the user
+ Cardano ledger · each script judges its own part; all must accept
+ Vow contract → Action manifest · derived by the compiler
+ Existing contract → Action manifest · written once per protocol
+ Action manifest · derived by the compiler → Generic builder
+ Action manifest · written once per protocol → Generic builder
+ Generic builder → One transaction
+ One transaction → Cardano ledger

### The boundary

We cannot change, inspect or impose rules on other contracts. Vow therefore draws a line around each protocol. Another Vow protocol is outside that line too, and gets no special trust.

| Inside: we guarantee it | Outside: we assume nothing |
| --- | --- |
| Our states and what they hold | Other contracts, in any language |
| The claims we issue | Whether a token’s issuer is honest |
| Payments we mark for people | Whether others count payments correctly |
| What our scripts vouch for | Prices and statements from elsewhere |

**One rule replaces a list of precautions: a Vow contract cannot see the rest of the transaction.** Its source can mention only its own states, claims and flows, the approvals and facts it asks for, and time. Two properties follow:

- **Others cannot weaken us.** No outside activity can make our contract accept something its promises forbid.
- **We do not obstruct others.** Unrelated activity never makes our contract reject a transaction. Shared size, cost and time limits still apply.

For other contracts, Vow can only be a good neighbor. Our scripts never approve an empty set of actions, so their presence always means something definite.

### Paying someone else

Double satisfaction has two sides. Our contract might count one payment twice, or a careless foreign contract might count *our* payment as its own. We can prevent the first. In the second case our contract is correct, yet our user is short-changed.

| Method | We count it twice | Others can also count it | Cost |
| --- | --- | --- | --- |
| Plain payment to the person’s address | Possible | Possible | None |
| Tagged payment to their address | Prevented | Possible | None |
| Set aside inside our protocol | Prevented | Prevented, unless they are told to look there | A later collection and a temporary deposit |
| Reject unknown contracts | Prevented | Prevented | No composability |

Vow uses tagged payments. Setting money aside needs a second transaction, which costs the user at least 155,381 lovelace each time, and a temporary deposit. The remaining risk belongs to people who combine a Vow contract with a careless one, and the certificate states it. A protocol that wants money set aside can hold it in a state, as [auction.vow](protocols/auction.vow) does.

### Combining protocols

For example, a lender could claim defaulted collateral and use it to exercise a put option in the same transaction. The two contracts need not know about each other. The option must expire after the loan does.

### Relying on others

`given` is the only way to let the outside in. One contract can rely on a statement that another has checked in the same transaction:

```
type Quote(price: Ratio, at: Time)

liquidate by anyone
  given quote: Quote from oracle
  require time since quote.at <= 120_000
```

A fact is read from an output that holds the publisher's token. It is not spent.

This one concept covers prices, configuration, pluggable curves, approvals, compliance checks, bridge messages and market-maker quotes.

The protocol names the sources it accepts. A valid fact proves who made the statement, not that it is true.

**The compiler tracks this dependence.** The certificate lists every action that believes a fact, and a promise that someone `can` act fails if the action needs one. So users can still repay and leave when a price source fails, or the source must say otherwise.

**Promises count units, not value.** A vault can guarantee a number of tokens, never what they are worth.

### Working with existing contracts

Every Cardano language compiles to UPLC, so Vow contracts can share transactions with contracts written in any of them. Vow’s own promises still hold. A person using a foreign contract in the same transaction still carries that contract’s risks.

An existing contract needs an action manifest: the inputs, outputs, mints, signatures and time bounds of each action. CIP-57 blueprints describe datums and redeemers, but not these.

## Compiler output and developer experience

One source file gives the scripts, what each redeemer holds, the status of every promise and the assumptions. Checking takes less than half a second. A journey, one transaction a line, is at once a test, a budget and the starting point of attacks.

## Test against four DeFi protocols

All four are [written in Vow](protocols), with the differences listed in the [README](README.md). They are a demanding test because users keep custody and delegation, and positions are tradable and composable.

| Protocol | Fit | Key promise | Design question it raises | Published throughput to match |
| --- | --- | --- | --- | --- |
| [Exchange](https://github.com/fallen-icarus/cardano-swaps) | Strong | A maker never receives less than their price | Should crossed two-way quotes be rejected? | 25 swaps per transaction |
| [Loans](https://github.com/fallen-icarus/cardano-loans) | Good | Collateral moves only after a missed obligation, never a price change | Should payments go to a fixed address or follow the bond? | 8 acceptances or 11 partial payments |
| [Options](https://github.com/fallen-icarus/cardano-options) | Strong | The holder can exercise without the writer | Should buying an expired option be rejected? | 8 purchases or 13 exercises |
| [Aftermarket](https://github.com/fallen-icarus/cardano-aftermarket) | Good | The buyer gets the claim they saw, still live | Where should bids sit so bidders keep delegation? | Not reviewed |

Payments go to an address in the loan. Whoever holds the bond can change it.

**Audit check.** The exchange’s [September 2026 audit](https://github.com/fallen-icarus/cardano-swaps/blob/main/audits/v2/2026-09-21-txpipe.pdf) listed six findings, none critical or major. By design, Vow would prevent three: unchecked reference scripts, ambiguous token names and malformed ADA identifiers. A derived credential check would address a fourth. The other two concern a deliberate expiry rule and code formatting. This was judged with hindsight, so it is encouraging rather than proof.

These protocols mostly use personal positions. Pooled and administered protocols are tested against the Cardano PRIME gaps in Cardano PRIME fit.

## Test against known failures

Cardano’s developer portal lists [18 vulnerabilities](https://developers.cardano.org/docs/developers/curriculum/smart-contracts/security/vulnerabilities/overview/). By design, Vow rules out 13 by design, reduces 4 and leaves 1. This assumes a correct compiler, and covers only contracts written in Vow.

| Result | Vulnerabilities | Why |
| --- | --- | --- |
| Ruled out (13) | Double satisfaction, missing authentication, time handling, unbounded value, unbounded datum, arbitrary datum, other redeemer, other token name, missed input, signature domain separation, insufficient staking control, certificate deregistration, evaluation order | Developers never write the code where these mistakes occur |
| Reduced (4) | Token security, unbounded inputs, cheap spam, UTxO contention | Limits, positive amounts and compiler reports help, but design choices still matter |
| Not addressed (1) | Hash grinding | An author can still influence an on-chain hash |

That list is not where most problems lie. [Tweag’s review](https://www.tweag.io/blog/2026-07-23-cardano-audits-retrospective/) of more than 20 audits counted 276 findings:

| Nature | Findings | Critical |
| --- | --- | --- |
| Code quality | 91 | 0 |
| Unclear specification | 70 | 1 |
| Vulnerabilities | 44 | 24 |
| Design | 43 | 0 |
| Implementation bugs | 28 | 5 |

Vulnerabilities cause most critical findings, so preventing them is essential. But unclear specifications and design account for 113 findings, about 41%. This is why Vow treats readable source and explicit promises as its main product, not as documentation.

## Limits and open questions

Some limits no language can remove:

- **Wrong promises.** Vow can prove that a contract does what was stated, not that the statement was wise.
- **Outside facts.** It cannot make an oracle honest, enforce an unsecured loan or prove that a reputation is genuine.
- **Issuer control.** If an issuer can freeze or seize a token, promises about that token are conditional.
- **Contention and ordering.** A competing transaction can spend a state first, and an executor can choose which requests to serve. One price per transaction does not stop trading across several transactions.
- **Ledger limits.** Combined actions share one size and execution budget, need overlapping time bounds, and may clash with older Plutus versions.

What building it answered:

1. **Combinations** of any number of simultaneous actions are proved automatically, because their effects add up and only the net change matters.
2. **Cost** is below hand-optimized Aiken. `./verify` prints the comparison.
3. **Sequences** inside a transaction were needed by none of the protocols.
4. **Collecting payments** later is not worth a second transaction by default.

What remains open:

1. **Split storage:** how can a state spread over several UTxOs stay consistent and affordable?
2. **Losses:** insurance and lending let losses fall on all shares. A stated order of losses is untested.
3. **Ledger changes:** what should Vow gain from [nested transactions](https://cardano.org/glossary/dijkstra/) and [account deposits](https://cips.cardano.org/cip/CIP-0159)? Additive deposits suit its model, but two contracts might count the same account deposit.

## The standard to meet

Vow succeeds only if it becomes the best way to write a Cardano protocol, not just the safest. The goals below set the bar:

- **Readable:** a non-programmer can say what each party may gain or lose after reading the source.
- **Short:** a vault or exchange fits on one screen, and an ordinary protocol needs no escape hatch.
- **Proved:** routine promises need no manual proof, and every failure comes back as a concrete transaction.
- **Cheap:** compiled scripts cost no more than expert hand-written ones, because proved checks are removed.
- **Universal:** a Vow contract can share a transaction with any other contract, with no code written for the pair and no promise weakened.
- **Durable:** the core stays small enough for one person to understand completely.

**What would prove the design wrong:** combinations that cannot be checked automatically, common protocols that need steps, or costs that no optimizer can bring near hand-written scripts.
