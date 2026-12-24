# Vow: a language for Cardano protocols

Dec 24, 2026 · @Matthieu

## Summary

Vow is a proposed language for Cardano protocols. It rests on one idea: **a transaction is an equation, not a program**. Everything in a transaction happens at once, and every contract involved must accept the result.

Developers describe what exists, what may flow and what must stay true. The compiler derives the validators, minting policies, transaction descriptions and proofs. Nobody writes a validator by hand.

The core has six concepts: **state, claim, action, flow, fact and promise**. Vaults, exchanges, smart accounts and lending markets are libraries built from them, not language features.

The design makes three bets:

- **One moment.** Contracts state relations between before and after. There are no steps to order, interrupt or exploit.
- **The code is the specification.** A reader should learn what a protocol does, and what each party can lose, from the source alone.
- **Safe in any company.** A Vow contract keeps its own promises beside any other contract, careless or hostile. It promises nothing about the others.

Vow is a paper design. No contract has been compiled, proved or benchmarked. The arithmetic of the vault, exchange and option examples has been tested in a small model.

## Design principles

1. **Follow the ledger.** Vow expresses what Cardano does naturally and imports no idea that depends on step-by-step execution.
2. **Keep the core small.** A new concept must serve several unrelated protocols. Anything else belongs in a library.
3. **Protect only what is ours.** Other contracts can be wrong, hostile or replaced. A promise may depend on them only if it says so.
4. **Users keep control.** Personal positions keep their owner’s delegation and voting rights. Pooled funds issue claims that their holders can redeem.
5. **Power is declared.** Every administrator is a named role, and the compiler lists exactly what that role can do.
6. **Being stuck is as bad as being robbed.** Every state needs a way out, with its conditions stated.
7. **Nothing is trusted silently.** Every promise is marked proved, tested or assumed, and the list is public.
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
| Claim | `claim Share of Pool` | A transferable token issued by a state; it is created when it leaves that state and destroyed when it returns | Unbacked shares and unsellable positions |
| Action | `redeem(s) by anyone` | Who may act, when, and which flows result | Missing permission or time checks |
| Flow | `caller -> pool : n asset` | Value moving from one party or state to another; one end is always the caller or a state of this protocol | Double satisfaction and lost value |
| Fact | `given price from oracle` | A statement checked in the same transaction | Unverified, stale or replayed information |
| Promise | `promise fair: …` | A property to prove, test or assume | Hidden behavior |

**Flow is the only way to move value.** Paying, depositing, issuing, burning and withdrawing are all flows, so an action reads like a ledger entry. A flow to someone else, such as `caller -> writer`, is set aside for them inside the protocol until they collect it.

**Authority is a fact.** `by owner` means “given the owner’s approval”. The owner may be a key, a group such as `2 of [a, b, c]`, a script, or a smart account with its own spending rules.

A few modifiers refine these concepts:

| Modifier | Purpose |
| --- | --- |
| `staked by maker` | Who controls delegation and voting for the ADA in a state |
| `found by give, want` | Lets anyone list matching states from the chain |
| `unique by user` | Allows at most one matching state, such as one reward claim per user |
| `before t`, `after t` | Statements about the transaction’s validity interval |
| `rounding for pool` | Names who gains the remainder of a division |
| `find x where …` | Lets the builder search while the script only checks |
| `max 8` | Limits the size of collections and numbers |
| `alone` | Prevents an action from sharing a state with others in the same transaction |
| `when empty` | Says what happens when a state holds no claims or shared value |
| `ends as Repaid` | Records a permanent, labelled outcome |

Two more modifiers mark the protocol’s edge: `direct` sends a payment outside it, and `offers` publishes a statement others may rely on.

Five rules apply everywhere:

- **Amounts are positive.** Deposits that earn no shares and trades that move nothing are rejected.
- **Time is a range.** Elapsed time comes from the validity interval, and the uncertainty always counts against whoever submits. Interest needs no special syntax.
- **Additions combine; transformations do not.** Many deposits can share a transaction. A state can become something else only once.
- **Encodings are derived.** Datums, token names, signed messages and hashes come from types, so two different values never share an encoding.
- **Storage is chosen by the compiler.** A state is a logical object and may occupy several UTxOs. This keeps regulated tokens separate, as [CIP-113](https://developers.cardano.org/docs/developers/curriculum/native-tokens/programmable-tokens/) requires them to sit at a shared address.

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

```
protocol CoveredOption

  type Terms(premium: Money, strike: Price, until: Time)

  state Listed(writer: Party, give: Money, want: Asset, menu: List<Terms, max 8>)
    holds give, staked by writer, found by give.asset, want

  state Written(writer: Party, give: Asset, strike: Price, until: Time)
    holds give, staked by writer, found by give, strike.asset

  claim Exercise of Written

  list(give, want, menu) by writer
    writer -> new listed : give

  cancel by writer
    listed -> writer : give
    listed ends as Withdrawn

  buy(t in menu) by anyone, before t.until
    caller -> writer : t.premium
    listed becomes written(writer, give.asset, t.strike, t.until)
    written -> caller : give.amount Exercise

  exercise(n) by anyone, before until
    caller -> written : n Exercise
    caller -> writer : n * strike, rounding for writer
    written -> caller : n give

  lapse by writer, after until
    written -> writer : rest
    written ends as Lapsed

  when written empty
    written ends as Exercised

  promise covered:    before until, any holder can exercise without the writer
  promise paid:       before until, give leaves only if the strike is paid
  promise exclusive:  exercise and lapse are never both possible
  promise recovered:  after until, the writer alone can recover what remains
```

For `exercise`, the derived script needs to check only four things:

1. The `Written` state is genuine, and its remaining units equal its remaining claims.
2. The exercised claims are destroyed.
3. The transaction’s validity interval ends before `until`.
4. The full strike payment is set aside where only the writer can collect it.

The writer has no action on a sold option before expiry. Payments wait in separate states, so collecting them never disturbs the option. Any earlier action on the option itself would weaken `covered`, because it would consume the UTxO that a pending exercise needs.

## Second example: a shared vault

A vault pools one asset and issues shares. The compiler tracks the share supply, so the pool needs no declared fields.

```
protocol Vault(asset: Asset)

  state Pool holds asset
  claim Share of Pool

  open(n) by anyone
    caller -> new pool : n asset
    pool -> caller : n Share

  deposit(n) by anyone
    caller -> pool : n asset
    pool -> caller : n * Share.supply / pool.asset Share, rounding for pool

  redeem(s) by anyone
    caller -> pool : s Share
    pool -> caller : s * pool.asset / Share.supply asset, rounding for pool

  when pool empty
    rest -> caller
    pool ends as Closed

  promise fair:    no transaction lowers the value of another holder's shares
  promise exit:    anyone whose shares are worth at least 1 unit can redeem alone
```

- **Everyone gets the same price.** All deposits and withdrawals in a transaction use the value before it.
- **No permission is needed to redeem.** Returning a share proves that the caller owned it.
- **Exact contents block silent donations.** Assets sent to the address are not part of the genuine pool and cannot distort the share price.
- **This is only the base case.** Lent-out assets, fees and losses need extra state and a stated order for absorbing losses.

## Third example: an exchange with one price

This exchange gives every trader in a transaction the same price. That price has a simple closed form for a constant-product pool.

```
protocol Exchange(a: Asset, b: Asset, fee: Fraction)

  state Pool holds a, b
  claim Lp of Pool

  let price = (pool.b + total sellB.n) / (pool.a + total sellA.n)

  sellA(n) by anyone
    caller -> pool : n a
    pool -> caller : n * price * (1 - fee) b, rounding for pool

  sellB(n) by anyone
    caller -> pool : n b
    pool -> caller : n / price * (1 - fee) a, rounding for pool

  promise solvent:  no trade lowers pool.a * pool.b per unit of Lp
  promise equal:    all traders in a transaction get the same price
```

In a small model with no fee, 100,000 random batches never reduced the pool’s product. When trades ran in sequence, a trader’s result varied from 17,470 to 20,790 depending on order. With one price, it was always 19,074.

An attacker who bought just before a victim made 4,751 in sequence. The same attempt inside one batch made nothing.

**Limits of this result.** An executor can still leave orders out, or trade before and after the batch in separate transactions. [Research on batch exchanges](https://arxiv.org/pdf/2610.36635) also shows that one price does not remove every incentive to misreport an order.

**Combinations need their own proof.** Suppose a provider could also withdraw at the old reserves in the same transaction as a large trade. In the model, this could take most of what other providers owned. The compiler must therefore prove each promise for every mix of actions, and suggest `final` values or `alone` when a mix fails.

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

**Every promise has a public status.** *Proved*, *tested* or *assumed* goes into a certificate published with the script hash. Typical assumptions are the minimum UTxO value, an honest price source, and a token issuer that will not freeze or seize assets.

**The compiler is not trusted.** It proves that each compiled script matches its source, and a small independent kernel checks that proof. Proofs also cut cost: a check already implied by the ledger rules or by another check is removed.

Input Output’s Lean 4 tools already [check stated properties of compiled UPLC](https://iog.io/news/automated-formal-verification-for-cardano-smart-contracts) from any source language, returning a proof or a counterexample. They are the natural starting point.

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
| Money we set aside for people | Whether others count payments correctly |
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

Vow sets money aside by default. A search of small transactions confirmed the difference. When two contracts each owed Alice 100, a tagged payment could leave her with 100 in total. Setting the money aside always left her with 200.

This choice also simplifies the language:

- Payments need no tags, so they cannot conflict with a datum that another script requires.
- Money can wait for whoever holds a claim, so selling a bond carries its future payments with it.
- Any key, group or script can be paid, because collecting only requires its approval.

An action may still pay `direct` to an address when convenience matters more. The certificate then says that another contract could count the same payment.

### Combining protocols

For example, a lender could claim defaulted collateral and use it to exercise a put option in the same transaction. The two contracts need not know about each other. The option must expire after the loan does.

### Relying on others

`given` is the only way to let the outside in. One contract can rely on a statement that another has checked in the same transaction:

```
liquidate(p: Position) by anyone
  given price: Price(p.collateral, loan) from oracle, at most 2 minutes old
  require owed(p) > p.amount * price * limit
```

A fact has one of three sources: a genuine state that is read without being spent, a script that vouches for the statement, or a signed message. A signed message is bound to its protocol, purpose and expiry, so it cannot be replayed elsewhere.

This one concept covers prices, configuration, pluggable curves, approvals, compliance checks, bridge messages and market-maker quotes.

The protocol names the sources it accepts. A valid fact proves who made the statement, not that it is true.

**The compiler tracks this dependence.** Every promise shows what it relies on, and a promise that touches a fact can never appear unconditional:

| Promise in a lending market | Depends on |
| --- | --- |
| Repaying always releases the collateral | Nothing outside |
| Each depositor’s share of the pool is counted correctly | Nothing outside |
| Loans stay covered by collateral | The price source |
| Withdrawn tokens can be used freely | The token’s issuer |

**Exits may not depend on facts.** If a price source fails, users must still be able to repay and leave. The compiler rejects a state whose only way out needs the outside world, unless the source says so explicitly.

**Promises count units, not value.** A vault can guarantee a number of tokens, never what they are worth.

The reverse also exists. With `offers`, a protocol publishes a statement that others may rely on, such as the value of a vault share. It uses amounts from before the transaction, so nobody can distort it within that transaction.

### Requests on shared state

Personal positions rarely need an intermediary: a user can fill an order or exercise an option directly. Shared pools are different, because only one transaction can spend a given UTxO. Every action can therefore be used in two ways:

- **Direct:** the user submits it immediately.
- **Queued:** the user locks the funds in a request, and anyone can execute it later under the same rules.

Every request has the same shape: the action and its arguments, a minimum result, a deadline, a tip, a delivery address and a cancellation right. One executor can therefore serve every Vow protocol.

An executor may combine many requests in one transaction. It cannot change their terms, and there is no order for it to exploit inside that transaction. It can still delay a request or leave it out, so anyone may act as an executor and the owner can always cancel.

### Working with existing contracts

Every Cardano language compiles to UPLC, so Vow contracts can share transactions with contracts written in any of them. Vow’s own promises still hold. A person using a foreign contract in the same transaction still carries that contract’s risks.

An existing contract needs an action manifest: the inputs, outputs, mints, signatures and time bounds of each action. CIP-57 blueprints describe datums and redeemers, but not these.

## Compiler output and developer experience

One source file produces:

- on-chain scripts in UPLC, targeting an explicit ledger version
- an action manifest for transaction builders, wallets and executors
- queries that find and decode the protocol’s states
- tests, proofs and the public certificate
- monitors that check the same promises on live transactions

The tools around it make failure visible early:

- **Live adversary.** A pane beside the code keeps trying to rob, freeze or disrupt the protocol. It also searches for profitable misbehavior, which is tested rather than proved.
- **Behavioral diffs.** A review shows which transactions become valid or invalid, not just which lines changed.
- **Budgets.** `exercise within 10% of tx limits` fails the build when exceeded and names the costly line.
- **Transaction replay.** Developers can step through a real transaction in Vow source.
- **Readable signing.** Wallets show the net effect and the worst case before the user signs.
- **Explicit upgrades.** Users move personal positions themselves. A shared pool can move only through a declared action with notice and time to exit.

## Test against four DeFi protocols

On paper, Vow can express the goals of Fallen Icarus’s exchange, loan, option and aftermarket protocols. They are a demanding test because users keep custody and delegation, and positions are discoverable, tradable and composable.

| Protocol | Fit | Key promise | Design question it raises | Published throughput to match |
| --- | --- | --- | --- | --- |
| [Exchange](https://github.com/fallen-icarus/cardano-swaps) | Strong | A maker never receives less than their price | Should crossed two-way quotes be rejected? | 25 swaps per transaction |
| [Loans](https://github.com/fallen-icarus/cardano-loans) | Good | Collateral moves only after a missed obligation, never a price change | Should payments go to a fixed address or follow the bond? | 8 acceptances or 11 partial payments |
| [Options](https://github.com/fallen-icarus/cardano-options) | Strong | The holder can exercise without the writer | Should buying an expired option be rejected? | 8 purchases or 13 exercises |
| [Aftermarket](https://github.com/fallen-icarus/cardano-aftermarket) | Good | The buyer gets the claim they saw, still live | Where should bids sit so bidders keep delegation? | Not reviewed |

Setting payments aside for the holder of a bond answers the loan question by default: selling the bond needs no address update. Lenders must collect their payments, so `direct` remains available.

**Audit check.** The exchange’s [September 2026 audit](https://github.com/fallen-icarus/cardano-swaps/blob/main/audits/v2/2026-09-21-txpipe.pdf) listed six findings, none critical or major. By design, Vow would prevent three: unchecked reference scripts, ambiguous token names and malformed ADA identifiers. A derived credential check would address a fourth. The other two concern a deliberate expiry rule and code formatting. This was judged with hindsight, so it is encouraging rather than proof.

These protocols mostly use personal positions. Pooled and administered protocols are tested against the Cardano PRIME gaps in Cardano PRIME fit.

## Test against known failures

Cardano’s developer portal lists [18 vulnerabilities](https://developers.cardano.org/docs/developers/curriculum/smart-contracts/security/vulnerabilities/overview/). On paper, Vow rules out 13 by design, reduces 4 and leaves 1. This assumes a correct compiler, and covers only contracts written in Vow.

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

Seven questions remain open:

1. **Combinations:** can the compiler prove every mix of simultaneous actions automatically, for any number of participants?
2. **Cost:** can generated scripts match hand-optimized ones?
3. **Reach:** which useful protocols truly need a sequence inside one transaction, and are they better split across several?
4. **Collecting payments:** is a later collection acceptable to users by default, and can wallets make it invisible?
5. **Split storage:** how can a state spread over several UTxOs stay consistent and affordable?
6. **Losses:** should loss order and insolvency be a library pattern, or does safety require compiler support?
7. **Ledger changes:** what should Vow gain from [nested transactions](https://cardano.org/glossary/dijkstra/) and [account deposits](https://cips.cardano.org/cip/CIP-0159)? Additive deposits suit its model, but two contracts might count the same account deposit.

## The standard to meet

Vow succeeds only if it becomes the best way to write a Cardano protocol, not just the safest. The goals below set the bar:

- **Readable:** a non-programmer can say what each party may gain or lose after reading the source.
- **Short:** a vault or exchange fits on one screen, and an ordinary protocol needs no escape hatch.
- **Proved:** routine promises need no manual proof, and every failure comes back as a concrete transaction.
- **Cheap:** compiled scripts cost no more than expert hand-written ones, because proved checks are removed.
- **Universal:** a Vow contract can share a transaction with any other contract, with no code written for the pair and no promise weakened.
- **Durable:** the core stays small enough for one person to understand completely.

The work should start with the hardest idea:

1. **Formalize one moment.** Define states, claims, flows, facts and time as relations between before and after.
2. **Prove combinations.** Show that a promise can be checked for any number of simultaneous actions, using the exchange as the test.
3. **Prove the examples.** Complete the option, vault and exchange with machine-checked proofs.
4. **Compile with proof.** Generate scripts whose match with the source is checked, then optimize aggressively.
5. **Grow by libraries.** Build lending, smart accounts, auctions and insurance without extending the core. Each need for a new concept is evidence that the core is wrong.

**What would prove the design wrong:** combinations that cannot be checked automatically, common protocols that need steps, or costs that no optimizer can bring near hand-written scripts. The second and fourth stages should reveal this early.
