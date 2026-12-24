# Cardano PRIME fit

Dec 24, 2026 · @Matthieu

The Cardano PRIME audit is a realistic test bed for Vow, not a list of features to deliver. On paper, Vow could play a direct role in 15 of its 27 build gaps. The most useful lesson came from questioning the audit’s assumptions, several of which come from chains that execute step by step.

## How to use the audit

The audit scores Cardano 51.3 out of 100 against Ethereum at 96.3 and Sui at 72.3. It is careful about evidence, but three things limit what it can say about a language:

- **Its benchmarks come from other chains.** Reference products such as Uniswap v3, ERC-4626 and Morpho shape what counts as missing.
- **It counts languages rather than judging them.** Contract languages score 81.3, the highest category, for availability and maintenance. The score says little about how safe or readable contracts are.
- **Its builder survey is small.** It had 12 responses, 9 of them substantive, so a figure of 11% is one team.

Its evidence on market conditions is still useful: shallow liquidity, one dominant price feed, no live monitoring and few tools for controlled treasuries.

## Where the audit misreads Cardano

| Audit view | On Cardano | Lesson for Vow |
| --- | --- | --- |
| Flash loans are a missing lending feature (2.6) | Nothing moves during validation, so a transaction only has to balance | Define actions by before and after, never by steps |
| Every protocol must arrange an execution service (2.4) | Users can fill orders and exercise options directly; only busy shared state needs a queue | Every action works directly, and queueing is optional |
| Each integration is written per pair of protocols (2.9) | The ledger already composes contracts; descriptions and transaction builders are missing | Derive a complete description of every action |
| A shared executor must come before composability | Direct multi-protocol transactions need no executor | Treat them as separate problems |
| Vault shares are not portable without an ERC-4626 equivalent (2.5) | Shares are native tokens that any contract can hold; what is missing is a reliable way to value and redeem them | A vault standard is a claim, a value fact and a redeem action |
| Concentrated liquidity means a Uniswap v3-style pool (2.7) | Separate pools can each hold one range, as [Sundae v4](https://sundae.fi/blog/sundae-v4-announcement) does | Prefer many small states to one large one |
| Batchers provide protection from order manipulation | Whoever orders a batch can profit from the order | Remove order: one price per transaction |
| Wallets must simulate transactions before signing (2.2) | Inputs and outputs are fixed before signing; their meaning is what is unclear | Explain each action and its worst case |
| Indexers need contract events (2.4) | Every state change is already visible in the inputs and outputs | Derive typed history instead of adding event statements |
| Monitoring tools should pause contracts (2.21) | There is no universal pause, and a completed transaction cannot be stopped | A pause must be a declared power that never blocks exits |

The audit also names neither Cardano-Swaps nor Cardano-Loans, although their author lists a first version of each as live, with an audit completed in August 2025. Peer-to-peer loans matter here: each loan already sets its own terms, without a governance vote.

## The gaps and Vow’s role

These ratings judge whether Vow could express the on-chain part. Those with a [protocol](protocols) have been compiled and proved: vault (2.5), lending (2.6), exchange (2.7, without ranges), option (2.14), insurance (2.17), aftermarket and auction (2.18), launchpad and vesting (2.19), escrow and subscription (2.25), account (2.15, 2.20), regulated (2.16) and gifts (2.27). The others are design judgments. The audit’s 28th entry is a general thesis, so it is left out.

### Direct role: 15 gaps

| Gap | What Vow offers | Hard part that remains |
| --- | --- | --- |
| 2.4 Shared executor standard | No order to exploit within a transaction | A request format, not built. Requests can still be delayed or left out |
| 2.5 Vault standard | A pool with share claims and one price per transaction | Losses and lent-out assets |
| 2.6 Curated money markets | Markets anyone can open, each with its own curve, price source and limits | Contention on busy pools |
| 2.7 Concentrated liquidity | Independent ranges and pluggable price curves | Cost of curve arithmetic |
| 2.8 Automated liquidity manager | A keeper with narrow, provable powers | Strategy quality |
| 2.9 Application composability | Contracts safe in any company, with derived descriptions | Describing contracts not written in Vow |
| 2.10 Collateral rehypothecation | Claims that other protocols can hold as collateral | Chains of dependent risk |
| 2.14 Derivatives and options | Divisible options; signed quotes as facts | Perpetuals need fast prices and funding |
| 2.16 Real-world assets and credit | Bonds, repayment schedules and permanent outcomes | Legal claims and regulated tokens |
| 2.17 On-chain insurance | Payouts triggered by a verified fact | Pricing risk |
| 2.18 NFT marketplace | Sales, bids and typed claims | Attracting users |
| 2.19 Launchpad | One-price sales, refunds, vesting | Contention at launch |
| 2.21 Runtime threat detection | Promises reused as live monitors | Only stated promises are watched |
| 2.24 Yield-bearing ADA | Direct staking for personal positions; shares for pooled ADA | Pool selection and governance |
| 2.25 Business payments | Invoices, escrow and refunds | Fiat ramps |

### Supporting role: 8 gaps

| Gap | What Vow offers | What it cannot supply |
| --- | --- | --- |
| 2.1 EVM bridge | Safe locking and minting against a verified message | Trust in the bridge’s verifiers |
| 2.3 Incentive engine | One reward claim per user | Off-chain measurement and reach |
| 2.12 Yield-bearing stablecoin | Share accounting | Reserves; already live |
| 2.13 Collateral pricing | Replaceable price sources with freshness limits | An honest, independent feed |
| 2.15 Multisig | Smart accounts whose spending rules any protocol can accept | Wallet interface |
| 2.20 AI and agents | The same smart accounts, with limits for each agent | Agent quality |
| 2.23 Compute markets | Transferable claims on a service | Proof that the service was delivered |
| 2.27 Loyalty and gift cards | Claims with expiry and spending rules | Merchant network |

### No role: 4 gaps

The EVM and Cardano wallet (2.2), dominant dollar issuance (2.11), third-party stablecoin issuance (2.22) and the Web2 business pathway (2.26) depend mainly on products, issuers and partnerships. Readable signing data from Vow would still help wallets.

## What the gaps demand from the language

Peer-to-peer protocols give each position an owner. Most PRIME gaps instead involve pooled funds, outside prices, limited administrators and busy shared state. Steer’s draft vault standard documents many of these problems, and its design notes were the main test.

| Demand | Where it appears | Vow’s answer |
| --- | --- | --- |
| Many users act on one state | Vaults, exchanges, lending, insurance | Simultaneous actions whose contributions add up |
| Users need fair treatment in a batch | Exchanges, launches, vaults | One price per transaction and no order |
| Many users share one pool | Vaults, lending, insurance, staking | Claims in any quantity |
| Users cannot all reach a busy pool | Every shared pool | Not answered yet: a request would be another state |
| Contracts rely on prices, curves or approvals from others | Lending, exchanges, insurance, bridges | Facts checked in the same transaction |
| Administrators and agents need limited powers | Curators, keepers, treasuries, AI agents | Named roles and smart accounts |
| Something may happen only once per user | Rewards, launches, votes, registries | Not answered yet |
| Interest builds up over time | Lending, bonds, fees | Elapsed time read as a range, resolved against whoever submits |
| Delegation and control differ | Staked collateral, liquid staking | `staked by`, separate from who may act |
| Tokens carry issuer rules | Equity, bonds, regulated funds | Holders must be on the issuer's roster, as in [regulated.vow](protocols/regulated.vow) |

**The time rule prevents a real attack.** In a small model, a loan with true debt of 1,008 had a liquidation limit of 1,080. A liquidator who chose a validity window ending two years ahead could make it look overdue. Using the bound least favorable to the liquidator blocked this.

**Simultaneous pools held up in a small model.** More than 146,000 random vault transactions mixed deposits and withdrawals at one price. Share value never fell for those who stayed. This tests the arithmetic, not a contract.

### Programmable tokens are the hardest case

[CIP-113](https://developers.cardano.org/docs/developers/curriculum/native-tokens/programmable-tokens/) keeps regulated tokens at one shared script address, where only the staking part identifies the holder. Three consequences follow:

- A Vow state, which is one UTxO, cannot hold such a token today.
- An issuer may be able to freeze or seize tokens, so some promises become conditional.
- A frozen token can [block other assets in the same UTxO](https://cryptoslate.com/?p=569354), so it must be stored separately.

Regulated equity, bonds and funds all depend on solving this well.

## What the test bed shows

The same six concepts cover personal positions, shared pools and administered markets. The gaps called for better semantics rather than more features.

- **Best evidence for the design:** simultaneity turns several apparent weaknesses into strengths, including fair batches and lending without flash loans.
- **Hardest unsolved cases:** regulated tokens, busy lending pools, loss sharing and perpetuals.
- **Outside any language:** liquidity, issuers, bridges’ verifiers, honest prices and distribution.

## Sources

- Cardano DeFi Ecosystem Audit, AlphaGrowth, data from August 13 to 22, 2026 (PDF supplied by the author of this document)
- Cardano PRIME Quarterly Report 1, September to November 2026 (PDF supplied by the author of this document)
- [Cardano Tokenized Vault Standard](https://github.com/SteerProtocol/cardano-tokenized-vault-standard), Steer Protocol
- [Sundae v4 announcement](https://sundae.fi/blog/sundae-v4-announcement), Sundae Labs
- [Cardano-Swaps versions](https://github.com/fallen-icarus/cardano-swaps/blob/main/VERSIONS.md) and [Cardano-Loans versions](https://github.com/fallen-icarus/cardano-loans/blob/main/VERSIONS.md)
- [Programmable tokens](https://developers.cardano.org/docs/developers/curriculum/native-tokens/programmable-tokens/), Cardano developer documentation
- [CIP-113 freezes and shared UTxOs](https://cryptoslate.com/?p=569354), CryptoSlate
