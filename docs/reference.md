# The Vow language

A protocol says what exists, who may do what, and what must stay true. The compiler makes the
scripts. This page is the whole language: six concepts and the few words that refine them.

```
protocol Vault(asset: Asset, share_name: Bytes)

state Pool holds asset
claim share of Pool as share_name

open(n) by anyone
  anywhere -> new pool : n asset
  pool -> anywhere : n share

deposit(n) by anyone
  anywhere -> pool : n asset
  pool -> anywhere : n * share.supply / pool.asset share, rounding for pool

redeem(s) by anyone
  anywhere -> pool : s share
  pool -> anywhere : s * pool.asset / share.supply asset, rounding for pool

promise fair: never lowers pool.asset / share.supply
promise exit: anyone can redeem(s)
```

Protocols, states and types have a capital, and everything else is in `snake_case`. A claim is an asset, so it is
written like one: `n asset`, `n share`. This is a convention, which the compiler doesn't check.

## Protocol

`protocol Lending(asset: Asset, rate: Fraction, limit: Fraction, safe: Fraction) where limit <= safe`

The parameters of a protocol are the same for all its states, and whoever deploys the scripts chooses them. Promises are proved
for all values that meet some conditions, and no script checks these. The compiler finds most of them:

- Each value is one of its type. The policy of an `Asset` has 28 bytes and its name at most 32, or both are empty for ada. A
  `Fraction` is from 0 to 1, and a number isn't negative.
- Two assets that a state or an action uses under different names are different.
- A name for a claim has 1 to 31 bytes, and a list has as many approvers as an action needs from it.

`where` adds others, about parameters only, on the same line or on indented ones below. `vow check` lists what the types
don't already say, whatever it proves, `vow play` refuses a journey whose values break one, and
[clients can check them too](#finishing-a-script).

### A parameter, a field or a fact

What a protocol doesn't fix can be in three places. Ask first who may choose it, then what it costs:

| | Parameter | Field | Fact |
| --- | --- | --- | --- |
| Who chooses | whoever deploys the scripts | whoever creates the state | whoever holds the token of the state that says it |
| Can it change? | no, other values make another script | yes, by an action | yes, for everybody at once |
| What it costs | a script of its own, for each set of values | 44 lovelace a byte, in each output of the state | about 4,200 for each use |

- **Use a parameter for what users must obey.** If the fee of a marketplace were a field, a seller could create a listing with a
  fee of 0. Also use one where few sets of values serve many transactions, as in an exchange.
- **Use a field for what differs from one state to the next**, such as a price or an owner, and for what an action changes. It is
  also better if there are many sets of values with little use each, or if one transaction uses several of them.
- **Use a fact for settings that change** and that many states share, such as a fee that a vote can lower.

Assets and addresses are long, so they matter most: with fields, an exchange costs 3,400 more a transaction, and lending
7,000. [Decisions](decisions.md#parameters-are-for-what-users-must-not-choose) has the measurements. Two rules
limit the choice: `staked by` takes a field, and `as` takes a parameter or a text.

## One moment

Everything in a transaction happens at once, so there is no order and no "then".

| Written | Means |
| --- | --- |
| `pool.asset` | the amount before the transaction |
| `total sell_a.n` | the sum over all uses of an action in this transaction |
| `final pool.asset` | the amount after the transaction, in a `require` or a payment promise |
| `total loan.debt` | the sum over all states that belong to the same one, or in a promise, over all states of a kind that belongs to none |

Any number of people can act on the same state in one transaction. What they do adds up, and the
script checks the sum, so a division is rounded once for all of them. This is for actions that ask for the
same approvals, times, conditions and facts. An action that sets fields, pays someone, or creates or ends a
state can't be added up, so it is used once and with no other. `vow rules` shows which actions go together. An action
that uses the `total` of one that it can't meet is refused, because this total would always be zero.

## State

`state Loan(borrower: Owner, debt: Int) of Pool holds pledge, staked by borrower, where debt >= 0`

A state has fields and holds assets. Actions only move assets that it `holds`. Whoever creates it can put others in it,
which nothing checks: actions that keep the state leave them as they are, and `rest` includes them. The parts
after the fields are optional:

- `of Pool`: only actions on this `Pool`, which needs a claim, create and end the state. An action that
  uses both must end it.
- `staked by borrower`: who decides on the delegation and votes of its ada, a `Party`, an `Owner` or a
  `Key`. A `Party` whose address has no staking credential leaves it to nobody. With `staked by anyone`, whoever
  creates the state picks a staking credential or none, which stays the same while the state continues. Default:
  nobody.
- `where`: conditions that are true whenever the state exists. They are checked where an action could
  break them, and known everywhere else.

An action refers to a state by its name in lower case: `loan.pledge`, `loan.debt`. Inside an action
on `loan`, `debt` is enough. What `holds` lists names an asset, and with the state before it, how much of
it there is: with `holds price.asset`, `order.price.asset` is an amount of `price.asset`. A claim already
belongs to its state and stays out of `holds`.

## Claim

`claim share of Pool as share_name`

A token that the state issues and takes back, in any quantity. The policy mints 2^63 − 1 units once.
Issuing a claim moves a unit out of the state and returning it moves one back. `share.supply` counts
units outside the state. Whoever returns a claim
owned it, so `by anyone` is often enough. At most 2^62 − 1 can be out, so that nobody ever has enough to
fake a state. When the last claims return and nothing that the state
`holds` is left, the state ends, and the ada deposited for it goes with them. A state has at most one claim, and one
that belongs to another has none, see [why](decisions.md#claims-one-for-each-state).

`as` gives the token a name of 1 to 31 bytes: a text, or a parameter of type `Bytes`. Then the script creates only one
state, ever. The script knows the output that has to be spent for it, so only its owner can, and once the
state ends, there is no other. Journeys give this output to whoever creates the state first. Without `as`, a
script can create any number of states, each with a hash for the name of its claim, which nothing else has. A state
that another one `becomes` can't have a name.

A state without a claim proves nothing about who made it: anyone can lock assets in it, as with an
order or an escrow, and no script runs when they do. Such a state is **well-formed** when it is at the right
address, its numbers are not negative, its `where` holds, everyone it names can be paid or approve, its assets
differ, its groups are large enough, and it is smaller than 4,000 bytes. The compiler also makes a program that
tells this, which a wallet runs before using the state, for free. A promise that depends on this is
`proved for every well-formed Order`. Nothing can tell it for a state with a list of lists, and such a promise
about it is not proved.

When such a state `becomes` one with a claim, the new one is only known to meet the conditions of that
action that its own fields show. What else matters about it belongs in its `where`, and that action can
only pay someone whom the old state names.

## Action

`exercise(n) by anyone, before until`

- **Who:** `by anyone`, `by owner`, `by owner, agent` if both must approve, `by 2 of [a, b, c]`,
  `by 2 of owners`. Someone listed twice counts twice. An `Owner` is a key or a script, a `Party` is an address that also says where to pay,
  and a `Key` can only sign. A `Stealth` is someone who proves that they know a secret, without saying
  who they are. It can't be part of a group.
- **When:** `before t`, `after t`. The transaction's validity must lie entirely on that side.
- **Parameters:** `n` is a whole number above zero. Others have a type: `until: Time`. `t in menu` picks an
  element of a list.
- `alone`: nobody else uses the state in this transaction. An action whose effect is not proportional to its amounts, as
  in `n * pool.b / (pool.a + n)`, needs it. It is refused on an action that is used once and with no other anyway, see
  [One moment](#one-moment).

A name means one thing in an action, so a parameter can't be called like a field of the state, another
state or an action.

The lines below an action are flows, changes and requirements:

| Line | Effect |
| --- | --- |
| `anywhere -> pool : n asset` | a flow |
| `pool becomes pool(lent: lent + n)` | new fields. Those not mentioned stay |
| `listed becomes written(writer, ...)` | the state turns into another kind |
| `loan -> anywhere : rest` | the loan ends, and everything left after its other flows can go anywhere |
| `require n <= limit` | a condition |
| `let x = ...` | a name. At the top level it can take parameters, and doesn't see those of actions |
| `given q: Quote from oracle` | a fact |

## Flow

`from -> to : amount`

Value moves between a state, a named person and `anywhere`: everything else in the transaction, whoever it
belongs to. No script checks that end, and only `by` says who must approve. One end is `anywhere` or a state. The
amount is `n asset`, a `Money` such as `t.premium`, or `rest` to end a state and give its remainder to one person.
`new pool(...)` creates a state, and later flows of the same action reach it as `pool`. An action on a state
can create one state without claims beside it, of any kind: `coin -> new holding(to, unit) : n unit`.

`anywhere -> c.to : price * c.share, each c in cuts, rounding for c` pays everyone in a list, each in an
output of their own. It must come from `anywhere`, once in an action, and the amounts depend on nothing but the state and
the element. If another payment comes first, these outputs have no datum, so nobody in the list should be a
script that needs one.

- Payments to a person go to their address, marked with the state that pays, so the same payment never
  counts twice for Vow. Another contract could still count it as its own.
- A flow never goes the other way, but a formula may give zero, as with a price of zero. If a
  division can leave a remainder, say who gains it, as in `rounding for pool`. Exact amounts
  such as `n * 2 / 2` need no rounding.
- Each person gets one output for each asset they are paid, even if two of them are the same person.
- Payments, and what a person gets of a `rest`, are "at least": anyone can pay more, never less.
- What an amount is divided by is at least 1, before and after every transaction. An action that would
  break this is refused. So one that divides by the claims that are left can't be used when the last ones return.
- An action whose conditions can never all hold is refused, as far as the prover can tell.
- The only person who approves counts as `anywhere`: what they give or get isn't checked. A flow between the two
  would check nothing, and is refused.
- A `Party` that an action stores in a state must get something in the same transaction, if only their
  change. This proves that they can be paid later. A `Stealth` that an action stores is checked too, for
  8,000 lovelace.
- Amounts of ada include the deposit that the ledger asks of every output.
- An action leaves the ada of a state as it is, unless it moves some. The ledger asks for more when a state holds
  more assets or becomes a larger one, so whoever creates it must provide for that. Journeys give it 3 ada.

## Fact

`given quote: Quote from oracle`

What the holder of a token publishes, read without spending it. `oracle` is the token's `Asset`, and
`Quote` a declared type such as `type Quote(price: Ratio, at: Time)`. A fact says who stated
something, not that it is true.

`given rules: Coin from token` reads a state instead, one that has a claim. The state keeps most of its claims,
so whoever knows the claim finds the state, and nothing else passes for it. This is only true of a claim: whoever
names a token that they made themselves also decides what its rules say. A later fact can come from an
earlier one: `given gap: Gap from rules.denylist`.

There is no current time. `time since quote.at` is counted against whoever submits the transaction:
it is the longest possible where a long time is a burden, and the shortest where it is a right. A price
that changes with time is the worst one in the transaction's validity. The time since a moment to come is
negative, and an amount that this makes negative is refused.

The script checks the worse end of the interval, or both when that depends on other numbers. This is enough
for a condition that changes evenly with time, once divisions are multiplied out. Time multiplied by itself
is refused: take the moment as a parameter.

## Promise

Safety promises cover every allowed mix of simultaneous actions. A `can` promise checks one use of
the action on its own, including the minting policy when the state gains a claim. A needed choice from
a possibly empty list can block it. A failed proof may give a replayable example, numbers alone, or
a reason the prover could not establish the promise.

| Form | Meaning |
| --- | --- |
| `keeps pool.asset >= locked` | true from creation on, which also checks it |
| `never lowers pool.asset / share.supply` | no transaction lowers it. When the state ends, what it held and its fields count as zero, but not the supply of its claim. A quotient by a supply of zero can't get lower |
| `only settle lowers x` | the same, except for some actions |
| `only a, b move x` | nothing else changes `x` |
| `settle -> seller : lot.money money` | every settlement pays the seller at least the winning bid |
| `buy -> c.to : price * c.share, each c in cuts` | every sale pays everyone in the list their share |
| `never lowers total holding.token` | whatever leaves one holding is in another, so tokens can't get out |
| `anyone can refund(n) when paid == 0` | the action needs no other approval, fact or condition, in amounts that exist |
| `never exercise with lapse` | no transaction, and no moment, allows both |
| `assumes "..."` | stated for readers, not checked |

A flow in a promise starts with the **action**. The recipient is a `Party` known before the action.
Write the minimum using state or protocol values. For example, `pay -> lender : due - final due asset`
says that every unit of debt forgiven must reach the lender. Only payments marked for this state
count, including `rest` in assets the state `holds` when it goes to that recipient. A fractional
minimum rounds up. A promise adds no check to the script.

`lowers`, `move` and `final` compare amounts of one asset. An action that can change which asset a number counts, by giving a
new `Money`, `Price` or held asset, breaks the promise, unless it requires them to be the same asset:
`require to.asset == price.asset`. An `Int` beside an `Asset` says nothing about what it counts. Prefer a `Money`.

A payment promise says nothing about other actions, which could forgive the same debt for free. Pair it with a promise
about them, such as `only pay, settle, seize, unlock lower loan.due`. A minimum can't use what the action
itself chooses or reads: its parameters, an element picked from a list, or a fact. Nor can a promise say what an action pays
to whoever approves it, since scripts don't check what people pay to themselves.

## Types

`Int`, `Time` and `Duration` (milliseconds), `Fraction` (0 to 1), `Ratio`, `Asset`, `Money` (an amount
of an asset), `Price` (a ratio paid in an asset), `Party`, `Owner`, `Key`, `Stealth`, `Bytes`,
`List<T>`, and your own: `type Terms(premium: Money, until: Time)`.

A `Stealth` is two points of BLS12-381, `g` and `u = g^x`, where `x` is the secret. Whoever pays someone
picks a random `d` and stores `(g^d, u^d)`, which only they can spend and nobody else can link to them.

`asset.policy`, `asset.name`, `owner.hash`, `key.hash` and a text such as `"vGOLD"` are `Bytes`. These can be compared with `==`, and with
`<` in the order of the ledger, a prefix before what it starts. Assets can be compared with `==`.

`ada` is an asset. `n * price` is a `Money`. Numbers have no size limit, but nothing below zero can be
stored or moved. A `Bytes` that an action stores has at most 64 bytes. A list that an action stores can't have
lists for elements. Nothing limits the length of a list or the size of a number,
and a state that is too large can't be used any more.

## Journeys

A `.journey` file next to a protocol tells a story, one transaction a line. It tests the scripts,
measures them, and gives the attacks something to attack.

```
given asset = Coin

alice open(1_000) as pool
at 100 to 200: bob deposit(500) on pool, carol redeem(10) on pool
rejected: dan redeem(5_000) on pool
rejected: mallory creates order(mallory, Gold, 3/0 Usd, 9000) holding 100 Gold as odd
alice creates order(alice, Gold, 3/2 Usd, 9000) holding 100 Gold as order
carol repay() on pool with loan given Quote(300, 50_000)
```

`alice creates jar(alice) staked by carol` picks Carol for a state that is `staked by anyone`, and so does
`bob split(10) staked by carol on pot` for the one that an action creates. Otherwise nobody is picked.
Only those who act sign: `rejected: bob cancel() on order` tests that it isn't Bob's. Several people can act
together, as in `alice and bob control() on account`. The first of them gives and gets what moves. The local model checks scripts,
that new states are well-formed, and output values, including minimum ada. It estimates fees even for rejected attempts, and leaves them out
of the total.
It supplies wallet funds for each transaction and does not simulate a complete ledger history.
A name given for a `Stealth` stands for new points each time. Whoever acts proves that they know the secret,
which nobody else can do for them.

## Commands

| Command | Does |
| --- | --- |
| `vow check F` | proves the promises |
| `vow rules F` | shows what each script checks, for any mix of actions |
| `vow play F J` | runs a journey and shows what each transaction costs |
| `vow counterexample F P` | gives a transaction that breaks promise `P`, with scripts that check the same as those of `vow build` but cost more |
| `vow build F` | gives the scripts, what goes in their datums and redeemers, and the status of every promise |
| `vow interface F` | gives what each action needs, moves, pays and creates, for programs that build transactions |
| `vow versus F J B` | compares with an Aiken blueprint: verdicts on altered transactions, then costs |

`vow build` writes a blueprint ([CIP-57](https://cips.cardano.org/cip/CIP-57)), which other Cardano tools can read. It
describes the datum, the address and the redeemer of each kind of state, and the redeemer of each minting policy.
Positions count from 0, in the transaction as scripts see it. Payments are in the order of `vow rules`, except that a
payment of `rest` is the last one. It doesn't say which outputs a transaction needs, nor what they hold: `vow rules`
does.

Four entries are not in the standard. `wellFormed` is a program to apply to an output, as a script sees it, before
using a state that no script made: it fails if the state isn't well-formed. It can have `parameters` of its own. `conditions` are
[programs that check the values of parameters](#finishing-a-script). `promises` and `assumptions` say what is known about the protocol.

`vow interface` writes a JSON description of the protocol. `vow play` builds transactions from this JSON and the
journey, and reports when its prediction differs from the scripts' verdict.

### Finishing a script

The compiler doesn't need the values of parameters, so neither command asks for them. A script that depends on some takes them
as arguments, before the datum, the redeemer and everything else that the ledger gives it. Whoever deploys it applies these
arguments, and only then has the script and its hash. In a blueprint they are the `parameters` of a validator, which tools like
`aiken blueprint apply` can apply. In an interface they are the `arguments` of a program, in the same order:

- `{"Ref":"fee.num"}` is one slot of the value of a parameter, as in a datum.
- `{"HashOf":"Loan"}` is the hash of the script of `Loan`, once it has its own arguments. Scripts never need each other's
  hash in a circle.
- `{"SeedOf":"Pool"}` is the reference of the output that creates the only `Pool`, for a claim named with `as`.

Each argument is applied as Plutus data.

Before that, a client should check the values. For each condition, `conditions` has a program that only takes the
parameters that it is about: it returns if they meet the condition, and fails if they don't. `says` tells the condition in the
words of the source, for people (`title` in a blueprint). No program can tell that two assets were swapped, or that nobody
should trust an oracle.

[tests/deploy](../tests/deploy) does all this for any protocol, with Aiken and the output of both commands. Aiken also checks that
each argument has the type that the blueprint says.

### The interface

The format is `vow/1`. [The types in Interface.roc](../src/Interface.roc) define the fields. Missing
optional fields are omitted. Positions count from zero. Script bytes and byte literals are hexadecimal.

- A reference such as `{"Ref":"box.menu.prices"}` names a value by its full path. The path starts
  with a parameter, state, action, fact, choice or `each`. A choice's `from` is always a path.
  `{"Bytes":""}` is the empty byte string even if the protocol declares a parameter named `empty`.
- A value takes one slot or several, in this order, and a path can name each of them. An `Asset` has `.policy` and
  `.name`, a `Money` has `.asset.policy`, `.asset.name` and `.amount`, and a `Price` has `.num` and `.den` in place of
  `.amount`. A `Ratio` or a `Fraction` has `.num` and `.den`, a `Stealth` has `.g` and `.u`, and a type of the protocol
  has the slots of its fields. Anything else is one slot, lists too: an element that takes several
  slots is itself a list of them. `.hash` isn't a slot: it is the hash of the key or script in an `Owner`.
- A sum is a list of terms. Multiply each signed decimal `coefficient` by all its `factors`, then add
  the results. An empty sum is zero. For example, `{"coefficient":"-2","factors":[{"Final":"pool.asset"}]}`
  means minus twice the pool's closing balance. `Ref` reads the original value, `Total` sums uses of
  an action or members of a state, and `"Now"` ranges over the validity interval.
- A new output's `stake` says whether the state uses its declared staking rule (`Default`), a named
  credential (`Credential`), the input's staking credential (`Inherit`), or the creator's choice (`Pick`).
- In a redeemer, `{"Output":"Next"}` gives the successor's position.
  `{"After":[{"Payment":1},{"Payment":0}]}` counts the outputs between the first two payments.

The first time that a script is compiled, the compiler looks for the cheapest one, which can take 10 seconds. It
keeps the result in `vow` in the cache folder of the system (`$XDG_CACHE_HOME`, `~/Library/Caches` on macOS, or
`~/.cache`). You can delete this folder at any time.
