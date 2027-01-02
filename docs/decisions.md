# Decisions

Significant choices, the alternative rejected, and the evidence. Fees are in lovelace, at the
mainnet parameters of December 2026 (protocol version 11).

## What a transaction costs

| Item | Price |
| --- | --- |
| Any transaction | 155,381 |
| One byte of transaction | 44 |
| One byte of referenced script | 15 |
| One evaluation step | 7 |
| One primitive operation with its steps | 30 to 40 |
| Comparing two whole outputs | about 100 |

A 3 KB script costs 45,000 before it runs, and a well-written check costs 3,000 to run. So
**script bytes and transaction bytes matter more than execution**, and an extra transaction costs
more than any script. Most decisions below follow from this table.

## Payments go directly to a fixed address

*Rejected: setting every payment aside until it is collected.*

Collecting needs a script input, a redeemer and usually its own transaction, so it adds 160,000 or
more per payment. That is ten times what a script can save. Flows to a named address therefore pay
it directly, tagged with the reference of the state that owes it, so one payment can never count
for two Vow states. A careless foreign contract could still count it as its own. The certificate
says so. Money for whoever holds a claim cannot be sent to an address, so it stays in a state until
the holder takes it. "Set aside" is then an ordinary state and no longer a concept.

## A flow says which end no script checks

*Rejected: `caller`, for whatever is neither a state nor someone named.*

On chains with accounts the caller is one identity that a contract sees. Here it was the part of the
transaction that no script looks at, and with `caller` at both ends of a deposit, a reader asked whether one
person had to be both. `by` says who approves, so a flow only has to say that value can come from or go to
`anywhere`.

The compiler could do without a word, as in `sale -> : rest`. But a seller that someone forgot to write would
then give the sale away, and the source would not say so. What isn't checked has to be written.

## Flows also say how states end and what people are owed

Giving away `rest` ends the state. A separate `ends as` named an outcome that neither scripts nor
promises could observe. It repeated the same decision in 38 places. Removing those lines left every
script, and every program for wallets, byte for byte the same.

A promise can use the same arrow, with an action on the left. We tried a separate verb for payments.
The arrow already says who gets which asset and how much. In a promise the amount is a lower bound
on what the action delivers, across its marked outputs. The compiler checks it against every rule
for the action, including the one that returns the last claims.

Such a promise is about one action only. With an added action that returned claims and took the
assets without paying the writer, every promise of the option was still proved. `only exercise lowers
call.supply` closes that, so the existing form is enough and payments need no form of their own
for "every action". Eight other protocols had the same gap. Where a flag says that a payment was made,
as in the launchpad, the promise is that only the paying action sets it: `only finish lowers 1 - sale.paid`.

*Rejected: `vow check` listing the actions that avoid a payment, such as `without paying lender: seize, unlock`.*
A prototype noticed 14 of 16 harmful actions added to our protocols, and the `only` promises 15. On the
protocols as they are, it listed nothing that was wrong with them. A new theft would only add a name to
a list, where a promise fails. The test is exact when the amount is a change, as in `due - final due`,
but that is 3 of 17 payment promises. The others needed three rules of thumb, which still missed a rental
extended for free. All this took 40 lines of the prover.

Matching the text of the flows would miss both a change of rounding and a change of accounting.
For example, a borrower can still pay exactly `n` while the loan forgives `n + 1`. The promise
`pay -> lender : due - final due asset` catches the missing unit. When a payment comes from
`rest`, the proof uses the balance after the other flows. The ledger rejects a negative balance,
which also matters when finding a transaction to replay. Two balances called `box.asset`
would be indistinguishable in that proof. Listing a state's own claim in `holds` would count
burned tokens as part of the remainder. Both declarations are errors.

The proof can choose any moment in the interval. Choosing the most expensive end in advance
would assume a rate has the right sign even in a state that nobody has checked. The proof also
keeps every divisor, since cancelling `x / x` loses the case where `x` is zero.

We tried 432 combinations of rate, rounding, recipient, asset and minimum. Two true promises
went unproved. A payment of `2 * n / 2` rounded down covered `n`, yet the prover could not
establish that it covered `2 * n / 3`. Flows now divide exactly when the numerator is a
polynomial multiple of the denominator. This happens at the flow boundary, where the original
divisors are still checked. Applying the same rewrite everywhere let a field store `x * x / x`
without checking `x`.

`final` needs a transaction with two sides. In `never lowers final pool.asset` the compiler
used to compare the same number with itself. A withdrawal made the problem visible. Expressions
that describe one state now reject `final`, including through a definition.

## A script compares whole outputs

*Rejected: checking address, value, datum and reference script one by one.*

The script computes the output it expects from the state it consumes and the numbers in the
redeemer, then compares once. This is cheaper than four checks, and it cannot forget a field.

## The builder supplies positions, the script checks them

*Rejected: searching the transaction in a loop.*

The redeemer says where the consumed state and the payments are. Without loops, scripts are smaller
and each has a finite number of paths, which makes checking the compiled script complete rather
than bounded.

## What two inputs make can't look alike

*Rejected: the successor of input `i` is output `i`.*

If one output passed for what two inputs make, the assets of the other would be free to take. So something in each
output has to say which input it comes from:

- The successor of a state with a claim has its identity, which no other state has, or is the only state of its
  script, if the claim has a name. When a state turns into one
  with claims, the script checks that their name comes from the input that it spends.
- A state without claims starts its datum with a tag, the index of the input that makes it. The script writes a new
  one each time, and never reads the old one.
- A payment to anyone else has the reference of the input in its datum. An index would save about 0.2% of a fee, but
  other contracts count payments too, and indices mean nothing to them.

An action that continues a state and makes another one gives both the same tag. The new one is then counted from the
output after the successor, so they are never the same output.

The redeemer says where the successor is. A rule about positions needs no tag, but the ledger sorts inputs, so
nobody chooses the index of a state. Every wallet input that comes first then needs an output before the
successor, often one with nothing but the least ada, about 1 ada that stays locked. Two contracts with such a
rule could also want the same output. The tags and the checks around them cost at most 0.5% of the fees of a
journey, 0.1% on average. Journeys that needed such outputs got cheaper.

## Actions that add up are checked as totals

*Rejected: a list of actions in the redeemer, folded by the script.*

Contributions that add up need only one check on the net change. The unknown individual amounts are
eliminated when compiling, by Fourier-Motzkin elimination. For the vault, any mix of deposits and
withdrawals reduces to one inequality: `final supply * asset <= final asset * supply`. This also
settles the question of proving promises for any number of simultaneous actions, because the script
accepts exactly the transactions the net check accepts, however many people take part.

## Liquidity and trades share a transaction

*Rejected: keeping them apart with `alone`, as `exchange` did, and a prover that knows about squares.*

`remove` pays a part of what the pool held before the transaction. Next to a trade priced on the whole pool, this is a
[theft](tutorial/06-together.md#when-a-mix-is-a-theft). With a price that counts the liquidity that moves, no mix lowers
`pool.a * pool.b` for each claim. Three limits of the compiler were in the way, and none was the prover's search:

- *Rounded amounts stayed in the redeemer* as soon as any two unknown amounts were multiplied. Each is now eliminated if its
  own factors allow it, with signs read from what the state holds afterwards, which is never negative. What is left
  for the prover is two inequalities, and `solvent` is their product: a proof in two steps.
- *A minus sign separated the trades.* `lp.supply - total remove.n` looks as if it could be negative, so each trade
  checked its own divisor and they had different conditions. But claims that return exist, so this is at least zero, and
  only zero when the state ends. An action that divides by it needs some claims to be left, and takes no part in the
  transaction that returns the last ones.
- *`anyone can` left the amounts of absent actions open*, so true promises failed.

One rule instead of three also makes the script smaller, 905 bytes instead of 986. A trade costs 328 lovelace less than before,
and someone who only adds liquidity pays 31 more.

An action can still be kept from others without `alone`, by a condition that only one of them has. Where a formula counts on the
other one with `total`, this is now an error that names the condition.

*Not done:*

- With the old price, mixing in `add` alone is safe too, but the proof needs `(b * n - a * m)^2 >= 0`. The better price
  needs no squares, and no other protocol does.
- If only `add` can meet trades, the better price isn't proved, because the prover doesn't see that a supply that only
  grows stays at least one. Nine lines fix it, for a contract that nobody needs.
- `final lp.supply` in a flow, for the claims that are left. It would be shorter, but for other amounts a flow would then
  depend on itself.

## Claims that are not issued stay in their state

*Rejected: minting and burning claims on every action.*

A state is created with the whole supply of its claim, 2^63 - 1 units, and hands out some of them.
The supply in circulation is what the state no longer holds. Issuing and returning claims then moves
tokens instead of minting them, which saves one script run and about 70 bytes per action.

The tokens also identify the state, so it needs no other authentication token. This only works while
nobody else has most of them. Whoever could take all claims out, for instance by opening a pool of a
worthless asset of their own, could put them back at the script's address beside any fields they like.
So at most half of the supply is ever out, and every action checks that the state it uses holds the
rest. The prover drops this check where another one implies it, but never because of what is only true
of genuine states. A member proves itself by its seal in the same way.

## Claims, one for each state

*Rejected for now: no claims, or several for one state.*

**Without claims**, all 13 protocols that have one could be written with tokens issued beforehand: a state is genuine if it
holds most of them. For shares this is enough, though nothing checks a new state on chain. For loans or policies that belong
to a pool, two scripts have to trust each other's tokens, and a proof only covers one of them: a policy that
gave its cover back for too little passed every promise. With a claim, one proof covers both.

**Several claims** are no problem for proofs, and a prototype changed about 100 lines. Each costs about 2% of
the fees. But a price that divides by one claim keeps its last holder in as long as others are out, and the language has no
answer to that. Nothing needs it yet: a second class with a fixed value can be a token issued beforehand, or
states that belong to the pool.

## A claim has a name when its state is the only one

*Rejected: always a hash, or always a name.*

The name of a claim has to tell which state it comes from. A hash of a spent output does, for any number of states
of one script. A name such as `vGOLD` only does if there is one state, so the script then takes the output that creates
it as an argument. The state doesn't store its identity, and the name is shorter. This saves 5,000 when the
vault opens, 4,000 in a deposit and 3,000 in a withdrawal, and 2% of the insurance's fees.

A name for every claim would rule out states that contracts create or have to recognize. The script of a listing
can't know the script of an option that doesn't exist yet, nor can a lender know the pools of next year. A contract
can compute the hash of a script with another parameter, but the transaction has to contain that script, or
each state needs a second, small one.

CIP-68 would let wallets show a name for a hash. It takes a longer token name, about 750 in each action of the vault,
and a second token with the description.

## A state that turns into one with claims

*Rejected: one script for both, or a policy that looks for the old state's redeemer.*

An offer that becomes a loan runs its own script, which can't be named in the loan's policy, because
each script would contain the hash of the other. So the policy can't tell that an offer was there. It
checks whatever the action asks for that the new state shows: who approves, when, and how many claims
go out. The rest depends on what the old state said, and anyone can make an old state that says so. A
shared script would tell, but every action on a loan would pay for the bytes of the offer's, about 13,000
lovelace.

For a `can` promise, both scripts must accept the same transition. Consider a listing of 1,000 Gold
that issues 2,000 exercise claims. The spending rule permits it and the supply cap leaves ample room,
but the minting policy requires one Gold per claim. Checking just the spending rule proved a purchase
that failed. The proof now substitutes the actual output balances, fields and issued supply into the
policy's conditions. [The option exercise](tutorial/08-becoming.md#try-it) checks both outcomes.

## One script per kind of state

*Rejected: one script for the whole protocol.*

A transaction pays for every byte of each script it references. Splitting by state means that
exercising an option does not pay for the code that sells one.

States that turn into each other are an exception. Each script would contain the hash of the other, so
they share one, and their datums are constructors that tell them apart. An item that goes from listed to
rented and back is one contract for this reason.

## Payments ask for "at least"

*Rejected: exact amounts.*

Two uses of an action by different people may add change to the same output, and a payment often
carries the ada deposit. Asking for at least the amount costs the same and never blocks an honest
transaction.

## Everyone in a list gets an output

*Rejected: a fixed number of people, a loop in the language, and a mark on every output.*

A sale on an NFT market pays the seller, the market, and any number of artists, whom the listing names. With
fields for two artists, a third needs another protocol. `each c in cuts` says it for any number. It is a
flow with a condition on every element, not a loop: amounts can't depend on other elements or on what
the action chooses, so nothing has to be solved and the proof is about one element.

The outputs follow each other, so one position is enough for all. If they come right after a payment that is
marked, they have no mark, which saves 4,300 lovelace in a sale to two artists. Two lists still can't share an
output: to overlap, one would have to contain the marked payment before the other, which has a datum.

What this can't say is a fee on the sum of a list, because a proof about a sum needs induction. In
`marketplace` each share is therefore a fraction of the price, on top of it. A seller could ask for less than the
price, name themselves in the list, and pay a lower fee. JPG Store's scripts take their fee from the sum.

## The rules of a token are found through the token

*Rejected: a registry from policies to rules, as in CIP-113.*

All programmable tokens are at one address, whose owner is the staking part, and each has its own rules. CIP-113
finds these in a sorted list on chain, which anyone can extend and which proves membership or absence. In Vow the
token is the claim of the state that holds its rules, and this state keeps most of its claims. So the token
itself tells which reference input to trust, and there is nothing to maintain. In exchange all tokens have the same
policy, and a hash for a name, unless the protocol is for a single token. In CIP-113 each has its own policy, and
names that its issuer picks.

The state names who else approves each transfer. That can be a script, which runs because of a withdrawal of zero, as
in CIP-113. Vow can't write that script, only states.

`never lowers total holding.token` says that tokens stay at the address: each action that takes some from a
holding has to put them into another. It is proved for each rule alone, because no two rules count the same new
state.

*Not done, though CIP-113 has it:*

- The upkeep of a denylist. A transfer proves that its owner is in a gap between two neighbours, which a fact
  states. To add someone means to replace one gap by two, and an action creates one state of a kind. So
  whoever holds the denylist's tokens is trusted to publish gaps that are true.
- Statements signed by a key, such as "this owner passed our checks until May". The one who checks has to
  approve the transfer itself, or publish a fact.
- New rules for all tokens at once.

## An action is about one state of a kind

*Rejected: an action that joins two holdings of one owner.*

Whoever gets a hundred payments of a programmable token has a hundred holdings, each with its own ada, and pays from
each of them. To join two, an action would need a name for the second one. The script of the one that ends
would check that the other one runs to join exactly this one, as a loan does with its pool, or one deposit
could count for two. Promises about totals would have to judge both together.

That is possible, for two at a time. But that an action means one state is what keeps scripts and proofs simple, and
taking one state for another caused several of the thefts below. Larger scripts would also make every
transfer dearer. What remains is that an empty holding can be closed, which gives its ada back.

## Rounding protects one side only

*Rejected: requiring the exact rounded amount.*

`rounding for pool` compiles to one inequality without any division: the pool gets at least what is
due. Anyone may give more than needed. Exactness would need both inequalities, and would only
stop people from being generous. Fractions therefore cannot be stored in a whole field: the action
takes the number as a parameter and states the inequality.

## Numbers chosen by whoever builds the transaction are never trusted

Fields of new states, amounts read in outputs and published facts are treated as possibly negative.
Each gets an explicit check, unless another check of the same rule implies it. The prover finds which
checks are implied, and drops them. Dropping the others would let a negative amount pass as a flow in
the other direction.

## Finding states is not part of the language

*Rejected: `found by`, with one beacon token per attribute.*

Beacons cost a minting script and about 60 bytes in every transaction, forever, to save an indexer a
filter. Datums are readable, so any indexer can filter states by their fields. The Fallen Icarus
protocols use beacons and ours do not, which is a real difference: our swaps can't be found by a
plain query for a token.

## Members share a script with the state they belong to

*Rejected: a second script for members, or proving membership from a chain of transactions.*

A loan `of` a pool must be genuine, because repaying it changes what the pool says it has lent. The
pool is created with a second supply of tokens, its seals, and each member holds one. A member can't
end alone, and the pool can't end while a seal is missing. One script serves both, since actions
that use a loan and its pool would pay for two scripts otherwise. The loan's own part of the script is
short: it checks that the pool's part runs and looks after it.

A seal's name is a zero followed by the name of the claim it comes with. The script that mints it must
check this zero. The first version did not, and accepted a chain of tokens, each vouching for the next,
down to one with an empty name that vouched for itself. Anyone could mint shares of any pool. The
promises said nothing, because they take claims to be genuine. Writing the same contract in Aiken,
independently, found it. Every journey now also tries such chains.

The prover knows that what is true of every member is true of their sum. If each policy covers at least
1, no more policies are open than the total cover. So insurers can prove that they can leave once nothing
is covered. Without `where cover >= 1` the promise fails, since a policy that covers nothing would keep
the pool open.

`total loan.debt` can appear in invariants because of this. No script can add up all loans, so an
action that could break the total is an error when compiling, not a check at run time.

Several kinds of states can belong to the same one. Their datums are constructors with different
numbers, and the whole's is a list. Every way through the script makes sure of the kind it is about.
Reading a field often does this already, so most scripts pay nothing for it.

## Conditions about time hold at both ends

*Rejected: guessing which end of the interval matters.*

A script knows an interval, not a moment. A condition where time has a clear direction needs one check,
at the end that is worse for whoever submits. When the direction depends on other numbers, both ends are
checked, and the prover drops one if it can: `where high >= low` is enough for a falling price. Time
multiplied by itself is refused, since the worst moment could be inside the interval.

One function says which ends matter, for the script, for the sign of a flow and for what a wallet pays in
a `can` promise. When each decided alone, `can` ignored a divisor that changes with time.

*Rejected: always checking both ends, and leaving the rest to the prover.* The scripts are the same, but the
proof of 18 `can` promises relies on the shorter list, and checking `lending` takes ten times as long.

*Rejected: refusing a price that is negative at any moment of the interval.* Where its
direction is known, it is only refused when it is negative throughout. The stricter rule is simpler, but a loan
in `lending` could not always be repaid.

## Conditions about time are kept only if they stay true

`where time since since >= 0` can be known later without checking it again, because time only
increases. The compiler refuses conditions such as `time since since <= 100`, which would silently
stop holding.

## What a script makes is well-formed

*Rejected: trusting whoever acts to give values that make sense.*

A bidder who gives an address that can't be paid stops every higher bid, because the next bidder must pay
them back. Aiken's own casts don't check that a hash has 28 bytes, which is enough for this attack.

So a party that an action stores must get an output of the same transaction. The ledger only accepts
real addresses, so whoever is paid now can be paid later. This is usually the actor's own change. Naming
someone who takes no part otherwise costs the ada that their output needs. Checking the shape of the
address instead takes about 100 bytes more, which every user of the script would pay for: 80,000 lovelace
instead of 29,000 over the journey of `loans`. An owner may be a script that is never paid, so its shape
is checked.

The assets a
state holds must differ too, since each amount is looked up by itself, and one asset with two
names would count twice.

## What no script makes may not be well-formed

*Rejected: promises that hold if the fields make sense, and scripts that check the fields at each use.*

Some promises can't be true of every state at an address. The smallest example:

```
state Box(owner: Party) holds ada
open by anyone
  box -> owner : rest
promise free: anyone can open
```

Anyone can lock ada in a `Box` whose owner is not an address. No script runs when they do, and nobody can open
it afterwards, whatever the script says. Checking the fields at each use would only refuse in another place.
Asking for a token that a script mints would prevent it, for the price of a script run for every order.

So promises about such a state are first proved for any fields, even negative numbers. Where that fails, they
are proved for the well-formed states: those for which the very facts that the proof takes for granted hold.
These facts make a program, compiled like a script and compared with its formula in the same way. A wallet runs
it on the output, off chain. Until there was one, 17 of our 61 promises rested on a condition that the verdict
mentioned and nobody could check. Journeys run it on every state that they make, and on altered ones with
people who don't exist and numbers below zero.

## An owner whom nobody can recognize

*Rejected: a builtin function for proofs, to call in a `require`.*

[Seedelf](https://github.com/logical-mechanism/Seedelf-Wallet) is a wallet in which every payment has
different points in its datum, all of them for the same secret. The rest of it was already in the language: the
token that names a wallet is a claim that is never issued, and a state without actions keeps scripts for
ever. Only the owner was missing. As a type, `Stealth` goes wherever one owner approves, so any protocol can have
one, and proofs know nothing more than that someone approved.

The proof is Schnorr's, with the hash that Seedelf uses. It covers one signer of the transaction, or it could be
copied into another one. Seedelf sends the nonce `R` and checks `g^z = R u^c`. We send the challenge `c`, compute
`R = g^z u^c` and check its hash. That takes one point less to decode, which costs as much as two thirds of a
multiplication, and 20 bytes less. The signer is read from the transaction instead of repeated.

| One private payment spent | Vow | Seedelf on chain | Its later source |
| --- | ---: | ---: | ---: |
| Script bytes | 145 | 629 | 546 |
| CPU | 267,309,188 | 336,814,746 | 332,387,403 |
| Memory | 16,581 | 72,113 | 53,801 |
| Redeemer bytes | 69 | 118 | 118 |
| Lovelace for all this | 25,441 | 43,073 | 40,452 |

98% of what is left is arithmetic on points. Three things differ from Seedelf:

- Creating a wallet's token costs about 9,000 more, because the script checks that the points are real.
  Seedelf leaves this to the wallet. Ending it costs about 20,000 less, since one script does both parts.
- Anyone can spend a payment to Seedelf whose datum isn't a register. Ours stays locked, as for any other state,
  and a wallet can tell beforehand that it isn't well-formed.
- The name of the token is a hash. Seedelf's starts with `5eed0e1f` and a tag that its owner picks, so a list of
  tokens is enough to find it. Our tag is in the datum, next to the points.

*Rejected: one proof for all the payments that one person spends.* With random factors, one equation covers them
all. A builtin that multiplies many points at once makes this cheaper from four payments on: by 10% for four and
28% for ten. It needs a script that goes through the other inputs, and all of them to have the same owner. No
other protocol would use it.

*Rejected: a curve as a parameter of the type.* Only the two groups of BLS12-381 have the operations that this
proof needs, and in the second one points are twice as long and multiplying costs twice as much. For Ed25519
and secp256k1, scripts can only verify signatures, always from the same generator, which can't check
`(g^d, u^d)`. So the parameter would have one good value. The source names no curve, and proofs of promises don't
depend on it. A better one would only change what is stored, how it is checked and what a wallet computes.

*Rejected: a shorter challenge.* 16 bytes instead of 28 would save 528, and the margin that Seedelf chose.

A wallet that is free to choose needs none of this. The payer can derive a one-time `Key` from the public key
of the payee and publish what the payee needs to find it. Spending such a payment costs 183,912 instead of
207,398, and two of them 192,557 instead of 234,536. But it can't spend what is under a register.

## Every state runs its own script

*Rejected: one script that checks all the states of a transaction in a single run.*

Existing protocols do this to fill many orders at once: each order's script only finds that another
one runs. We wrote it in Aiken for swaps. That minimal script costs 747 lovelace per order, and the
shared one about 3,540 more per order, against 3,510 for our script, which gets its own datum and
input for free. The work of filling eight orders cost 36,228 instead of 28,078, before counting the
larger scripts.

## Datums and redeemers are described like those of Aiken

`vow build` writes a CIP-57 blueprint, so tools that read those of Aiken can use a Vow script. Each slot has the name
that the source and the interface give it, with `_` for each dot. Definitions and alternatives follow what these tools accept, which is less than what the standard allows.

*Rejected: a format of our own*, which could also say what each action needs. Nothing would read it.

*Rejected: datums as constructors.* Some tools, such as Evolution SDK 0.8, don't know the types of the items of a
list. But this would change every script to suit them.

## A script is finished by whoever deploys it

*Rejected: scripts that contain the values of the parameters.*

The compiler took the values from a journey, which made up policy IDs and output references from the names in it. Its
scripts worked in tests and nowhere else. It now compiles each script once, for all values, and proves once that it does what
the source says. The script takes the values as arguments, and `vow play` applies them like any other client.

This costs 593 lovelace a transaction in the ten protocols with parameters, 0.3% of the fees, because the script can't
compute with the values in advance. Lending and insurance lose most, about 1,850. Each of the 23,556 script runs of the
journeys and of the attacks on them had the same verdict as before, on the same transactions. The comparison with Aiken
favors Aiken here, because its versions still have the values built in. All journeys are still cheaper in Vow.

- *Rejected: one argument for each parameter.* `fee` would then be a list of two numbers, which the script takes apart. That
  costs 515 more. Here each slot is an argument, in the order of the source, and a script only takes those that it uses.
- *Rejected: values as raw constants, or written into the code.* This costs almost nothing, but CIP-57 discourages the first
  and Aiken refuses it, and the second needs a tool of our own.
- *Rejected: a second mode that knows the values.* It would save this 0.3%, and what we test wouldn't be what people
  deploy.

The hash of another script is an argument too, even in a protocol without parameters. So all scripts are made in one way and in
any order. It made two of the four protocols cheaper and two dearer, by less than 0.05%.

Its argument has the name of the other script, because two hashes look alike, and a swap would still give addresses that seem
valid. So a client gives each value once, by its name in the source. `tests/deploy` finishes the scripts of every protocol like this,
and a chain of three, from the blueprint and the interface alone. They have to be exactly the programs that `vow play` runs.

What was deployed is the output of `vow interface` and these named values. A client should keep both, because
another version of the compiler can make other scripts. The compiler never needs to read them again, so it has no format for that.

`hash` in the blueprint of a script with parameters is the hash before they are applied, because that is what Aiken writes and
what its tools replace.

## Whoever deploys a script checks its parameters

*Rejected: trusting them, as we did, or checking them in the scripts.*

Proofs hold for unknown parameters, but not for impossible ones. We ran the 1,055 script runs of `exchange` with bad
values. With a fee of `0/0`, 109 runs passed that have to fail. With the same asset twice, a pool could open and every withdrawal we tried was refused,
though `exit` was proved. Nothing said so.

The facts that proofs use about parameters are now conditions with a program each, which a client runs once, for free. They are
the same facts as for a state that no script made. Checking them when a state with a claim is created costs 1,155 on
average, and 2,819 in lending, and doesn't help states without claims. Checking each time costs 1,863, and 5,045 in lending. Someone who
would skip the check can also deploy another script, so users have to know which one they use in any case.

- *Rejected: one program for all conditions.* It could only say no. With one for each, a client shows which failed, in the words of
  the source, and there is no second description to keep in agreement.
- `where` on the protocol states what the types can't. In lending, a `limit` above `safe` lets anyone liquidate a loan as
  soon as it is made. In exchange, a `fee` of 1 takes all that people sell. Proofs can use these conditions, so a divisor that is
  known to be positive needs no check in the script.
- Scripts still accept a policy and a name of up to 64 bytes in a field, because an exact check costs up to 800 more a
  transaction. Clients check them exactly.
- A counterexample makes up what its numbers don't say, so it has to meet these conditions too, and those of the states that it
  starts from. Without that, one for a protocol `where name == "GOLD"` had another name.

## Parameters are for what users must not choose

*Rejected: a rule from costs alone, or a compiler that decides.*

We rewrote six protocols with fields in place of parameters. All promises were still proved, and each transaction cost more, because
each output repeats the values:

| Moved to fields | Average for a transaction |
| --- | ---: |
| crowdfunding: the asset | +493 |
| vault: the asset, without `as` | +1,153 |
| marketplace: market, desk and fee | +1,591 |
| bond: the asset | +1,943 |
| exchange: both assets and the fee | +3,423 |
| lending: three assets and three rates | +7,019 |

Parameters have costs elsewhere. Each set of values needs a reference script, which costs about 0.2 ada to publish. That
is repaid after 36 to 427 transactions, and a deposit of 4 to 10 ada comes back in the end. If a transaction uses two sets of
values, it pays for two scripts, and fields are about 8,300 cheaper.

But the marketplace with fields was wrong, and no promise said so: a seller could name themself as the market, with a fee
of 0, in a well-formed listing. So who chooses comes before what it costs, and only the author knows that. Settings read as a fact cost 4,200
more for each purchase, and can change.

## What we didn't do about scripts that depend on others

- **Recognizing an instance on chain.** A script can't tell from a hash that another one is the exchange with other
  values. It would have to hash the whole code, and at 44 a byte that is 40,000 for each kilobyte in the transaction. A trusted
  state that lists the instances, read as a fact, should be cheaper. We tried neither.
- **Linking separate protocols.** A claim of another protocol can be a parameter of type `Asset`, but its policy is given by hand, and nothing
  checks that it comes from there. `HashOf` could name a script of another file in the same way.
- **States that create each other through payments** are refused, because each script would contain the hash of the other.
  Others put one of the two hashes in a datum, as in the stableswap of Minswap. Then whoever creates that state chooses the
  hash, so something else has to vouch for it.

## A small prover for polynomials, not a SAT solver

*Rejected: rocsat, Z3 and bit-vectors.*

Every fact about a protocol is a polynomial over integers that is zero or more. A proof removes one
quantity at a time, using a known inequality multiplied by a factor known to be positive. If a factor such as
`up - 1` has an unclear sign, its positive part is tried alone, but only where that gets rid of a negative term
and brings no other. Without this limit, one false promise about `exchange` took minutes instead of seconds. This
handles products, share prices and rounding at any size of integer, and a proof is checked by
expanding polynomials: about 40 lines. Bit-vectors can't state "any size", and a 64-bit multiplier
already defeats SAT solvers. Our promises have almost no case analysis, which is what SAT is for, so
Luke Boswell's rocsat fork was studied and not used.

When no proof is found, numbers are searched within the bounds that the facts give. Trying a few
numbers before proving also refutes most false goals at once, and made checking up to five times
faster. The numbers become a transaction that the compiled scripts accept, which any other evaluator
can replay. A failure without numbers means "not proved", and says so.

## Every compiled script is compared with its formula

*Rejected: trusting the code generator, or testing alone.*

Scripts have no loop except over minted tokens, so running the final bytes on an unknown transaction
gives a finite tree. Each accepting path must rest on the same conditions as one way to satisfy the
formula, and may read only what these conditions read. This runs on every compilation and is why
the optimizer can be aggressive. It doesn't cover the step from the source to the formula, which
journeys, attacks and the independent Aiken versions test.

## Shared code is found by trying it

*Rejected: equality saturation, and hand-written rules on when to share.*

Expressions are numbered, so equal ones are the same one. Any two that differ in up to three places
suggest a function. Actions that have much in common, any two or all that make the same check, can go
through one more choice of the action, which writes and computes once what they share. Such groups can
contain smaller ones. Each suggestion is compiled, and stays if the
estimated fee of the most expensive path goes down. Equality saturation finds cheaper equivalent expressions, but our
losses came from repeated code and not from poor arithmetic. A handful of rewrites in the
compiler covered the rest.

The last two losses to Aiken, a deposit and a withdrawal in lending, came from the analysis of what
every action surely needs. It ignored what nested choices and loops need, so scripts took the same
values apart up to three times. Looking inside them made 13 of 18 protocols cheaper by more than
1,000 lovelace, and one 940 dearer.

Tried and dropped: functions that also receive what their caller already knows (lending cost 600 more),
and never calling a function that computes something needed later (140,000 more over all protocols,
because scripts grew by up to 28%).

A comparison can be written in many ways, with each variable on either side. Each condition takes the one that
adds the fewest expressions to what its action computes already. This made 10 of 25 protocols cheaper, but `bond` dearer by
up to 165 lovelace a transaction: its actions compute less, and look less alike.

The search compiles the largest script hundreds of times, which takes 10 seconds. It tries every candidate
at the start and at the end, and only those that helped in between. A switch says which way each case
takes and has each way once. When every case had its own copy, groups within groups took 87 seconds. Proving doesn't
wait for it, and neither does a counterexample: any script that checks the same can show that it is accepted.

Its results are kept in the cache folder of the system, one file for each script, named after a hash of the
formula and of the code of the search. The formula has no comments, no promises, no values of parameters and hardly any
names, so most edits need no new search. In 59 commits of this repository, three quarters of the search would have been in the cache, and a quarter
if the name were a hash of the compiler and the source. A file is not trusted: the comparison with the formula refuses
a wrong script, and a new search replaces it. An old file can't give a dearer script either, because the search has
another hash as soon as its code changes. `verify` starts without a cache.

*Rejected: a random search that can undo its choices.* With thousands of tries for each script, and up to 15 minutes for each
protocol, it lowered what the scripts cost by 1.2%, which is 0.1% of the fees. Ten times more tries hardly found more.
Other forms for conditions gave almost nothing. Half of the gain came from cheap values that cost less to compute again than
to name, and one pass over the names finds that half.

What others do, from a search in December 2026. It found nothing on our exact cost, which is the size plus the most
expensive path, where names cost something too.

- The closest model is [multi-query optimization](https://arxiv.org/abs/cs/9910021): which intermediate results of
  several database queries to keep. One of its methods picks them greedily, as we do.
- [Miniscript](https://github.com/rust-bitcoin/rust-miniscript/blob/master/doc/compiler.md) minimizes size plus expected
  witness for Bitcoin. For each part it keeps the best script of every type, where we keep one form of each condition.
- [Cranelift](https://www.cfallin.org/blog/2026/04/09/aegraph) gained 0.1% of execution time by keeping equivalent forms
  in an e-graph. Its rules leave out associativity and most other algebra, so it says little about factoring.
- Not tried here: Scalus binds five or more independent values with [one `case`](https://github.com/scalus3/scalus/blob/75cf0be1ccfb8b06b24a973362d1900ad18bc05b/docs/internal/CASE_CONSTR_COST_MODEL.md).
  This saved 533 lovelace over ten validators together.

## The policy of a claim stays in the state's script

*Deferred: a separate policy whose hash is in the state's datum.*

Measured: 340 to 424 bytes less per action, about 2% of the fee. It adds a second script to every
protocol, and an Aiken version could do the same.

## Base tools

- **Roc 0.1.0, built with `--specialize=no`**, because of the open miscompilation roc#13911.
- **roc-star 0.11.0** for random tests. Its first runs found a crash on huge CBOR lengths and
  conditions that parameters decide.
- **Costs are judged by `amaru-uplc`**, the evaluator of the Amaru node, with the chain's own cost
  parameters. Rejected: Aiken 1.1.21, which predates protocol version 11 and prices some builtins
  wrongly; and the official Plutus evaluator, whose built-in prices differ from mainnet for four
  value builtins.

## What an adversary found

An agent that had not seen the compiler was asked to steal from its contracts and to have it prove
something false. It did both, though every test passed. Each finding came from the compiler assuming
something that nobody had written down, so a test for it had not been written either.

| Assumed | What followed | What guards it now |
| --- | --- | --- |
| A price moves in the direction its formula suggests | The buyer in `dutch` paid the lowest price at any time | Both ends of the interval, or a proof that one is enough |
| Without the named action, nothing of a mix is left | `only a lowers x`, when another action also did | The rule is rebuilt without the action |
| Two transactions have the same amounts and hours | `never a with b`, when both were possible | Each has its own, and their intervals overlap |
| Someone who can act picks a convenient moment | `who can act`, when they had to wait | Only the action's own window is theirs to choose, and it can't be empty |
| Fields outlive their state | `never lowers x`, when ending the state did | A state that ends has none |
| Members of a state are all of one kind | A saver withdrew with the seal of a loan | Kinds are marked, and checked |
| Two people have two names | One payment settled two debts | Payments have separate outputs |
| Parameters have their type | A bid from nobody locked an auction | An output for each new party, and shapes for the rest |
| Assets with two names are two assets | A deposit counted twice | They are compared |
| A state is what its declaration says | A promise relied on fields that nobody checks | It holds for well-formed states, and a program tells which are |
| An amount is never negative | `n - 5 ada` paid out when `n` was 1 | Flows that could turn around are checked |
| In a mix, every action takes part | A division by a supply of zero gave everything away | What divides is kept above zero |

A second one attacked the repaired compiler and found more. Three habits explain most of it.

*A position was trusted without tying it to the output it should mean.*

| What followed | What guards it now |
| --- | --- |
| An option was written with too much gold, because its policy looked at a decoy | The policy only accepts the output that holds most claims, and nobody hands out half of them |
| A new loan and an old one shared an output, and a seal was left over | What two inputs make [can't look alike](#what-two-inputs-make-cant-look-alike) |
| Positions -1 and 0 meant the same output, which settled two debts | A payment is counted from the one before it |
| Two payments of ada to one person counted once | Each asset name has its own output |

*A line of the source was dropped without a word.* Of two `becomes`, two `rest` or payments made while
creating a state, some had no effect. A member that didn't end was given away as a whole. An action
could move assets that its state doesn't list, which nothing accounted for, even the seals. All of these
are errors now. `List<T, max 8>` said something that nobody checked, so `max` is gone.

*A condition was dropped because it looked harmless.*

| What followed | What guards it now |
| --- | --- |
| Without any claims, anyone could return "the last one" and take everything | At least one has to return |
| A stated price of zero, or a time before the start, gave everything away | An action checks what it divides by, unless its state always keeps it above zero |
| The winner of an auction in ada had to get an output without ada, which no ledger accepts | Everyone may get more than their `rest` |
| `never lowers x / y` held when both became zero | A quotient has to exist, except that nobody loses once no claims are out |
| Promises about a loan ignored what its pool does | They cover both |
| `2 of keys can act` held for a list with one key | A well-formed state has enough of them |

Sources now also mean what they look like: a `let` for the whole protocol doesn't see the parameters of
an action.

A third one wrote sixty small protocols that look right, and found theft in five of them.

*Two things had one name.*

| What followed | What guards it now |
| --- | --- |
| In `fill(price)`, `require price >= order.price` compared the buyer's number with itself | A name means one thing in an action. A parameter can't be called like a field, a state or an action |
| Selling silver at the price of gold, because both feeds were called `quote` | Actions only add up if they read the same things |
| `becomes account(spend: ...)` for a field called `spent` changed nothing | Each name has to be a field, once |
| A promise about two states was judged by what happens to the first | A promise is about one state |
| A state holding shares of an unnamed pool could never release them | A claim is only known by the state that issues it |

*Something was known only of numbers, amounts or states that nobody had checked.*

| What followed | What guards it now |
| --- | --- |
| Adding `-142` days took money out of a pool | A typed number is at least zero wherever it is used |
| `n / (gold - fee) >= least` held when the divisor was zero | A quotient remembers all that it divides by, and conditions check it |
| A pool could be emptied, because the same action also put something in | What an action takes out is counted after what it puts in |
| Someone with all claims of a pool made another one with any fields | Most claims never leave their state |
| `becomes rated by auditor` without the auditor | The policy repeats the conditions that it can see |

*`can` overlooked a reason to be refused:* a rest that is less than nothing, or other members that still
exist. And two of our own protocols let a customer choose a `start` centuries away, which locked the
owner's item for the price of one period. No compiler can know that this is wrong.

A fourth one wrote an interpreter of the reference, without reading the compiler, and compared it with the
scripts of 731 generated protocols on 67,000 transactions. It found one theft, and nothing proved that was
false except for a sentence of the reference.

| Assumed | What followed | What guards it now |
| --- | --- | --- |
| Eliminating an amount works with any factor that isn't negative | At a price or a bonus of zero, the check on what the state gets disappeared, and all of it could be taken | A factor that may be zero has to meet one that can't, or the amount stays in the redeemer |
| Whoever makes up an old state only chooses what it says | A fee to the protocol, due when claims appear, could be skipped | Such an action can only pay someone whom the old state names |
| Conditions on parameters are never decided when compiling | A correct source didn't build | They are checked like any other |

Writing CIP-113 in Vow showed a fifth. In `regulated`, a holding made by hand could carry the mark that a new one
gets. If it stayed at its address in the same transaction, a transfer took it for the new holding, and the tokens
could go anywhere, out of reach of the rules. The Aiken version had the same mistake. Tags now tell what each input
makes, and every journey is attacked with such a double: a thief gets each output in turn, and looks for another one
that the scripts accept in its place.

Writing the tutorial showed a sixth. The prover knew the assets of a state by the names of its fields. When an action
put another asset in a field, `pool.asset` was still the old amount to it. Anyone could turn a pool of gold into a
pool of junk. `never lowers pool.asset / share.supply` and `anyone can redeem(s)` were still proved, and the script left
out the pool's own `where`, as if it had been. A price could change from 50 dollars to 50 of anything. Amounts now follow the asset. What a state newly names is
read from what it really holds, and must differ from its other assets. A promise about an amount fails when its asset
can change. That needs no form of its own, such as `only reprice changes sale.price`: whoever writes
`sale.price.amount` means an amount of the same thing.

Mixing trades with liquidity showed a seventh. A divisor was taken to be at least one if it only grows with what people do,
even from zero or less. With a price of `total sell_b.n / total sell_a.n`, someone who sold nothing could empty
the pool, since nothing bounds a quotient by zero. Such a divisor is now checked by its action.

Journeys used to have everyone sign whose approval was missing. They could not notice a wrong `by`, and in three of ours
someone acted without an approval that was needed. Now only those who act sign.

An example that breaks a promise is now run before `vow check` says that there is one. In 1 of 48 cases
the scripts refused it.

`tests/broken.tsv` holds broken sources with what the compiler must say about each, `tests/verdicts.txt` every verdict, and each journey is attacked
with people who don't exist.
