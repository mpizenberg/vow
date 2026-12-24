//// What the baselines share. A script reads the transaction as raw data, which costs less than
//// checking its shape: a wrong shape makes the read fail.

use aiken/builtin.{
  blake2b_224, cons_bytearray, constr_data, drop_list, head_list,
  index_bytearray, less_than_equals_bytearray, lookup_value, slice_bytearray,
  tail_list, un_b_data, un_i_data, un_list_data, un_map_data, un_value_data,
  value_data,
}

/// The parts of a transaction that the baselines read.
pub type Tx {
  inputs: List<Data>,
  reference_inputs: List<Data>,
  outputs: List<Data>,
  fee: Data,
  mint: Data,
  certificates: Data,
  withdrawals: Pairs<Data, Int>,
  validity: Data,
  signatories: List<Data>,
  redeemers: Pairs<Data, Data>,
}

pub type Context {
  tx: Tx,
  redeemer: Data,
  purpose: Data,
}

/// What a script runs for. `when` takes any other purpose for `Spending`, which then fails because
/// no input has the first field of that purpose for reference.
pub type Purpose {
  Minting
  Spending
}

pub fn as_purpose(d: Data) -> Purpose {
  let read: fn(Data) -> Purpose = fn(x: Purpose) { x }
  read(d)
}

pub type Output {
  address: Data,
  value: Data,
  datum: Data,
  reference_script: Data,
}

pub type Credential {
  Key(Data)
  Script(Data)
}

/// The first fields of any constructor.
type Fields {
  first: Data,
  second: Data,
}

// A function that expects a type also accepts raw data once it is given the type below. Nothing
// is checked: this only decides how the data is read.

pub fn first(d: Data) -> Data {
  let read: fn(Data) -> Data = fn(x: Fields) { x.first }
  read(d)
}

pub fn second(d: Data) -> Data {
  let read: fn(Data) -> Data = fn(x: Fields) { x.second }
  read(d)
}

pub fn third(d: Data) -> Data {
  as_output(d).datum
}

pub fn fourth(d: Data) -> Data {
  as_output(d).reference_script
}

pub fn as_output(d: Data) -> Output {
  let read: fn(Data) -> Output = fn(x: Output) { x }
  read(d)
}

/// The same output with another value.
pub fn with_value(out: Data, value) -> Data {
  let changed: Data = Output { ..as_output(out), value: value_data(value) }
  changed
}

fn as_credential(d: Data) -> Credential {
  let read: fn(Data) -> Credential = fn(x: Credential) { x }
  read(d)
}

/// What the datum of an output contains. Without an inline datum, this gives bytes or fails, so
/// it never equals a reference nor reads as slots.
pub fn datum_of(out: Data) -> Data {
  first(third(out))
}

pub fn at(xs: List<a>, i: Data) -> a {
  head_list(drop_list(un_i_data(i), xs))
}

/// Cheaper than `&&` from a few checks on, because the test is in the script only once. Both sides
/// are always evaluated.
pub fn both(a: Bool, b: Bool) -> Bool {
  if a {
    b
  } else {
    fail
  }
}

/// Whether the credential signed, or runs as a script, at the given position.
pub fn approves(
  withdrawals: Pairs<Data, Int>,
  signatories: List<Data>,
  who: Data,
  i: Data,
) -> Bool {
  let i = un_i_data(i)
  when as_credential(who) is {
    Key(_) -> head_list(drop_list(i, signatories)) == first(who)
    Script(_) -> head_list(drop_list(i, withdrawals)).1st == who
  }
}

/// Upper bound of the validity interval. Fails if there is none.
pub fn latest(validity: Data) -> Int {
  un_i_data(first(first(second(validity))))
}

/// Lower bound of the validity interval. Fails if there is none.
pub fn earliest(validity: Data) -> Int {
  un_i_data(first(first(first(validity))))
}

// These are functions because the compiler repeats a constant at each use.

/// No staking part, or no reference script.
pub fn none() -> Data {
  constr_data(1, [])
}

/// The whole supply of a claim.
pub fn supply() -> Int {
  9223372036854775807
}

/// Whether an output has an owner in the staking part of its address, which only
/// `Some(Inline(credential))` can hold.
pub fn is_owned(out: Data) -> Bool {
  less_than_equals_bytearray(
    "",
    un_b_data(first(first(first(second(first(out)))))),
  )
}

/// The credential in the staking part of the address.
pub fn owner_of(out: Data) -> Data {
  first(first(second(first(out))))
}

/// What a script holds its states with. A key hash is never the hash of a script.
pub fn hash_of(out: Data) -> Data {
  first(first(first(out)))
}

/// The data every way to create a state starts from: each token minted under the policy is new, and
/// `check` accepts the output that holds the state. Any amount can be burnt.
pub fn minting(
  ctx: Context,
  check: fn(Data, Data, Data, List<Data>) -> Bool,
) -> Bool {
  minted(
    ctx,
    fn(inputs, outputs, _, own, name, plan) {
      let plan = un_list_data(plan)
      created(
        inputs,
        outputs,
        own,
        name,
        head_list(plan),
        head_list(tail_list(plan)),
        check,
      )
    },
  )
}

/// The same for a state that others belong to, whose seals are minted with its claims.
pub fn minting_with_seals(
  ctx: Context,
  check: fn(Data, Data, Data, List<Data>) -> Bool,
) -> Bool {
  minted(
    ctx,
    fn(inputs, outputs, mint, own, name, plan) {
      when as_plan(plan) is {
        Create(seed, new) ->
          created(inputs, outputs, own, name, seed, new, check)
        Seal -> {
          // The claims come with their own plan, which finds all the seals in the new state. The
          // first byte excludes the empty name, which would be its own claim.
          let name = un_b_data(name)
          lookup_value(
            un_b_data(own),
            slice_bytearray(1, 28, name),
            un_value_data(mint),
          ) == supply() + index_bytearray(name, 0)
        }
        _ -> fail
      }
    },
  )
}

pub type Plan {
  Create(Data, Data)
  Seal
  UnknownPlan
}

fn as_plan(d: Data) -> Plan {
  let read: fn(Data) -> Plan = fn(x: Plan) { x }
  read(d)
}

/// What proves that a state belongs to the one with this identity.
pub fn seal_of(id: Data) -> ByteArray {
  cons_bytearray(0, un_b_data(id))
}

/// For a state that ends beside its whole: the redeemer of the whole, at `turn`, which has the same
/// script and looks after the input `own`. The caller checks which action it is.
pub fn beside(tx: Tx, hash: Data, own: Data, whole: Data, turn: Data) -> Data {
  let whole = at(tx.inputs, whole)
  let turn = at(tx.redeemers, turn)
  expect hash_of(second(whole)) == hash
  expect first(turn.1st) == first(whole)
  expect second(turn.2nd) == own
  turn.2nd
}

fn minted(
  ctx: Context,
  check: fn(List<Data>, List<Data>, Data, Data, Data, Data) -> Bool,
) -> Bool {
  let Context { tx, redeemer, purpose } = ctx
  let Tx { inputs, outputs, mint, .. } = tx
  let own = first(purpose)
  let plan = un_list_data(redeemer)
  let entry = head_list(
    drop_list(un_i_data(head_list(plan)), un_map_data(mint)),
  )
  each(
    un_map_data(entry.2nd),
    tail_list(plan),
    check(inputs, outputs, mint, own, _, _),
  )
    |> both(entry.1st == own)
}

fn created(
  inputs: List<Data>,
  outputs: List<Data>,
  own: Data,
  name: Data,
  seed: Data,
  new: Data,
  check: fn(Data, Data, Data, List<Data>) -> Bool,
) -> Bool {
  let seed = first(at(inputs, seed))
  let out = at(outputs, new)
  let Output { datum, reference_script, .. } = as_output(out)
  let slots = un_list_data(first(datum))
  check(own, name, out, slots)
    |> both(
        un_b_data(name) == blake2b_224(
          cons_bytearray(un_i_data(second(seed)), un_b_data(first(seed))),
        ),
      )
    |> both(hash_of(out) == own)
    |> both(reference_script == none())
    |> both(head_list(slots) == name)
}

fn each(
  tokens: Pairs<Data, Data>,
  plans: List<Data>,
  check: fn(Data, Data) -> Bool,
) -> Bool {
  when tokens is {
    [] -> True
    [Pair(name, amount), ..rest] -> {
      let amount = un_i_data(amount)
      each(rest, tail_list(plans), check)
        |> both(
            if amount == supply() {
              check(name, head_list(plans))
            } else {
              amount < 0
            },
          )
    }
  }
}
