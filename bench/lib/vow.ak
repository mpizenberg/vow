//// What the baselines share. A script reads the transaction as raw data, which costs less than
//// checking its shape: a wrong shape makes the read fail.

use aiken/builtin.{
  blake2b_224, cons_bytearray, constr_data, drop_list, head_list, tail_list,
  un_b_data, un_i_data, un_list_data, un_map_data, value_data,
}

/// The parts of a transaction that the baselines read.
pub type Tx {
  inputs: List<Data>,
  reference_inputs: Data,
  outputs: List<Data>,
  fee: Data,
  mint: Data,
  certificates: Data,
  withdrawals: Pairs<Data, Int>,
  validity: Data,
  signatories: List<Data>,
}

pub type Context {
  tx: Tx,
  redeemer: Data,
  purpose: Data,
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

/// The data every way to create a state starts from: each token minted under the policy is new, and
/// `check` accepts the output that holds the state. Any amount can be burnt.
pub fn minting(
  ctx: Context,
  check: fn(Data, Data, Data, List<Data>) -> Bool,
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
    fn(name, plan) {
      let plan = un_list_data(plan)
      let seed = first(at(inputs, head_list(plan)))
      let out = at(outputs, head_list(tail_list(plan)))
      let Output { datum, reference_script, .. } = as_output(out)
      let slots = un_list_data(first(datum))
      check(own, name, out, slots)
        |> both(
            un_b_data(name) == blake2b_224(
              cons_bytearray(un_i_data(second(seed)), un_b_data(first(seed))),
            ),
          )
        |> both(first(first(first(out))) == own)
        |> both(reference_script == none())
        |> both(head_list(slots) == name)
    },
  )
    |> both(entry.1st == own)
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
            if amount < 0 {
              True
            } else {
              check(name, head_list(plans)) |> both(amount == supply())
            },
          )
    }
  }
}
