//// What the baselines share. A script reads the transaction as raw data, which costs less than
//// checking its shape: a wrong shape makes the read fail.

use aiken/builtin.{
  blake2b_224, cons_bytearray, cons_list, constr_data, contains_value, drop_list,
  head_list, index_bytearray, length_of_bytearray, less_than_equals_bytearray,
  list_data, lookup_value, slice_bytearray, tail_list, un_b_data, un_constr_data,
  un_i_data, un_list_data, un_map_data, un_value_data, value_data,
}

/// The parts of a transaction that the baselines read.
pub type Tx {
  inputs: List<Data>,
  reference_inputs: List<Data>,
  outputs: List<Data>,
  fee: Data,
  mint: Data,
  certificates: Data,
  withdrawals: Pairs<Data, Data>,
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

/// The same output with another value, for a state without claims that the input `own` makes. The tag in
/// the first slot says so: without it, one output would pass for what two inputs make.
pub fn retagged(out: Data, own: Data, value) -> Data {
  let slots = cons_list(own, tail_list(un_list_data(datum_of(out))))
  let changed: Data = Output {
    ..as_output(out),
    value: value_data(value),
    datum: constr_data(2, [list_data(slots)]),
  }
  changed
}

/// What the datum of an output contains. Without an inline datum, this gives bytes or fails, so
/// it never equals a reference nor reads as slots.
pub fn datum_of(out: Data) -> Data {
  first(third(out))
}

/// The output pays at least the value to someone, on behalf of `ref`.
pub fn receives(out: Data, to: Data, value, ref: Data) -> Bool {
  ( first(out) == to )
    |> both(datum_of(out) == ref)
    |> both(contains_value(un_value_data(second(out)), value))
}

/// Whether a state keeps most of its claims. No other output can, so nothing else passes for it.
pub fn keeps_most(held: Int) -> Bool {
  4611686018427387903 < held
}

/// Whether the first slot can be a policy or a name. Longer ones could make the state too large to
/// spend.
pub fn is_short(slots: List<Data>) -> Bool {
  length_of_bytearray(un_b_data(head_list(slots))) <= 64
}

/// The number in the second slot.
pub fn second_int(slots: List<Data>) -> Int {
  un_i_data(head_list(tail_list(slots)))
}

pub fn at(xs: List<a>, i: Data) -> a {
  head_list(drop_list(un_i_data(i), xs))
}

/// A new state without claims, at a position that counts from the output after `next`. This one continues
/// the state that makes both, and could look just like the new one.
pub fn after(outputs: List<Data>, next: Data, position: Data) -> Data {
  at(tail_list(drop_list(un_i_data(next), outputs)), position)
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
  withdrawals: Pairs<Data, Data>,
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
/// `check` accepts the output that holds the state. Its last argument is what the redeemer adds for
/// it. Any amount can be burnt.
pub fn minting(
  inputs: List<Data>,
  outputs: List<Data>,
  mint: Data,
  own: Data,
  redeemer: Data,
  check: fn(Data, Data, Data, List<Data>, fn() -> List<Data>) -> Bool,
) -> Bool {
  minted(
    mint,
    own,
    redeemer,
    fn(name, plan) {
      let plan = un_list_data(plan)
      created(
        inputs,
        outputs,
        own,
        name,
        head_list(plan),
        head_list(tail_list(plan)),
        check(_, _, _, _, fn() { tail_list(tail_list(plan)) }),
      )
    },
  )
}

/// The same for the only state whose claims have this name. Spending `only` happens once, so there is no
/// second one.
pub fn minting_once(
  inputs: List<Data>,
  outputs: List<Data>,
  mint: Data,
  own: Data,
  redeemer: Data,
  id: ByteArray,
  only: Data,
  check: fn(Data) -> Bool,
) -> Bool {
  minted(
    mint,
    own,
    redeemer,
    fn(name, plan) {
      let plan = un_list_data(plan)
      created_once(
        inputs,
        outputs,
        own,
        name,
        head_list(plan),
        head_list(tail_list(plan)),
        id,
        only,
        check,
      )
    },
  )
}

/// The same for such a state that others belong to.
pub fn minting_once_with_seals(
  inputs: List<Data>,
  outputs: List<Data>,
  mint: Data,
  own: Data,
  redeemer: Data,
  id: ByteArray,
  only: Data,
  check: fn(Data) -> Bool,
) -> Bool {
  minted(
    mint,
    own,
    redeemer,
    fn(name, plan) {
      when as_plan(plan) is {
        Create(seed, new) ->
          created_once(inputs, outputs, own, name, seed, new, id, only, check)
        Seal ->
          // The claims come with their own plan, which finds all the seals in the new state.
          ( un_b_data(name) == cons_bytearray(0, id) )
            |> both(
                lookup_value(un_b_data(own), id, un_value_data(mint)) == supply(),
              )
        _ -> fail
      }
    },
  )
}

/// The same for a state that others belong to, whose seals are minted with its claims.
pub fn minting_with_seals(
  inputs: List<Data>,
  outputs: List<Data>,
  mint: Data,
  own: Data,
  redeemer: Data,
  check: fn(Data, Data, Data, List<Data>) -> Bool,
) -> Bool {
  minted(
    mint,
    own,
    redeemer,
    fn(name, plan) {
      when as_plan(plan) is {
        Create(seed, new) ->
          created(inputs, outputs, own, name, seed, new, check)
        Seal ->
          // The claims come with their own plan, which finds all the seals in the new state. The
          // first byte excludes the empty name, which would be its own claim.
          lookup_value(
            un_b_data(own),
            slice_bytearray(1, 28, un_b_data(name)),
            un_value_data(mint),
          ) == supply() + index_bytearray(un_b_data(name), 0)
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

/// The name of the claims of a state that starts from this input. Spending an output happens once, so
/// no other state has it.
pub fn id_from(ref: Data) -> ByteArray {
  blake2b_224(cons_bytearray(un_i_data(second(ref)), un_b_data(first(ref))))
}

/// What proves that a state belongs to the one with this identity.
pub fn seal_of(id: Data) -> ByteArray {
  cons_bytearray(0, un_b_data(id))
}

/// For a state that ends beside its whole: whether the whole, whose redeemer is at `turn`, has the same
/// script and looks after the input `own`. In every such protocol the actions that end a state beside
/// its whole are the last ones, from the constructor 4 on, and the whole refuses unknown ones.
pub fn beside(tx: Tx, hash: Data, own: Data, whole: Data, turn: Data) -> Bool {
  let whole = at(tx.inputs, whole)
  let turn = at(tx.redeemers, turn)
  ( hash_of(second(whole)) == hash )
    |> both(first(turn.1st) == first(whole))
    |> both(second(turn.2nd) == own)
    |> both(un_constr_data(turn.2nd).1st >= 4)
}

fn minted(
  mint: Data,
  own: Data,
  redeemer: Data,
  check: fn(Data, Data) -> Bool,
) -> Bool {
  let plan = un_list_data(redeemer)
  let entry = head_list(
    drop_list(un_i_data(head_list(plan)), un_map_data(mint)),
  )
  each(un_map_data(entry.2nd), tail_list(plan), check)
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
    |> both(un_b_data(name) == id_from(seed))
    |> both(hash_of(out) == own)
    |> both(reference_script == none())
    |> both(head_list(slots) == name)
}

fn created_once(
  inputs: List<Data>,
  outputs: List<Data>,
  own: Data,
  name: Data,
  seed: Data,
  new: Data,
  id: ByteArray,
  only: Data,
  check: fn(Data) -> Bool,
) -> Bool {
  let out = at(outputs, new)
  check(out)
    |> both(un_b_data(name) == id)
    |> both(first(at(inputs, seed)) == only)
    |> both(hash_of(out) == own)
    |> both(fourth(out) == none())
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
