//// What the baselines share: raw access to the script context, which costs less than typed
//// access, and the creation of states identified by the output they consume.

use aiken/builtin.{
  b_data, blake2b_224, cons_bytearray, constr_data, drop_list, head_list,
  snd_pair, tail_list, un_b_data, un_constr_data, un_i_data, un_list_data,
  un_map_data,
}

/// The whole supply of a claim.
pub const supply: Int = 9223372036854775807

pub fn fields(d: Data) -> List<Data> {
  snd_pair(un_constr_data(d))
}

pub fn at(xs: List<Data>, i: Data) -> Data {
  head_list(drop_list(un_i_data(i), xs))
}

/// The data every way to create a state starts from: each token minted under `own` is new, and
/// `check` accepts the output that holds the state. Any amount can be burnt.
pub fn minting(
  plan: Data,
  own: ByteArray,
  tx: Data,
  check: fn(ByteArray, List<Data>, List<Data>) -> Bool,
) -> Bool {
  let info = fields(tx)
  let inputs = un_list_data(head_list(info))
  let info2 = tail_list(tail_list(info))
  let outputs = un_list_data(head_list(info2))
  let plan = un_list_data(plan)
  let entry = head_list(
    drop_list(
      un_i_data(head_list(plan)),
      un_map_data(head_list(tail_list(tail_list(info2)))),
    ),
  )
  and {
    builtin.fst_pair(entry) == b_data(own),
    each(
      un_map_data(snd_pair(entry)),
      tail_list(plan),
      own,
      inputs,
      outputs,
      check,
    ),
  }
}

fn each(
  tokens: Pairs<Data, Data>,
  plans: List<Data>,
  own: ByteArray,
  inputs: List<Data>,
  outputs: List<Data>,
  check: fn(ByteArray, List<Data>, List<Data>) -> Bool,
) -> Bool {
  when tokens is {
    [] -> True
    [Pair(name, amount), ..rest] -> {
      let amount = un_i_data(amount)
      let valid = if amount < 0 {
        True
      } else {
        let plan = un_list_data(head_list(plans))
        let seed = fields(head_list(fields(at(inputs, head_list(plan)))))
        let out = fields(at(outputs, head_list(tail_list(plan))))
        let after = tail_list(tail_list(out))
        let id = un_b_data(name)
        and {
          amount == supply,
          id == blake2b_224(
            cons_bytearray(
              un_i_data(head_list(tail_list(seed))),
              un_b_data(head_list(seed)),
            ),
          ),
          head_list(fields(head_list(out))) == constr_data(1, [b_data(own)]),
          un_constr_data(head_list(tail_list(after))).1st == 1,
          check(id, out, un_list_data(head_list(fields(head_list(after))))),
        }
      }
      if valid {
        each(rest, tail_list(plans), own, inputs, outputs, check)
      } else {
        fail
      }
    }
  }
}

/// Field `i` of the transaction, for fields far down the list.
pub fn field(info: List<Data>, i: Int) -> Data {
  head_list(drop_list(i, info))
}

/// Whether the credential signed, or runs as a script, at the given position.
pub fn approves(info: List<Data>, credential: Data, index: Data) -> Bool {
  let parts = un_constr_data(credential)
  if parts.1st == 0 {
    at(un_list_data(field(info, 8)), index) == head_list(parts.2nd)
  } else {
    builtin.fst_pair(
      head_list(drop_list(un_i_data(index), un_map_data(field(info, 6)))),
    ) == credential
  }
}

/// Upper bound of the validity interval. Fails if there is none.
pub fn latest(info: List<Data>) -> Int {
  let upper = head_list(tail_list(fields(field(info, 7))))
  un_i_data(head_list(fields(head_list(fields(upper)))))
}

/// Lower bound of the validity interval. Fails if there is none.
pub fn earliest(info: List<Data>) -> Int {
  let lower = head_list(fields(field(info, 7)))
  un_i_data(head_list(fields(head_list(fields(lower)))))
}

/// The datum of an output that pays what a state owes.
pub fn tag(ref: Data) -> Data {
  constr_data(2, [ref])
}
