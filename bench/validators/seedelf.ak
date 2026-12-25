use aiken/builtin.{
  append_bytearray, blake2b_224, bls12_381_g1_add, bls12_381_g1_compress,
  bls12_381_g1_scalar_mul, bls12_381_g1_uncompress, bytearray_to_integer,
  head_list, less_than_bytearray, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, first, none, second,
  supply,
}

/// Someone knows how many times the first point makes the second. The challenge depends on a signer of
/// this transaction, so the proof is worth nothing in another one.
fn proves(
  register: List<Data>,
  signatories: List<Data>,
  answer: Data,
  challenge: Data,
  signer: Data,
) -> Bool {
  let g = un_b_data(head_list(register))
  let u = un_b_data(head_list(tail_list(register)))
  let challenge = un_i_data(challenge)
  bytearray_to_integer(
    True,
    blake2b_224(
      append_bytearray(
        g,
        append_bytearray(
          bls12_381_g1_compress(
            bls12_381_g1_add(
              bls12_381_g1_scalar_mul(
                un_i_data(answer),
                bls12_381_g1_uncompress(g),
              ),
              bls12_381_g1_scalar_mul(challenge, bls12_381_g1_uncompress(u)),
            ),
          ),
          append_bytearray(u, un_b_data(at(signatories, signer))),
        ),
      ),
    ),
  ) == challenge
}

// Datum: id, owner (two points), tag.
validator elf {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, signatories, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          fn(own, id, out, slots, _) {
            let value = un_value_data(second(out))
            let g = tail_list(slots)
            let u = tail_list(g)
            let is_point = fn(slot) {
              less_than_bytearray(
                bls12_381_g1_compress(
                  bls12_381_g1_uncompress(un_b_data(head_list(slot))),
                ),
                #"c0",
              )
            }
            is_point(g)
              |> both(is_point(u))
              |> both(vow.is_short(tail_list(u)))
              |> both(second(first(out)) == none())
              |> both(lookup_value("", "", value) >= 1)
              |> both(
                  lookup_value(un_b_data(own), un_b_data(id), value) == supply(),
                )
          },
        )
      Spending -> {
        let slots = un_list_data(first(second(purpose)))
        let plan = un_list_data(redeemer)
        let proof = tail_list(plan)
        let input = at(inputs, head_list(plan))
        let out = second(input)
        let claims = lookup_value(
          un_b_data(first(first(first(out)))),
          un_b_data(head_list(slots)),
          _,
        )
        let held = claims(un_value_data(second(out)))
        ( first(input) == ref )
          |> both(vow.keeps_most(held))
          |> both(claims(un_value_data(mint)) + held == 0)
          |> both(
              proves(
                tail_list(slots),
                signatories,
                head_list(proof),
                head_list(tail_list(proof)),
                head_list(tail_list(tail_list(proof))),
              ),
            )
      }
    }
  }
}

// Datum: owner (two points).
validator purse {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let proof = un_list_data(redeemer)
    proves(
      un_list_data(first(second(purpose))),
      tx.signatories,
      head_list(proof),
      head_list(tail_list(proof)),
      head_list(tail_list(tail_list(proof))),
    )
  }
}

/// Keeps what it holds for ever, such as the scripts that others refer to.
validator shelf {
  else(_) {
    fail
  }
}
