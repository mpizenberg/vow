use aiken/builtin.{
  b_data, cons_bytearray, constr_data, head_list, i_data, insert_value,
  list_data, lookup_value, tail_list, un_b_data, un_i_data, un_list_data,
  un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, hash_of, is_owned, keeps_most, latest, none, owner_of, second,
  second_int, supply, third,
}

/// `End` is for what belongs to a pool, and `Exchange` and `Close` for the pool alone.
pub type Redeemer {
  Exchange
  Close
  Insure
  End
  Settle { own: Data, policy: Data, next: Data, sign: Data, event: Data }
  Expire
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

fn value_of(x) {
  un_value_data(second(x))
}

fn asset() -> ByteArray {
  #"8b51efbf04c9c263e1cccd98d50fad05750f94038aef701495a2ef26"
}

const asset_name: ByteArray = "Coin"

fn assets(value) {
  lookup_value(asset(), asset_name, value)
}

const oracle: ByteArray =
  #"12ae31d6868a43174ef9a8600bb62e88131dde7b4261bf82d1d43d60"

const oracle_name: ByteArray = "Oracle"

const rate_num: Int = 3

const rate_den: Int = 100

const term: Int = 1_000_000

// An event can still be reported for a while after the term.
const grace: Int = 500_000

const end: Int = term + grace

// A pool and its policies share one script, so that they can hold the seals of one policy.
//
// Datum of a pool, a list: locked. Datum of a policy, a constructor: cover, start, and the pool's input
// that made it, which tells it from others. The owner is the staking part of the address of the policy.
/// The output that opening the pool spends.
fn seed() -> Data {
  constr_data(
    0,
    [
      b_data(
        #"2c8c297a5dddd51905dbf6e37414230a35377d70609bf40e181b21c4ce8fbbe4",
      ),
      i_data(0),
    ],
  )
}

fn shares_name() -> ByteArray {
  "vCOIN"
}

fn seal() -> ByteArray {
  cons_bytearray(0, shares_name())
}

fn insurance(ctx: Context) -> Bool {
  let Context { tx, redeemer, purpose } = ctx
  let  
      Tx {
        inputs,
        reference_inputs,
        outputs,
        withdrawals,
        validity,
        signatories,
        mint,
        ..
      }
    = tx
  let ref = first(purpose)
  when as_purpose(purpose) is {
    Minting ->
      vow.minting_once_with_seals(
        inputs,
        outputs,
        mint,
        ref,
        redeemer,
        shares_name(),
        seed(),
        fn(out) {
          let value = value_of(out)
          let amount = assets(value)
          let held = lookup_value(un_b_data(ref), shares_name(), value)
          ( second(first(out)) == none() )
            |> both(un_i_data(head_list(un_list_data(datum_of(out)))) == 0)
            |> both(amount >= 1)
            |> both(keeps_most(held))
            |> both(amount + held == supply())
            |> both(lookup_value(un_b_data(ref), seal(), value) == supply())
        },
      )
    Spending -> {
      let own = first(redeemer)
      let input = at(inputs, own)
      let out = second(input)
      let hash = hash_of(out)
      let policy = un_b_data(hash)
      let value = value_of(out)
      ( first(input) == ref )
        |> both(
            when as_redeemer(redeemer) is {
              End ->
                vow.beside(tx, hash, own, second(redeemer), third(redeemer))
              Close -> {
                let minted = lookup_value(policy, _, un_value_data(mint))
                // Members can't end with this action, so all the seals come from the pool.
                ( minted(shares_name()) + supply() == 0 )
                  |> both(minted(seal()) + supply() == 0)
              }
              _ -> {
                let locked = un_i_data(
                  head_list(un_list_data(first(second(purpose)))),
                )
                // The input that ends beside the pool has its position before.
                let next = at(
                  outputs,
                  when as_redeemer(redeemer) is {
                    Exchange -> second(redeemer)
                    Insure -> second(redeemer)
                    _ -> third(redeemer)
                  },
                )
                let next_value = value_of(next)
                let before = assets(value)
                let after = assets(next_value)
                let seal = seal()
                let seals = lookup_value(policy, seal, _)
                let shares = lookup_value(policy, shares_name(), _)
                let becomes = fn(value, locked) {
                  next == constr_data(
                    0,
                    [
                      first(out),
                      value_data(
                        insert_value(asset(), asset_name, after, value),
                      ),
                      constr_data(2, [list_data([i_data(locked)])]),
                      none(),
                    ],
                  )
                }
                // The pool gives or takes one seal with each policy.
                let moves_seal = fn(change, locked) {
                  becomes(
                    insert_value(policy, seal, seals(value) + change, value),
                    locked,
                  )
                }
                keeps_most(shares(value))
                  |> both(
                      when as_redeemer(redeemer) is {
                        Exchange -> {
                          let next_shares = shares(next_value)
                          (
                            ( supply() - next_shares ) * before <= (
                              supply() - shares(value)
                            ) * after
                          )
                            |> both(next_shares < supply())
                            |> both(keeps_most(next_shares))
                            |> both(after >= locked)
                            |> both(
                                becomes(
                                  insert_value(
                                    policy,
                                    shares_name(),
                                    next_shares,
                                    value,
                                  ),
                                  locked,
                                ),
                              )
                        }
                        Insure -> {
                          let made = at(outputs, third(redeemer))
                          let made_value = value_of(made)
                          let start = second(datum_of(made))
                          let next_locked = un_i_data(
                            head_list(un_list_data(datum_of(next))),
                          )
                          let cover = next_locked - locked
                          ( latest(validity) <= un_i_data(start) )
                            |> both(
                                un_i_data(start) <= earliest(validity) + 86_400_000,
                              )
                            |> both(cover >= 1)
                            |> both(
                                cover * rate_num <= ( after - before ) * rate_den,
                              )
                            |> both(next_locked <= after)
                            |> both(hash_of(made) == hash)
                            |> both(is_owned(made))
                            |> both(seals(made_value) >= 1)
                            |> both(
                                lookup_value("", "", made_value) >= 2_000_000,
                              )
                            |> both(
                                third(made) == constr_data(
                                  2,
                                  [constr_data(0, [i_data(cover), start, ref])],
                                ),
                              )
                            |> both(
                                vow.as_output(made).reference_script == none(),
                              )
                            |> both(moves_seal(-1, next_locked))
                        }
                        _ -> {
                          // A policy ends, and the pool no longer owes its cover.
                          let owned = second(at(inputs, second(redeemer)))
                          let slots = datum_of(owned)
                          let cover = un_i_data(first(slots))
                          let start = un_i_data(second(slots))
                          when as_redeemer(redeemer) is {
                            Settle { sign, event, .. } -> {
                              let event = second(at(reference_inputs, event))
                              let num = un_list_data(datum_of(event))
                              let den = tail_list(num)
                              let num = un_i_data(head_list(num))
                              let time = second_int(den)
                              let den = un_i_data(head_list(den))
                              approves(
                                withdrawals,
                                signatories,
                                owner_of(owned),
                                sign,
                              )
                                |> both(
                                    lookup_value(
                                      oracle,
                                      oracle_name,
                                      value_of(event),
                                    ) >= 1,
                                  )
                                |> both(num >= 0)
                                |> both(den >= 1)
                                |> both(num <= den)
                                |> both(time >= start)
                                |> both(time <= start + term)
                                |> both(( before - after ) * den <= cover * num)
                                |> both(after >= 1)
                            }
                            Expire ->
                              ( start + end <= earliest(validity) )
                                |> both(after == before)
                            _ -> fail
                          }
                            |> both(seals(value_of(owned)) == 1)
                            |> both(moves_seal(1, locked - cover))
                        }
                      },
                    )
              }
            },
          )
    }
  }
}

validator pool {
  else(ctx: Context) {
    insurance(ctx)
  }
}

validator policy {
  else(ctx: Context) {
    insurance(ctx)
  }
}
