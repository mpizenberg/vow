use aiken/builtin.{
  constr_data, head_list, i_data, insert_value, list_data, lookup_value,
  tail_list, un_b_data, un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, hash_of, is_owned, latest, none, owner_of, seal_of, second,
  supply, third,
}

/// `End` is for what belongs to a pool, and `Exchange` and `Close` for the pool alone.
pub type Redeemer {
  Exchange
  Close
  Insure
  End
  Settle
  Expire
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// A pool and its policies share one script, so that they can hold the seals of one policy.
//
// Datum of a pool, a list: id, locked. Datum of a policy, a constructor: id of its pool, cover,
// start. The owner is the staking part of the address of the policy.
fn insurance(
  ctx: Context,
  asset: Data,
  asset_name: Data,
  oracle: Data,
  oracle_name: Data,
  rate_num: Data,
  rate_den: Data,
  term: Data,
  grace: Data,
) -> Bool {
  let Context { tx, redeemer, purpose } = ctx
  let assets = lookup_value(un_b_data(asset), un_b_data(asset_name), _)
  when as_purpose(purpose) is {
    Minting ->
      vow.minting_with_seals(
        ctx,
        fn(own, id, out, slots) {
          let value = un_value_data(second(out))
          let own = un_b_data(own)
          let amount = assets(value)
          ( second(first(out)) == none() )
            |> both(un_i_data(head_list(tail_list(slots))) == 0)
            |> both(amount >= 1)
            |> both(
                amount + lookup_value(own, un_b_data(id), value) == supply(),
              )
            |> both(lookup_value(own, seal_of(id), value) == supply())
        },
      )
    Spending -> {
      let  
          Tx {
            inputs,
            reference_inputs,
            outputs,
            withdrawals,
            validity,
            signatories,
            ..
          }
        = tx
      let own = first(redeemer)
      let input = at(inputs, own)
      let out = second(input)
      let hash = hash_of(out)
      let policy = un_b_data(hash)
      let value = un_value_data(second(out))
      ( first(input) == first(purpose) )
        |> both(
            when as_redeemer(redeemer) is {
              End ->
                when
                  as_redeemer(
                    vow.beside(tx, hash, own, second(redeemer), third(redeemer)),
                  )
                is {
                  Settle -> True
                  Expire -> True
                  _ -> fail
                }
              Close -> {
                let id = head_list(un_list_data(first(second(purpose))))
                let minted = lookup_value(policy, _, un_value_data(tx.mint))
                let seal = seal_of(id)
                ( lookup_value(policy, seal, value) == supply() )
                  |> both(minted(un_b_data(id)) + supply() == 0)
                  |> both(minted(seal) + supply() == 0)
              }
              _ -> {
                let id = un_list_data(first(second(purpose)))
                let locked = un_i_data(head_list(tail_list(id)))
                let id = head_list(id)
                let next = at(outputs, own)
                let next_value = un_value_data(second(next))
                let before = assets(value)
                let after = assets(next_value)
                let seal = seal_of(id)
                let seals = lookup_value(policy, seal, _)
                let becomes = fn(value, locked) {
                  next == constr_data(
                    0,
                    [
                      first(out),
                      value_data(
                        insert_value(
                          un_b_data(asset),
                          un_b_data(asset_name),
                          after,
                          value,
                        ),
                      ),
                      constr_data(2, [list_data([id, i_data(locked)])]),
                      none(),
                    ],
                  )
                }
                // A pool that keeps most seals is genuine. It gives or takes one with each policy.
                let moves_seal = fn(change, locked) {
                  let seals = seals(value)
                  ( seals >= 4611686018427387903 )
                    |> both(
                        becomes(
                          insert_value(policy, seal, seals + change, value),
                          locked,
                        ),
                      )
                }
                // A policy ends, and the pool no longer owes its cover.
                let ends = fn(check) {
                  let owned = second(at(inputs, second(redeemer)))
                  let slots = datum_of(owned)
                  let cover = un_i_data(second(slots))
                  check(owned, cover, un_i_data(third(slots)))
                    |> both(seals(un_value_data(second(owned))) == 1)
                    |> both(moves_seal(1, locked - cover))
                }
                when as_redeemer(redeemer) is {
                  Exchange -> {
                    let shares = lookup_value(policy, un_b_data(id), _)
                    let next_shares = shares(next_value)
                    (
                      ( supply() - next_shares ) * before <= (
                        supply() - shares(value)
                      ) * after
                    )
                      |> both(after >= 1)
                      |> both(after >= locked)
                      |> both(
                          becomes(
                            insert_value(
                              policy,
                              un_b_data(id),
                              next_shares,
                              value,
                            ),
                            locked,
                          ),
                        )
                  }
                  Insure -> {
                    let made = at(outputs, second(redeemer))
                    let made_value = un_value_data(second(made))
                    let start = third(datum_of(made))
                    let next_locked = un_i_data(
                      head_list(tail_list(un_list_data(datum_of(next)))),
                    )
                    let cover = next_locked - locked
                    ( latest(validity) <= un_i_data(start) )
                      |> both(un_i_data(start) >= 0)
                      |> both(cover >= 1)
                      |> both(
                          cover * un_i_data(rate_num) <= ( after - before ) * un_i_data(
                            rate_den,
                          ),
                        )
                      |> both(next_locked >= 0)
                      |> both(next_locked <= after)
                      |> both(hash_of(made) == hash)
                      |> both(is_owned(made))
                      |> both(lookup_value("", "", made_value) >= 2_000_000)
                      |> both(seals(made_value) >= 1)
                      |> both(
                          third(made) == constr_data(
                            2,
                            [constr_data(0, [id, i_data(cover), start])],
                          ),
                        )
                      |> both(vow.as_output(made).reference_script == none())
                      |> both(moves_seal(-1, next_locked))
                  }
                  Settle ->
                    ends(
                      fn(owned, cover, start) {
                        let event = second(
                          at(reference_inputs, vow.fourth(redeemer)),
                        )
                        let num = un_list_data(datum_of(event))
                        let den = tail_list(num)
                        let num = un_i_data(head_list(num))
                        let time = un_i_data(head_list(tail_list(den)))
                        let den = un_i_data(head_list(den))
                        approves(
                          withdrawals,
                          signatories,
                          owner_of(owned),
                          third(redeemer),
                        )
                          |> both(
                              lookup_value(
                                un_b_data(oracle),
                                un_b_data(oracle_name),
                                un_value_data(second(event)),
                              ) >= 1,
                            )
                          |> both(num >= 0)
                          |> both(den >= 1)
                          |> both(num <= den)
                          |> both(time >= 0)
                          |> both(time >= start)
                          |> both(time <= start + un_i_data(term))
                          |> both(( before - after ) * den <= cover * num)
                          |> both(after >= 1)
                      },
                    )
                  Expire ->
                    ends(
                      fn(_, _, start) {
                        (
                          start + un_i_data(term) + un_i_data(grace) <= earliest(
                            validity,
                          )
                        )
                          |> both(after == before)
                      },
                    )
                  _ -> fail
                }
              }
            },
          )
    }
  }
}

validator pool(
  asset: Data,
  asset_name: Data,
  oracle: Data,
  oracle_name: Data,
  rate_num: Data,
  rate_den: Data,
  term: Data,
  grace: Data,
) {
  else(ctx: Context) {
    insurance(
      ctx,
      asset,
      asset_name,
      oracle,
      oracle_name,
      rate_num,
      rate_den,
      term,
      grace,
    )
  }
}

validator policy(
  asset: Data,
  asset_name: Data,
  oracle: Data,
  oracle_name: Data,
  rate_num: Data,
  rate_den: Data,
  term: Data,
  grace: Data,
) {
  else(ctx: Context) {
    insurance(
      ctx,
      asset,
      asset_name,
      oracle,
      oracle_name,
      rate_num,
      rate_den,
      term,
      grace,
    )
  }
}
