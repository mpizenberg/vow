use aiken/builtin.{
  constr_data, head_list, i_data, insert_value, list_data, lookup_value,
  tail_list, un_b_data, un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, hash_of, is_owned, keeps_most, latest, none, owner_of,
  seal_of, second, second_int, supply, third,
}

/// `End` is for what belongs to a pool, and `Exchange` and `Close` for the pool alone.
pub type Redeemer {
  Exchange
  Close
  Borrow
  End
  Repay
  Liquidate
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

fn asset() -> ByteArray {
  #"8b51efbf04c9c263e1cccd98d50fad05750f94038aef701495a2ef26"
}

const asset_name: ByteArray = "Coin"

fn assets(value) {
  lookup_value(asset(), asset_name, value)
}

const pledge: ByteArray =
  #"64da6530b690d20e42c9e0a699d342593dc33daea95af28d99dc29a5"

const pledge_name: ByteArray = "Gold"

const oracle: ByteArray =
  #"12ae31d6868a43174ef9a8600bb62e88131dde7b4261bf82d1d43d60"

const oracle_name: ByteArray = "Oracle"

// What a loan owes doubles in ten years.
fn doubling() -> Int {
  315_360_000_000
}

// A pool and its loans share one script, so that they can hold the seals of one policy.
//
// Datum of a pool, a list: id, lent. Datum of a loan, a constructor: id of its pool, debt, since.
// The borrower is the staking part of the address of the loan.
fn lending(ctx: Context) -> Bool {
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
      vow.minting_with_seals(
        inputs,
        outputs,
        mint,
        ref,
        redeemer,
        fn(own, id, out, slots) {
          let value = un_value_data(second(out))
          let own = un_b_data(own)
          let amount = assets(value)
          let held = lookup_value(own, un_b_data(id), value)
          ( second(first(out)) == none() )
            |> both(second_int(slots) == 0)
            |> both(amount >= 1)
            |> both(keeps_most(held))
            |> both(amount + held == supply())
            |> both(lookup_value(own, seal_of(id), value) == supply())
        },
      )
    Spending -> {
      let own = first(redeemer)
      let input = at(inputs, own)
      let out = second(input)
      let hash = hash_of(out)
      let policy = un_b_data(hash)
      let value = un_value_data(second(out))
      ( first(input) == ref )
        |> both(
            when as_redeemer(redeemer) is {
              End ->
                vow.beside(tx, hash, own, second(redeemer), third(redeemer))
              Close -> {
                let id = head_list(un_list_data(first(second(purpose))))
                let minted = lookup_value(policy, _, un_value_data(mint))
                // Members can't end with this action, so all the seals come from the pool.
                ( minted(un_b_data(id)) + supply() == 0 )
                  |> both(minted(seal_of(id)) + supply() == 0)
              }
              _ -> {
                let id = un_list_data(first(second(purpose)))
                let lent = second_int(id)
                let id = head_list(id)
                // The input that ends beside the pool has its position before.
                let next = at(
                  outputs,
                  when as_redeemer(redeemer) is {
                    Exchange -> second(redeemer)
                    Borrow -> second(redeemer)
                    _ -> third(redeemer)
                  },
                )
                let next_value = un_value_data(second(next))
                let before = assets(value)
                let after = assets(next_value)
                let seal = seal_of(id)
                let seals = lookup_value(policy, seal, _)
                let shares = lookup_value(policy, un_b_data(id), _)
                let becomes = fn(value, lent) {
                  next == constr_data(
                    0,
                    [
                      first(out),
                      value_data(
                        insert_value(asset(), asset_name, after, value),
                      ),
                      constr_data(2, [list_data([id, i_data(lent)])]),
                      none(),
                    ],
                  )
                }
                // What the pledge is worth above a debt, both multiplied by the denominators and by `unit`,
                // which includes the limit. The price is recent.
                let margin = fn(quote, loan, debt, unit) {
                  let out = second(at(reference_inputs, quote))
                  let num = un_list_data(datum_of(out))
                  let den = tail_list(num)
                  let num = un_i_data(head_list(num))
                  let time = second_int(den)
                  let den = un_i_data(head_list(den))
                  if (
                    lookup_value(
                      oracle,
                      oracle_name,
                      un_value_data(second(out)),
                    ) >= 1
                  )
                    |> both(num >= 0)
                    |> both(den >= 1)
                    |> both(time >= 0)
                    |> both(latest(validity) <= time + 600_000) {
                    lookup_value(
                      pledge,
                      pledge_name,
                      un_value_data(second(loan)),
                    ) * num * unit - debt * den
                  } else {
                    fail
                  }
                }
                // The pool gives or takes one seal with each loan.
                let moves_seal = fn(change, lent) {
                  becomes(
                    insert_value(policy, seal, seals(value) + change, value),
                    lent,
                  )
                }
                keeps_most(shares(value))
                  |> both(
                      when as_redeemer(redeemer) is {
                        Exchange -> {
                          let next_shares = shares(next_value)
                          (
                            ( supply() - next_shares ) * ( lent + before ) <= (
                              supply() - shares(value)
                            ) * ( lent + after )
                          )
                            |> both(next_shares < supply())
                            |> both(keeps_most(next_shares))
                            |> both(
                                becomes(
                                  insert_value(
                                    policy,
                                    un_b_data(id),
                                    next_shares,
                                    value,
                                  ),
                                  lent,
                                ),
                              )
                        }
                        Borrow -> {
                          let loan = at(outputs, vow.fourth(redeemer))
                          let debt = before - after
                          let start = un_i_data(third(datum_of(loan)))
                          ( margin(third(redeemer), loan, 2 * debt, 1) >= 0 )
                            |> both(debt >= 1)
                            |> both(start >= 0)
                            |> both(start <= earliest(validity))
                            |> both(hash_of(loan) == hash)
                            |> both(is_owned(loan))
                            |> both(seals(un_value_data(second(loan))) >= 1)
                            |> both(
                                third(loan) == constr_data(
                                  2,
                                  [
                                    constr_data(
                                      0,
                                      [id, i_data(debt), i_data(start)],
                                    ),
                                  ],
                                ),
                              )
                            |> both(
                                vow.as_output(loan).reference_script == none(),
                              )
                            |> both(moves_seal(-1, lent + debt))
                        }
                        _ -> {
                          // A loan ends, and what is owed enters the pool.
                          let loan = second(at(inputs, second(redeemer)))
                          let debt = datum_of(loan)
                          let since = fn() { un_i_data(third(debt)) }
                          let debt = un_i_data(second(debt))
                          let owed = fn(now) {
                            debt * ( doubling() + now - since() )
                          }
                          when as_redeemer(redeemer) is {
                            Repay ->
                              approves(
                                withdrawals,
                                signatories,
                                owner_of(loan),
                                vow.fourth(redeemer),
                              )
                            Liquidate ->
                              margin(
                                vow.fourth(redeemer),
                                loan,
                                owed(earliest(validity)),
                                236_520_000_000,
                              ) < 0
                            _ -> fail
                          }
                            |> both(seals(un_value_data(second(loan))) == 1)
                            |> both(
                                owed(latest(validity)) <= ( after - before ) * doubling(),
                              )
                            |> both(moves_seal(1, lent - debt))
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
    lending(ctx)
  }
}

validator loan {
  else(ctx: Context) {
    lending(ctx)
  }
}
