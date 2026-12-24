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

// Milliseconds of 365 days, for a rate per year.
const year: Int = 31_536_000_000

// A pool and its loans share one script, so that they can hold the seals of one policy.
//
// Datum of a pool, a list: id, lent. Datum of a loan, a constructor: id of its pool, debt, since.
// The borrower is the staking part of the address of the loan.
fn lending(
  ctx: Context,
  asset: Data,
  asset_name: Data,
  pledge: Data,
  pledge_name: Data,
  oracle: Data,
  oracle_name: Data,
  rate_num: Data,
  rate_den: Int,
  limit_num: Data,
  limit_den: Data,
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
      let ref = first(purpose)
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
                when
                  as_redeemer(
                    vow.beside(tx, hash, own, second(redeemer), third(redeemer)),
                  )
                is {
                  Repay -> True
                  Liquidate -> True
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
                let lent = un_i_data(head_list(tail_list(id)))
                let id = head_list(id)
                let next = at(outputs, own)
                let next_value = un_value_data(second(next))
                let before = assets(value)
                let after = assets(next_value)
                let seal = seal_of(id)
                let seals = lookup_value(policy, seal, _)
                let becomes = fn(value, lent) {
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
                      constr_data(2, [list_data([id, i_data(lent)])]),
                      none(),
                    ],
                  )
                }
                // What the pledge allows above a debt that is counted in `unit`, multiplied by the
                // denominators. The price is recent.
                let margin = fn(quote, loan, debt, unit) {
                  let out = second(at(reference_inputs, quote))
                  let num = un_list_data(datum_of(out))
                  let den = tail_list(num)
                  let num = un_i_data(head_list(num))
                  let time = un_i_data(head_list(tail_list(den)))
                  let den = un_i_data(head_list(den))
                  if (
                    lookup_value(
                      un_b_data(oracle),
                      un_b_data(oracle_name),
                      un_value_data(second(out)),
                    ) >= 1
                  )
                    |> both(num >= 0)
                    |> both(den >= 1)
                    |> both(time >= 0)
                    |> both(latest(validity) <= time + 600_000) {
                    un_i_data(limit_num) * lookup_value(
                      un_b_data(pledge),
                      un_b_data(pledge_name),
                      un_value_data(second(loan)),
                    ) * num * unit - un_i_data(limit_den) * debt * den
                  } else {
                    fail
                  }
                }
                // A pool that keeps most seals is genuine. It gives or takes one with each loan.
                let moves_seal = fn(change, lent) {
                  let seals = seals(value)
                  ( seals >= 4611686018427387903 )
                    |> both(
                        becomes(
                          insert_value(policy, seal, seals + change, value),
                          lent,
                        ),
                      )
                }
                // A loan ends, and what is owed enters the pool.
                let ends = fn(check) {
                  let loan = second(at(inputs, second(redeemer)))
                  let debt = datum_of(loan)
                  let since = un_i_data(third(debt))
                  let debt = un_i_data(second(debt))
                  // Multiplied by the denominators.
                  let owed = fn(now) {
                    debt * (
                      year * rate_den + ( now - since ) * un_i_data(rate_num)
                    )
                  }
                  check(loan, owed)
                    |> both(seals(un_value_data(second(loan))) == 1)
                    |> both(
                        owed(latest(validity)) <= ( after - before ) * (
                          year * rate_den
                        ),
                      )
                    |> both(moves_seal(1, lent - debt))
                }
                when as_redeemer(redeemer) is {
                  Exchange -> {
                    let shares = lookup_value(policy, un_b_data(id), _)
                    let next_shares = shares(next_value)
                    (
                      ( supply() - next_shares ) * ( lent + before ) <= (
                        supply() - shares(value)
                      ) * ( lent + after )
                    )
                      |> both(lent + after >= 1)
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
                    let loan = at(outputs, third(redeemer))
                    let debt = before - after
                    let start = un_i_data(third(datum_of(loan)))
                    ( margin(second(redeemer), loan, debt, 1) >= 0 )
                      |> both(debt >= 1)
                      |> both(start >= 0)
                      |> both(start <= earliest(validity))
                      |> both(hash_of(loan) == hash)
                      |> both(is_owned(loan))
                      |> both(seals(un_value_data(second(loan))) >= 1)
                      |> both(
                          third(loan) == constr_data(
                            2,
                            [constr_data(0, [id, i_data(debt), i_data(start)])],
                          ),
                        )
                      |> both(vow.as_output(loan).reference_script == none())
                      |> both(moves_seal(-1, lent + debt))
                  }
                  Repay ->
                    ends(
                      fn(loan, _) {
                        approves(
                          withdrawals,
                          signatories,
                          owner_of(loan),
                          third(redeemer),
                        )
                      },
                    )
                  Liquidate ->
                    ends(
                      fn(loan, owed) {
                        margin(
                          third(redeemer),
                          loan,
                          owed(earliest(validity)),
                          year * rate_den,
                        ) < 0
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
  pledge: Data,
  pledge_name: Data,
  oracle: Data,
  oracle_name: Data,
  rate_num: Data,
  rate_den: Int,
  limit_num: Data,
  limit_den: Data,
) {
  else(ctx: Context) {
    lending(
      ctx,
      asset,
      asset_name,
      pledge,
      pledge_name,
      oracle,
      oracle_name,
      rate_num,
      rate_den,
      limit_num,
      limit_den,
    )
  }
}

validator loan(
  asset: Data,
  asset_name: Data,
  pledge: Data,
  pledge_name: Data,
  oracle: Data,
  oracle_name: Data,
  rate_num: Data,
  rate_den: Int,
  limit_num: Data,
  limit_den: Data,
) {
  else(ctx: Context) {
    lending(
      ctx,
      asset,
      asset_name,
      pledge,
      pledge_name,
      oracle,
      oracle_name,
      rate_num,
      rate_den,
      limit_num,
      limit_den,
    )
  }
}
