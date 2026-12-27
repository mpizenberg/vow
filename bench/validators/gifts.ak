use aiken/builtin.{
  head_list, insert_value, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, second, supply, third, with_value,
}

pub type Redeemer {
  Spend
  LastSpend
  Reclaim
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: id, shop, asset (policy, name), until.
validator card {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, withdrawals, validity, signatories, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          fn(own, id, out, slots, hints) {
            let shop = tail_list(slots)
            let policy = tail_list(shop)
            let value = un_value_data(second(out))
            let amount = lookup_value(
              un_b_data(head_list(policy)),
              un_b_data(head_list(tail_list(policy))),
              value,
            )
            let held = lookup_value(un_b_data(own), un_b_data(id), value)
            ( second(first(out)) == second(head_list(shop)) )
              |> both(amount <= held)
              |> both(head_list(shop) == first(at(outputs, head_list(hints()))))
              |> both(amount >= 1)
              |> both(un_i_data(head_list(tail_list(tail_list(policy)))) >= 0)
              |> both(amount + held == supply())
          },
        )
      Spending -> {
        let datum = second(purpose)
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let shop = tail_list(id)
        let policy = tail_list(shop)
        let own = un_b_data(first(first(first(out))))
        let id = un_b_data(head_list(id))
        let policy_bytes = un_b_data(head_list(policy))
        let name_bytes = un_b_data(head_list(tail_list(policy)))
        let credits = lookup_value(own, id, _)
        let assets = lookup_value(policy_bytes, name_bytes, _)
        let value = un_value_data(second(out))
        let held = credits(value)
        let burnt = fn(n) { credits(un_value_data(mint)) + n == 0 }
        let pays = fn(position, n) {
          let paid = at(outputs, position)
          ( first(paid) == head_list(shop) )
            |> both(datum_of(paid) == ref)
            |> both(n >= 1)
            |> both(n <= assets(un_value_data(second(paid))))
        }
        let issued = supply() - held
        ( first(input) == ref )
          // Only the genuine state keeps most claims.
          |> both(issued <= held)
          |> both(
              when as_redeemer(redeemer) is {
                Spend -> {
                  let next = at(outputs, second(redeemer))
                  let next_held = credits(un_value_data(second(next)))
                  let n = next_held - held
                  pays(third(redeemer), n)
                    |> both(
                        next == with_value(
                          out,
                          insert_value(
                            policy_bytes,
                            name_bytes,
                            assets(value) - n,
                            insert_value(own, id, next_held, value),
                          ),
                        ),
                      )
                }
                LastSpend ->
                  pays(second(redeemer), issued)
                    |> both(assets(value) == issued)
                    |> both(burnt(supply()))
                Reclaim ->
                  approves(
                    withdrawals,
                    signatories,
                    first(head_list(shop)),
                    second(redeemer),
                  )
                    |> both(
                        earliest(validity) >= un_i_data(
                          head_list(tail_list(tail_list(policy))),
                        ),
                      )
                    |> both(burnt(held))
                _ -> fail
              },
            )
      }
    }
  }
}
