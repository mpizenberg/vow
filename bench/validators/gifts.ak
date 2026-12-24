use aiken/builtin.{
  head_list, insert_value, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, second, supply, with_value,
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
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          ctx,
          fn(own, id, out, slots) {
            let shop = tail_list(slots)
            let policy = tail_list(shop)
            let name = tail_list(policy)
            let value = un_value_data(second(out))
            let amount = lookup_value(
              un_b_data(head_list(policy)),
              un_b_data(head_list(name)),
              value,
            )
            ( second(first(out)) == second(head_list(shop)) )
              |> both(amount >= 1)
              |> both(un_i_data(head_list(tail_list(name))) >= 0)
              |> both(
                  amount + lookup_value(un_b_data(own), un_b_data(id), value) == supply(),
                )
          },
        )
      Spending -> {
        let ref = first(purpose)
        let datum = second(purpose)
        let Tx { inputs, outputs, mint, withdrawals, validity, signatories, .. }
          = tx
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let shop = tail_list(id)
        let policy = tail_list(shop)
        let name = tail_list(policy)
        let own = un_b_data(first(first(first(out))))
        let id = un_b_data(head_list(id))
        let policy_bytes = un_b_data(head_list(policy))
        let name_bytes = un_b_data(head_list(name))
        let credits = lookup_value(own, id, _)
        let assets = lookup_value(policy_bytes, name_bytes, _)
        let value = un_value_data(second(out))
        let held = credits(value)
        let burnt = fn(n) { credits(un_value_data(mint)) + n == 0 }
        let pays = fn(n) {
          let paid = at(outputs, second(redeemer))
          ( first(paid) == head_list(shop) )
            |> both(datum_of(paid) == ref)
            |> both(n <= assets(un_value_data(second(paid))))
        }
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Spend -> {
                  let next = at(outputs, index)
                  let next_held = credits(un_value_data(second(next)))
                  let n = next_held - held
                  pays(n)
                    |> both(n >= 1)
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
                LastSpend -> {
                  let issued = supply() - held
                  pays(issued)
                    |> both(assets(value) == issued)
                    |> both(burnt(supply()))
                }
                Reclaim ->
                  approves(
                    withdrawals,
                    signatories,
                    first(head_list(shop)),
                    second(redeemer),
                  )
                    |> both(
                        earliest(validity) >= un_i_data(
                          head_list(tail_list(name)),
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
