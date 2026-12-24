use aiken/builtin.{
  head_list, insert_value, lookup_value, un_b_data, un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, first, none, second,
  supply, with_value,
}

pub type Redeemer {
  Trade
  Close
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

validator pool(policy: ByteArray, name: ByteArray) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          ctx,
          fn(own, id, out, _) {
            let value = un_value_data(second(out))
            let amount = lookup_value(policy, name, value)
            ( second(first(out)) == none() )
              |> both(amount >= 1)
              |> both(
                  amount + lookup_value(un_b_data(own), un_b_data(id), value) == supply(),
                )
          },
        )
      Spending -> {
        let ref = first(purpose)
        let datum = second(purpose)
        let Tx { inputs, outputs, mint, .. } = tx
        let own = first(redeemer)
        let input = at(inputs, own)
        let out = second(input)
        let hash = un_b_data(first(first(first(out))))
        let id = un_b_data(head_list(un_list_data(first(datum))))
        let shares = lookup_value(hash, id, _)
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Trade -> {
                  let next = at(outputs, own)
                  let before = un_value_data(second(out))
                  let after = un_value_data(second(next))
                  let issued = fn(held) { supply() - held }
                  let next_shares = shares(after)
                  let next_issued = issued(next_shares)
                  let next_assets = lookup_value(policy, name, after)
                  ( next_assets >= 1 )
                    |> both(
                        next_issued * lookup_value(policy, name, before) <= next_assets * issued(
                          shares(before),
                        ),
                      )
                    |> both(
                        next == with_value(
                          out,
                          insert_value(
                            hash,
                            id,
                            next_shares,
                            insert_value(policy, name, next_assets, before),
                          ),
                        ),
                      )
                }
                Close -> shares(un_value_data(mint)) + supply() == 0
                _ -> fail
              },
            )
      }
    }
  }
}
