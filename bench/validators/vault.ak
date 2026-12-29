use aiken/builtin.{
  b_data, constr_data, i_data, insert_value, lookup_value, un_b_data,
  un_value_data,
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

fn policy() -> ByteArray {
  #"64da6530b690d20e42c9e0a699d342593dc33daea95af28d99dc29a5"
}

fn name() -> ByteArray {
  "Gold"
}

fn assets(value) {
  lookup_value(policy(), name(), value)
}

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
  "vGOLD"
}

validator pool {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting_once(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          shares_name(),
          seed(),
          fn(out) {
            let value = un_value_data(second(out))
            let amount = assets(value)
            let held = lookup_value(un_b_data(ref), shares_name(), value)
            ( second(first(out)) == none() )
              |> both(amount >= 1)
              |> both(amount <= held)
              |> both(amount + held == supply())
          },
        )
      Spending -> {
        let own = first(redeemer)
        let input = at(inputs, own)
        let out = second(input)
        let hash = un_b_data(first(first(first(out))))
        let shares = lookup_value(hash, shares_name(), _)
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Trade -> {
                  let next = at(outputs, second(redeemer))
                  let before = un_value_data(second(out))
                  let after = un_value_data(second(next))
                  let shares_before = shares(before)
                  let next_shares = shares(after)
                  let issued = supply() - shares_before
                  let next_issued = supply() - next_shares
                  let next_assets = assets(after)
                  ( next_issued >= 1 )
                    // Only the genuine state keeps most claims.
                    |> both(issued <= shares_before)
                    |> both(next_issued <= next_shares)
                    |> both(
                        next_issued * assets(before) <= next_assets * issued,
                      )
                    |> both(
                        next == with_value(
                          out,
                          insert_value(
                            hash,
                            shares_name(),
                            next_shares,
                            insert_value(policy(), name(), next_assets, before),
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
