use aiken/builtin.{
  head_list, insert_value, lookup_value, un_b_data, un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, first, none, second,
  supply, with_value,
}

pub type Redeemer {
  Exchange
  Close
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

fn gold() -> ByteArray {
  #"64da6530b690d20e42c9e0a699d342593dc33daea95af28d99dc29a5"
}

fn gold_name() {
  "Gold"
}

fn stock() -> ByteArray {
  #"4656da692debd6dec08a4cd21d5165ac333aac6e6478fce4c147cc59"
}

fn stock_name() {
  "Tesla"
}

fn gold_in(value) {
  lookup_value(gold(), gold_name(), value)
}

fn stock_in(value) {
  lookup_value(stock(), stock_name(), value)
}

validator basket {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          fn(own, id, out, _, _) {
            let value = un_value_data(second(out))
            let held = lookup_value(un_b_data(own), un_b_data(id), value)
            let issued = supply() - held
            ( second(first(out)) == none() )
              |> both(gold_in(value) >= 1)
              |> both(stock_in(value) >= 1)
              |> both(issued >= 1)
              |> both(issued <= held)
          },
        )
      Spending -> {
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let own = un_b_data(first(first(first(out))))
        let id = un_b_data(head_list(un_list_data(first(second(purpose)))))
        let held_in = lookup_value(own, id, _)
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Exchange -> {
                  let next = at(outputs, second(redeemer))
                  let value = un_value_data(second(out))
                  let next_value = un_value_data(second(next))
                  let held = held_in(value)
                  let units = supply() - held
                  let next_held = held_in(next_value)
                  let next_units = supply() - next_held
                  let next_gold = gold_in(next_value)
                  let next_stock = stock_in(next_value)
                  // No unit is worth less than before.
                  ( next_units >= 1 )
                    // Only the genuine state keeps most claims.
                    |> both(units <= held)
                    |> both(next_units <= next_held)
                    |> both(next_units * gold_in(value) <= next_gold * units)
                    |> both(next_units * stock_in(value) <= next_stock * units)
                    |> both(
                        next == with_value(
                          out,
                          insert_value(
                            gold(),
                            gold_name(),
                            next_gold,
                            insert_value(
                              stock(),
                              stock_name(),
                              next_stock,
                              insert_value(own, id, next_held, value),
                            ),
                          ),
                        ),
                      )
                }
                Close -> held_in(un_value_data(mint)) + supply() == 0
                _ -> fail
              },
            )
      }
    }
  }
}
