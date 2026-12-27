use aiken/builtin.{
  head_list, insert_value, lookup_value, un_b_data, un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, first, none, second,
  supply, with_value,
}

pub type Redeemer {
  Sell(Data, Data, Int, Int)
  Add
  Remove
  Close
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// A trader keeps 997 parts of 1000.
const whole: Int = 1000

const kept: Int = 997

fn a_policy() -> ByteArray {
  #"64da6530b690d20e42c9e0a699d342593dc33daea95af28d99dc29a5"
}

const a_name: ByteArray = "Gold"

fn b_policy() -> ByteArray {
  #"72c439e95f2fc4cd7b3287c2847da2b7a8fb71bb9eddf65ae8a616cd"
}

const b_name: ByteArray = "Usd"

fn a_in(value) {
  lookup_value(a_policy(), a_name, value)
}

fn b_in(value) {
  lookup_value(b_policy(), b_name, value)
}

validator pool {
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
              |> both(a_in(value) >= 1)
              |> both(b_in(value) >= 1)
              |> both(issued >= 1)
              |> both(issued <= held)
          },
        )
      Spending -> {
        let datum = second(purpose)
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let own = un_b_data(first(first(first(out))))
        let id = un_b_data(head_list(un_list_data(first(datum))))
        let held_in = lookup_value(own, id, _)
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Close -> held_in(un_value_data(mint)) + supply() == 0
                _ -> {
                  let next = at(outputs, second(redeemer))
                  let value = un_value_data(second(out))
                  let next_value = un_value_data(second(next))
                  let held = held_in(value)
                  let lp = supply() - held
                  let next_a = a_in(next_value)
                  let next_b = b_in(next_value)
                  let next_held = held_in(next_value)
                  let next_lp = supply() - next_held
                  // The pool stays with what it says it holds.
                  (
                    next == with_value(
                      out,
                      insert_value(
                        a_policy(),
                        a_name,
                        next_a,
                        insert_value(
                          b_policy(),
                          b_name,
                          next_b,
                          insert_value(own, id, next_held, value),
                        ),
                      ),
                    )
                  )
                    // Only the genuine state keeps most claims.
                    |> both(lp <= held)
                    |> both(
                        when as_redeemer(redeemer) is {
                          Sell(_, _, sold_a, sold_b) -> {
                            // What leaves is sold at one price for all, less the fee.
                            let fair = fn(sold, all, other, next_other) {
                              (
                                ( other - next_other ) * ( whole * all ) <= sold * (
                                  kept * other
                                )
                              )
                                |> both(sold >= 0)
                            }
                            let all_a = a_in(value) + sold_a
                            let all_b = b_in(value) + sold_b
                            ( next_lp == lp )
                              |> both(fair(sold_a, all_a, all_b, next_b))
                              |> both(fair(sold_b, all_b, all_a, next_a))
                          }
                          _ ->
                            when as_redeemer(redeemer) is {
                              Add ->
                                ( next_lp > lp ) |> both(next_lp <= next_held)
                              Remove -> ( next_lp < lp ) |> both(next_lp >= 1)
                              _ -> fail
                            }
                              |> both(next_lp * a_in(value) <= next_a * lp)
                              |> both(next_lp * b_in(value) <= next_b * lp)
                        },
                      )
                }
              },
            )
      }
    }
  }
}
