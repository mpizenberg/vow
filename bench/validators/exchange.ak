use aiken/builtin.{
  head_list, insert_value, lookup_value, un_b_data, un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, first, none, second,
  supply, with_value,
}

pub type Redeemer {
  Sell(Data, Int, Int)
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

validator pool(
  a_policy: ByteArray,
  a_name: ByteArray,
  b_policy: ByteArray,
  b_name: ByteArray,
) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    when as_purpose(purpose) is {
      Minting -> {
        let a_in = lookup_value(a_policy, a_name, _)
        let b_in = lookup_value(b_policy, b_name, _)
        vow.minting(
          ctx,
          fn(own, id, out, _) {
            let value = un_value_data(second(out))
            ( second(first(out)) == none() )
              |> both(a_in(value) >= 1)
              |> both(b_in(value) >= 1)
              |> both(
                  lookup_value(un_b_data(own), un_b_data(id), value) < supply(),
                )
          },
        )
      }
      Spending -> {
        let ref = first(purpose)
        let datum = second(purpose)
        let Tx { inputs, outputs, mint, .. } = tx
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
                  let a_in = lookup_value(a_policy, a_name, _)
                  let b_in = lookup_value(b_policy, b_name, _)
                  let next = at(outputs, index)
                  let value = un_value_data(second(out))
                  let next_value = un_value_data(second(next))
                  let a = a_in(value)
                  let b = b_in(value)
                  let lp = supply() - held_in(value)
                  let next_a = a_in(next_value)
                  let next_b = b_in(next_value)
                  let next_held = held_in(next_value)
                  let next_lp = supply() - next_held
                  let shares = fn(direction) {
                    ( direction * ( next_lp - lp ) >= 1 )
                      |> both(next_lp >= 1)
                      |> both(next_lp * a <= next_a * lp)
                      |> both(next_lp * b <= next_b * lp)
                  }
                  // The pool stays with what it says it holds.
                  (
                    next == with_value(
                      out,
                      insert_value(
                        a_policy,
                        a_name,
                        next_a,
                        insert_value(
                          b_policy,
                          b_name,
                          next_b,
                          insert_value(own, id, next_held, value),
                        ),
                      ),
                    )
                  )
                    |> both(
                        when as_redeemer(redeemer) is {
                          Sell(_, sold_a, sold_b) -> {
                            // What leaves is sold at one price for all, less the fee.
                            let fair = fn(sold, all, other, next_other) {
                              (
                                ( other - next_other ) * ( whole * all ) <= sold * (
                                  kept * other
                                )
                              )
                                |> both(sold >= 0)
                            }
                            let all_a = a + sold_a
                            let all_b = b + sold_b
                            ( next_lp == lp )
                              |> both(fair(sold_a, all_a, all_b, next_b))
                              |> both(fair(sold_b, all_b, all_a, next_a))
                          }
                          Add -> shares(1)
                          Remove -> shares(-1)
                          _ -> fail
                        },
                      )
                }
              },
            )
      }
    }
  }
}
