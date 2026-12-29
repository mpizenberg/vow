use aiken/builtin.{
  head_list, insert_value, lookup_value, un_b_data, un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, first, none, second,
  supply, with_value,
}

pub type Redeemer {
  Use(Data, Data, Int, Int)
  Close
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
                Use(_, position, sold_a, sold_b) -> {
                  let next = at(outputs, position)
                  let value = un_value_data(second(out))
                  let next_value = un_value_data(second(next))
                  let held = held_in(value)
                  let lp = supply() - held
                  let next_a = a_in(next_value)
                  let next_b = b_in(next_value)
                  let next_held = held_in(next_value)
                  let next_lp = supply() - next_held
                  // All that is on the table once liquidity has moved, times `lp`.
                  let brought_a = sold_a * lp
                  let brought_b = sold_b * lp
                  let all_a = a_in(value) * next_lp + brought_a
                  let all_b = b_in(value) * next_lp + brought_b
                  // What leaves is sold at one price for all, less the fee.
                  let fair = fn(all, next_amount, other, sold) {
                    (
                      ( all - next_amount * lp ) * ( whole * other ) <= sold * (
                        kept * all
                      )
                    )
                      |> both(sold >= 0)
                  }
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
                    |> both(next_lp >= 1)
                    |> both(next_lp <= next_held)
                    |> both(fair(all_a, next_a, all_b, brought_b))
                    |> both(fair(all_b, next_b, all_a, brought_a))
                }
              },
            )
      }
    }
  }
}
