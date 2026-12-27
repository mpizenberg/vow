use aiken/builtin.{
  head_list, insert_value, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, earliest, first, latest,
  receives, second, second_int, supply, with_value,
}

pub type Redeemer {
  Contribute
  Withdraw
  Refund
  LastRefund
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: id, owner, goal, until.

fn money_in() {
  lookup_value("", "", _)
}

validator campaign {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, validity, .. } = tx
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
            let owner = tail_list(slots)
            let value = un_value_data(second(out))
            let amount = money_in()(value)
            let held = lookup_value(un_b_data(own), un_b_data(id), value)
            ( second(first(out)) == second(head_list(owner)) )
              |> both(
                  head_list(owner) == first(at(outputs, head_list(hints()))),
                )
              |> both(amount >= 1)
              |> both(amount <= held)
              |> both(second_int(owner) >= 1)
              |> both(second_int(tail_list(owner)) >= 0)
              |> both(amount + held == supply())
          },
        )
      Spending -> {
        let datum = second(purpose)
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let goal = tail_list(tail_list(id))
        let until = second_int(goal)
        let own = un_b_data(first(first(first(out))))
        let name = un_b_data(head_list(id))
        let value = un_value_data(second(out))
        let held = lookup_value(own, name, value)
        let issued = supply() - held
        let burnt = fn(n) {
          lookup_value(own, name, un_value_data(mint)) + n == 0
        }
        let goal = un_i_data(head_list(goal))
        let ended = fn(ok) { ( earliest(validity) >= until ) |> both(ok) }
        ( first(input) == ref )
          // Only the genuine state keeps most claims.
          |> both(issued <= held)
          |> both(
              when as_redeemer(redeemer) is {
                Withdraw ->
                  receives(
                    at(outputs, second(redeemer)),
                    head_list(tail_list(id)),
                    insert_value(own, name, 0, value),
                    ref,
                  )
                    |> ended
                    |> both(issued >= goal)
                    |> both(burnt(held))
                LastRefund ->
                  ended(issued < goal)
                    |> both(burnt(supply()))
                _ -> {
                  let next = at(outputs, second(redeemer))
                  let after = money_in()(un_value_data(second(next)))
                  let n = after - money_in()(value)
                  // Money and pledges change places, one for one.
                  (
                    next == with_value(
                      out,
                      insert_value(
                        "",
                        "",
                        after,
                        insert_value(own, name, held - n, value),
                      ),
                    )
                  )
                    |> both(
                        when as_redeemer(redeemer) is {
                          Contribute ->
                            ( n >= 1 )
                              |> both(issued + n <= held - n)
                              |> both(latest(validity) <= until)
                          Refund ->
                            ended(issued < goal)
                              |> both(n < 0)
                              |> both(issued + n >= 1)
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
