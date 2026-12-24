use aiken/builtin.{
  constr_data, head_list, insert_value, lookup_value, tail_list, un_b_data,
  un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, as_purpose, at, both, earliest, first, latest,
  none, second, supply, with_value,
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
validator campaign(money: ByteArray, money_name: ByteArray) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          ctx,
          fn(own, id, out, slots) {
            let owner = tail_list(slots)
            let goal = tail_list(owner)
            let value = un_value_data(second(out))
            let amount = lookup_value(money, money_name, value)
            ( second(first(out)) == second(head_list(owner)) )
              |> both(amount >= 1)
              |> both(un_i_data(head_list(goal)) >= 1)
              |> both(un_i_data(head_list(tail_list(goal))) >= 0)
              |> both(
                  amount + lookup_value(un_b_data(own), un_b_data(id), value) == supply(),
                )
          },
        )
      Spending -> {
        let ref = first(purpose)
        let datum = second(purpose)
        let Tx { inputs, outputs, mint, validity, .. } = tx
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let owner = tail_list(id)
        let goal = tail_list(owner)
        let until = un_i_data(head_list(tail_list(goal)))
        let own = un_b_data(first(first(first(out))))
        let name = un_b_data(head_list(id))
        let pledges = lookup_value(own, name, _)
        let moneys = lookup_value(money, money_name, _)
        let value = un_value_data(second(out))
        let held = pledges(value)
        let issued = supply() - held
        let burnt = fn(n) { pledges(un_value_data(mint)) + n == 0 }
        let goal = un_i_data(head_list(goal))
        let ended = fn(ok) { ( earliest(validity) >= until ) |> both(ok) }
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Withdraw ->
                  (
                    at(outputs, second(redeemer)) == constr_data(
                      0,
                      [
                        head_list(owner),
                        value_data(insert_value(own, name, 0, value)),
                        constr_data(2, [ref]),
                        none(),
                      ],
                    )
                  )
                    |> ended
                    |> both(issued >= goal)
                    |> both(burnt(held))
                LastRefund ->
                  ended(issued < goal)
                    |> both(moneys(value) == issued)
                    |> both(burnt(supply()))
                _ -> {
                  let next = at(outputs, index)
                  let after = moneys(un_value_data(second(next)))
                  let n = after - moneys(value)
                  // Money and pledges change places, one for one.
                  (
                    next == with_value(
                      out,
                      insert_value(
                        money,
                        money_name,
                        after,
                        insert_value(own, name, held - n, value),
                      ),
                    )
                  )
                    |> both(
                        when as_redeemer(redeemer) is {
                          Contribute ->
                            ( n >= 1 ) |> both(latest(validity) <= until)
                          Refund -> ended(issued < goal) |> both(n < 0)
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
