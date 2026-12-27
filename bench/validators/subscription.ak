use aiken/builtin.{
  cons_list, constr_data, head_list, i_data, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Tx, approves, at, both, datum_of, earliest, first, none, second,
  third,
}

pub type Redeemer {
  Fund
  Collect
  Cancel
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: tag, subscriber, service, price (policy, name, amount), period, next.
validator plan {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let subscriber = tail_list(un_list_data(first(second(purpose))))
    let policy = tail_list(tail_list(subscriber))
    let name = tail_list(policy)
    let amount = tail_list(name)
    when as_redeemer(redeemer) is {
      Cancel ->
        approves(
          withdrawals,
          signatories,
          first(head_list(subscriber)),
          first(redeemer),
        )
      _ -> {
        let ref = first(purpose)
        let own = first(redeemer)
        let input = at(inputs, own)
        let next = at(outputs, second(redeemer))
        let out = second(input)
        let policy_bytes = un_b_data(head_list(policy))
        let name_bytes = un_b_data(head_list(name))
        let held = lookup_value(policy_bytes, name_bytes, _)
        let value = un_value_data(second(out))
        let before = held(value)
        // The plan stays, with another amount and datum.
        let becomes = fn(left, slots) {
          next == constr_data(
            0,
            [
              first(out),
              value_data(insert_value(policy_bytes, name_bytes, left, value)),
              constr_data(2, [list_data(cons_list(own, slots))]),
              none(),
            ],
          )
        }
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Collect -> {
                  let service = head_list(tail_list(subscriber))
                  let paid = at(outputs, third(redeemer))
                  let price = un_i_data(head_list(amount))
                  let period = tail_list(amount)
                  let time = un_i_data(head_list(tail_list(period)))
                  ( time <= earliest(validity) )
                    |> both(first(paid) == service)
                    |> both(datum_of(paid) == ref)
                    |> both(price <= held(un_value_data(second(paid))))
                    |> both(price <= before)
                    |> both(
                        becomes(
                          before - price,
                          [
                            head_list(subscriber),
                            service,
                            head_list(policy),
                            head_list(name),
                            head_list(amount),
                            head_list(period),
                            i_data(time + un_i_data(head_list(period))),
                          ],
                        ),
                      )
                }
                Fund -> {
                  let after = held(un_value_data(second(next)))
                  ( before < after ) |> both(becomes(after, subscriber))
                }
                _ -> fail
              },
            )
      }
    }
  }
}
