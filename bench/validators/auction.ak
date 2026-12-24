use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Tx, at, both, datum_of, earliest, first, latest, none, second, third,
}

pub type Redeemer {
  Raise
  Settle
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: seller, item (policy, name), money (policy, name), bidder, step, until.
validator lot {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, validity, .. } = tx
    let own = un_i_data(first(redeemer))
    let input = head_list(drop_list(own, inputs))
    let out = second(input)
    let value = un_value_data(second(out))
    let seller = un_list_data(first(datum))
    let item = tail_list(seller)
    let item_name = tail_list(item)
    let policy = tail_list(item_name)
    let name = tail_list(policy)
    let bidder = tail_list(name)
    let step = tail_list(bidder)
    let end = un_i_data(head_list(tail_list(step)))
    let policy_bytes = un_b_data(head_list(policy))
    let name_bytes = un_b_data(head_list(name))
    let amount_in = lookup_value(policy_bytes, name_bytes, _)
    let money = amount_in(value)
    let paid = at(outputs, second(redeemer))
    // What is left of the lot goes to someone, whole.
    let holds = fn(out, to, amount, datum) {
      out == constr_data(
        0,
        [
          to,
          value_data(insert_value(policy_bytes, name_bytes, amount, value)),
          constr_data(2, [datum]),
          none(),
        ],
      )
    }
    ( first(input) == ref )
      |> both(datum_of(paid) == ref)
      |> both(money <= amount_in(un_value_data(second(paid))))
      |> both(
          when as_redeemer(redeemer) is {
            Raise -> {
              let next = head_list(drop_list(own, outputs))
              let next_money = amount_in(un_value_data(second(next)))
              ( first(paid) == head_list(bidder) )
                |> both(latest(validity) <= end)
                |> both(next_money >= 1)
                |> both(next_money - money >= un_i_data(head_list(step)))
                |> both(
                    holds(
                      next,
                      first(out),
                      next_money,
                      list_data(
                        cons_list(
                          head_list(seller),
                          cons_list(
                            head_list(item),
                            cons_list(
                              head_list(item_name),
                              cons_list(
                                head_list(policy),
                                cons_list(
                                  head_list(name),
                                  cons_list(
                                    head_list(
                                      drop_list(5, un_list_data(datum_of(next))),
                                    ),
                                    step,
                                  ),
                                ),
                              ),
                            ),
                          ),
                        ),
                      ),
                    ),
                  )
            }
            Settle ->
              ( first(paid) == head_list(seller) )
                |> both(earliest(validity) >= end)
                |> both(
                    holds(
                      head_list(drop_list(un_i_data(third(redeemer)), outputs)),
                      head_list(bidder),
                      0,
                      ref,
                    ),
                  )
            _ -> fail
          },
        )
  }
}
