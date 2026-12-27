use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Tx, at, both, datum_of, earliest, first, fourth, latest, none,
  receives, second, third,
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

// Datum: tag, seller, item (policy, name), money (policy, name), bidder, step, until.
validator lot {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, validity, .. } = tx
    let own = first(redeemer)
    let input = at(inputs, own)
    let out = second(input)
    let value = un_value_data(second(out))
    let seller = tail_list(un_list_data(first(datum)))
    let item_name = drop_list(2, seller)
    let policy = tail_list(item_name)
    let name = tail_list(policy)
    let bidder = tail_list(name)
    let step = tail_list(bidder)
    let end = un_i_data(head_list(tail_list(step)))
    let policy_bytes = un_b_data(head_list(policy))
    let name_bytes = un_b_data(head_list(name))
    let money = lookup_value(policy_bytes, name_bytes, value)
    // The money of the lot goes to someone.
    let pays = fn(paid, to) {
      ( first(paid) == to )
        |> both(datum_of(paid) == ref)
        |> both(
            money <= lookup_value(
              policy_bytes,
              name_bytes,
              un_value_data(second(paid)),
            ),
          )
    }
    ( first(input) == ref )
      |> both(
          when as_redeemer(redeemer) is {
            Raise -> {
              let next = at(outputs, second(redeemer))
              let next_money = lookup_value(
                policy_bytes,
                name_bytes,
                un_value_data(second(next)),
              )
              pays(at(outputs, fourth(redeemer)), head_list(bidder))
                |> both(latest(validity) <= end)
                |> both(next_money >= 1)
                |> both(
                    next == constr_data(
                      0,
                      [
                        first(out),
                        value_data(
                          insert_value(policy_bytes, name_bytes, _, value)(
                            next_money,
                          ),
                        ),
                        constr_data(
                          2,
                          [
                            list_data(
                              cons_list(
                                own,
                                cons_list(
                                  head_list(seller),
                                  cons_list(
                                    head_list(tail_list(seller)),
                                    cons_list(
                                      head_list(item_name),
                                      cons_list(
                                        head_list(policy),
                                        cons_list(
                                          head_list(name),
                                          cons_list(
                                            first(at(outputs, third(redeemer))),
                                            step,
                                          ),
                                        ),
                                      ),
                                    ),
                                  ),
                                ),
                              ),
                            ),
                          ],
                        ),
                        none(),
                      ],
                    ),
                  )
                |> both(next_money - money >= un_i_data(head_list(step)))
            }
            Settle -> {
              let from = drop_list(un_i_data(second(redeemer)), outputs)
              pays(head_list(from), head_list(seller))
                |> both(earliest(validity) >= end)
                |> both(
                    receives(
                      at(tail_list(from), third(redeemer)),
                      head_list(bidder),
                      insert_value(policy_bytes, name_bytes, _, value)(0),
                      ref,
                    ),
                  )
            }
            _ -> fail
          },
        )
  }
}
