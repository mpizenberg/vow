use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, latest, none, second, supply, with_value,
}

pub type Redeemer {
  Exercise
  LastExercise
  Lapse
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum of a sold option: id, writer, give (policy, name), strike (policy, name, num, den), until.
validator written {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          ctx,
          fn(own, id, out, slots) {
            let writer = tail_list(slots)
            let give = tail_list(writer)
            let give_name = tail_list(give)
            let num = drop_list(3, give_name)
            let den = tail_list(num)
            let value = un_value_data(second(out))
            ( second(first(out)) == second(head_list(writer)) )
              |> both(un_i_data(head_list(num)) >= 0)
              |> both(un_i_data(head_list(den)) >= 1)
              |> both(un_i_data(head_list(tail_list(den))) >= 0)
              |> both(
                  lookup_value(un_b_data(own), un_b_data(id), value) + lookup_value(
                    un_b_data(head_list(give)),
                    un_b_data(head_list(give_name)),
                    value,
                  ) == supply(),
                )
          },
        )
      Spending -> {
        let ref = first(purpose)
        let datum = second(purpose)
        let Tx { inputs, outputs, mint, withdrawals, validity, signatories, .. }
          = tx
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let own = un_b_data(first(first(first(out))))
        let id = un_list_data(first(datum))
        let writer = tail_list(id)
        let give = tail_list(writer)
        let give_name = tail_list(give)
        let strike = tail_list(give_name)
        let strike_name = tail_list(strike)
        let num = tail_list(strike_name)
        let den = tail_list(num)
        let end = un_i_data(head_list(tail_list(den)))
        let id = un_b_data(head_list(id))
        let held_in = lookup_value(own, id, _)
        let value = un_value_data(second(out))
        let held = held_in(value)
        let burnt = fn(n) { held_in(un_value_data(mint)) + n == 0 }
        let pays = fn(n) {
          let paid = at(outputs, second(redeemer))
          ( first(paid) == head_list(writer) )
            |> both(datum_of(paid) == ref)
            |> both(latest(validity) <= end)
            |> both(
                n * un_i_data(head_list(num)) <= lookup_value(
                  un_b_data(head_list(strike)),
                  un_b_data(head_list(strike_name)),
                  un_value_data(second(paid)),
                ) * un_i_data(head_list(den)),
              )
        }
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Exercise -> {
                  let next = at(outputs, index)
                  let next_held = held_in(un_value_data(second(next)))
                  let n = next_held - held
                  let give = un_b_data(head_list(give))
                  let give_name = un_b_data(head_list(give_name))
                  pays(n)
                    |> both(n >= 1)
                    |> both(
                        next == with_value(
                          out,
                          insert_value(
                            own,
                            id,
                            next_held,
                            insert_value(
                              give,
                              give_name,
                              lookup_value(give, give_name, value) - n,
                              value,
                            ),
                          ),
                        ),
                      )
                }
                LastExercise -> pays(supply() - held) |> both(burnt(supply()))
                Lapse ->
                  approves(
                    withdrawals,
                    signatories,
                    first(head_list(writer)),
                    second(redeemer),
                  )
                    |> both(earliest(validity) >= end)
                    |> both(burnt(held))
                _ -> fail
              },
            )
      }
    }
  }
}

pub type Choice {
  Cancel(Data)
  Buy(Int, Data, Data)
  UnknownChoice
}

fn as_choice(d: Data) -> Choice {
  let read: fn(Data) -> Choice = fn(x: Choice) { x }
  read(d)
}

// Datum of an offer: writer, give (policy, name, amount), menu.
validator listed(written_hash: Data) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let writer = un_list_data(first(datum))
    let writer_address = head_list(writer)
    when as_choice(redeemer) is {
      Cancel(sign) ->
        approves(withdrawals, signatories, first(writer_address), sign)
      Buy(own, term, payment) -> {
        let written = un_b_data(written_hash)
        let give = tail_list(writer)
        let give_name = tail_list(give)
        let amount = tail_list(give_name)
        let premium = un_list_data(
          at(un_list_data(head_list(tail_list(amount))), term),
        )
        let premium_name = tail_list(premium)
        let premium_amount = tail_list(premium_name)
        let strike = tail_list(premium_amount)
        let input = head_list(drop_list(own, inputs))
        let next = head_list(drop_list(own, outputs))
        let paid = at(outputs, payment)
        let id = head_list(un_list_data(datum_of(next)))
        ( first(input) == ref )
          |> both(first(paid) == writer_address)
          |> both(datum_of(paid) == ref)
          |> both(
              latest(validity) <= un_i_data(head_list(drop_list(4, strike))),
            )
          |> both(
              un_i_data(head_list(premium_amount)) <= lookup_value(
                un_b_data(head_list(premium)),
                un_b_data(head_list(premium_name)),
                un_value_data(second(paid)),
              ),
            )
          |> both(
              next == constr_data(
                0,
                [
                  constr_data(
                    0,
                    [constr_data(1, [written_hash]), second(writer_address)],
                  ),
                  value_data(
                    insert_value(
                      written,
                      un_b_data(id),
                      supply() - un_i_data(head_list(amount)),
                      un_value_data(second(second(input))),
                    ),
                  ),
                  constr_data(
                    2,
                    [
                      list_data(
                        cons_list(
                          id,
                          cons_list(
                            writer_address,
                            cons_list(
                              head_list(give),
                              cons_list(head_list(give_name), strike),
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
      }
      _ -> fail
    }
  }
}
