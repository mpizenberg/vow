use aiken/builtin.{
  constr_data, head_list, i_data, insert_value, list_data, lookup_value,
  tail_list, un_b_data, un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, latest, none, second, second_int, supply, third, with_value,
}

pub type Redeemer {
  Contribute
  Finish
  Collect
  LastCollect
  Refund
  Close
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: id, owner, minimum, until, paid.
fn token() -> ByteArray {
  #"74168c0137ca39e15991b9e7fa49635b69629dbe01831c59faef64c0"
}

fn token_name() -> ByteArray {
  "Moon"
}

fn money() -> ByteArray {
  #"72c439e95f2fc4cd7b3287c2847da2b7a8fb71bb9eddf65ae8a616cd"
}

fn money_name() -> ByteArray {
  "Usd"
}

fn tokens(value) {
  lookup_value(token(), token_name(), value)
}

validator sale {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, withdrawals, validity, signatories, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          fn(own, name, out, slots, hints) {
            let owner = tail_list(slots)
            let slots = tail_list(owner)
            let value = un_value_data(second(out))
            ( second(first(out)) == none() )
              |> both(
                  head_list(owner) == first(at(outputs, head_list(hints()))),
                )
              |> both(tokens(value) >= 1)
              |> both(un_i_data(head_list(slots)) >= 1)
              |> both(second_int(slots) >= 0)
              |> both(second_int(tail_list(slots)) == 0)
              |> both(
                  lookup_value(un_b_data(own), un_b_data(name), value) == supply(),
                )
          },
        )
      Spending -> {
        let datum = second(purpose)
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let owner = tail_list(id)
        let minimum = tail_list(owner)
        let own = un_b_data(first(first(first(out))))
        let name = un_b_data(head_list(id))
        let tickets = lookup_value(own, name, _)
        let moneys = lookup_value(money(), money_name(), _)
        let value = un_value_data(second(out))
        let held = tickets(value)
        let issued = supply() - held
        let paid = fn() { second_int(tail_list(minimum)) }
        let until = second_int(minimum)
        let ended = fn(ok) { ( earliest(validity) >= until ) |> both(ok) }
        let burnt = fn(ok) {
          ( tickets(un_value_data(mint)) + supply() == 0 ) |> both(ok)
        }
        let with_money = insert_value(money(), money_name(), _, value)
        ( first(input) == ref )
          // Only the genuine state keeps most claims.
          |> both(issued <= held)
          |> both(
              when as_redeemer(redeemer) is {
                LastCollect ->
                  // Without money for the tickets, the sale is paid.
                  ( issued >= 1 ) |> both(moneys(value) == 0) |> burnt
                Finish -> {
                  let pay = at(outputs, third(redeemer))
                  ended(paid() == 0)
                    |> both(issued >= un_i_data(head_list(minimum)))
                    |> both(first(pay) == head_list(owner))
                    |> both(datum_of(pay) == ref)
                    |> both(moneys(un_value_data(second(pay))) >= issued)
                    |> both(
                        at(outputs, second(redeemer)) == constr_data(
                          0,
                          [
                            first(out),
                            value_data(with_money(moneys(value) - issued)),
                            constr_data(
                              2,
                              [
                                list_data(
                                  [
                                    head_list(id),
                                    head_list(owner),
                                    head_list(minimum),
                                    i_data(until),
                                    i_data(1),
                                  ],
                                ),
                              ],
                            ),
                            none(),
                          ],
                        ),
                      )
                }
                Close ->
                  ( issued == 0 )
                    |> ended
                    |> both(
                        approves(
                          withdrawals,
                          signatories,
                          first(head_list(owner)),
                          second(redeemer),
                        ),
                      )
                    |> burnt
                _ -> {
                  let next = at(outputs, second(redeemer))
                  let next_value = un_value_data(second(next))
                  let next_held = tickets(next_value)
                  // Tickets and money change places, one for one.
                  let swapped = fn(ok) {
                    if ok {
                      with_money(moneys(value) + held - next_held)
                    } else {
                      fail
                    }
                  }
                  next == with_value(
                    out,
                    insert_value(
                      own,
                      name,
                      next_held,
                      when as_redeemer(redeemer) is {
                        Contribute ->
                          swapped(
                            ( latest(validity) <= until )
                              |> both(next_held < held)
                              |> both(supply() - next_held <= next_held),
                          )
                        Refund ->
                          swapped(
                            ended(paid() == 0)
                              |> both(issued < un_i_data(head_list(minimum)))
                              |> both(next_held > held),
                          )
                        Collect ->
                          if ( paid() == 1 )
                            |> both(next_held > held)
                            |> both(
                                ( supply() - next_held ) * tokens(value) <= issued * tokens(
                                  next_value,
                                ),
                              ) {
                            insert_value(
                              token(),
                              token_name(),
                              tokens(next_value),
                              value,
                            )
                          } else {
                            fail
                          }
                        _ -> fail
                      },
                    ),
                  )
                }
              },
            )
      }
    }
  }
}
