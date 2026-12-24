use aiken/builtin.{
  constr_data, head_list, i_data, insert_value, list_data, lookup_value,
  tail_list, un_b_data, un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, latest, none, second, supply, with_value,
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
validator sale(
  token: ByteArray,
  token_name: ByteArray,
  money: Data,
  money_name: Data,
) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          ctx,
          fn(own, name, out, slots) {
            let slots = tail_list(tail_list(slots))
            let after = tail_list(slots)
            let tokens = lookup_value(token, token_name, _)
            let value = un_value_data(second(out))
            ( second(first(out)) == none() )
              |> both(tokens(value) >= 1)
              |> both(un_i_data(head_list(slots)) >= 1)
              |> both(un_i_data(head_list(after)) >= 0)
              |> both(un_i_data(head_list(tail_list(after))) == 0)
              |> both(
                  lookup_value(un_b_data(own), un_b_data(name), value) == supply(),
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
        let id = un_list_data(first(datum))
        let owner = tail_list(id)
        let minimum = tail_list(owner)
        let end = tail_list(minimum)
        let own = un_b_data(first(first(first(out))))
        let name = un_b_data(head_list(id))
        let tickets = lookup_value(own, name, _)
        let moneys = lookup_value(un_b_data(money), un_b_data(money_name), _)
        let tokens = lookup_value(token, token_name, _)
        let value = un_value_data(second(out))
        let held = tickets(value)
        let issued = supply() - held
        let ended = fn() { earliest(validity) >= un_i_data(head_list(end)) }
        let paid = fn() { un_i_data(head_list(tail_list(end))) }
        let unpaid = fn() { ended() |> both(paid() == 0) }
        let failed = fn() {
          unpaid() |> both(issued < un_i_data(head_list(minimum)))
        }
        let burnt = fn(ok) {
          ( tickets(un_value_data(mint)) + supply() == 0 ) |> both(ok)
        }
        let with_money = fn(amount) {
          insert_value(un_b_data(money), un_b_data(money_name), amount, value)
        }
        let returned = fn(next_held) { next_held > held }
        // The state stays, holding the tickets it says it holds and what `change` expects of the rest.
        let stays = fn(change, moves) {
          let next = at(outputs, index)
          let next_value = un_value_data(second(next))
          let next_held = tickets(next_value)
          moves(next_held)
            |> both(
                next == with_value(
                  out,
                  insert_value(
                    own,
                    name,
                    next_held,
                    change(next_held, next_value),
                  ),
                ),
              )
        }
        // Tickets and money change places, one for one.
        let swapped = stays(
          fn(next_held, _) { with_money(moneys(value) + held - next_held) },
          _,
        )
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Contribute ->
                  ( latest(validity) <= un_i_data(head_list(end)) )
                    |> both(swapped(fn(next_held) { next_held < held }))
                Finish -> {
                  let pay = at(outputs, second(redeemer))
                  unpaid()
                    |> both(issued >= un_i_data(head_list(minimum)))
                    |> both(first(pay) == head_list(owner))
                    |> both(datum_of(pay) == ref)
                    |> both(moneys(un_value_data(second(pay))) >= issued)
                    |> both(
                        at(outputs, index) == constr_data(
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
                                    head_list(end),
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
                Collect ->
                  ( paid() == 1 )
                    |> both(
                        stays(
                          fn(next_held, next_value) {
                            let next_tokens = tokens(next_value)
                            expect
                              ( supply() - next_held ) * tokens(value) <= issued * next_tokens
                            insert_value(token, token_name, next_tokens, value)
                          },
                          returned,
                        ),
                      )
                LastCollect ->
                  ( paid() == 1 ) |> both(moneys(value) == 0) |> burnt
                Refund ->
                  failed()
                    |> both(swapped(returned))
                Close ->
                  ended()
                    |> both(
                        approves(
                          withdrawals,
                          signatories,
                          first(head_list(owner)),
                          second(redeemer),
                        ),
                      )
                    |> both(issued == 0)
                    |> burnt
                _ -> fail
              },
            )
      }
    }
  }
}
