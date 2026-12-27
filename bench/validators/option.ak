use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, is_short, latest, none, second, second_int, supply, third,
  with_value,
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

// The most claims that an option can hand out when it is sold.
fn most() {
  4611686018427387903
}

// Datum of a sold option: id, writer, give (policy, name), strike (policy, name, num, den), until.

validator written {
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
          fn(own, id, out, slots, hints) {
            let writer = tail_list(slots)
            let give = tail_list(writer)
            let give_name = tail_list(give)
            let strike_name = tail_list(tail_list(give_name))
            let num = tail_list(strike_name)
            let value = un_value_data(second(out))
            let given = lookup_value(
              un_b_data(head_list(give)),
              un_b_data(head_list(give_name)),
              value,
            )
            ( second(first(out)) == second(head_list(writer)) )
              |> both(
                  head_list(writer) == first(at(outputs, head_list(hints()))),
                )
              |> both(is_short(tail_list(give_name)))
              |> both(is_short(strike_name))
              |> both(is_short(give))
              |> both(is_short(give_name))
              |> both(given <= most())
              // The name of a claim is a hash that no other token has.
              |> both(head_list(give_name) != id)
              |> both(un_i_data(head_list(num)) >= 0)
              |> both(second_int(num) >= 1)
              |> both(latest(validity) <= second_int(tail_list(num)))
              |> both(
                  lookup_value(un_b_data(own), un_b_data(id), value) + given == supply(),
                )
          },
        )
      Spending -> {
        let datum = second(purpose)
        let input = at(inputs, first(redeemer))
        let out = second(input)
        let own = un_b_data(first(first(first(out))))
        let id = un_list_data(first(datum))
        let writer = tail_list(id)
        let give_name = tail_list(tail_list(writer))
        let strike_name = tail_list(tail_list(give_name))
        let num = tail_list(strike_name)
        let end = second_int(tail_list(num))
        let id = un_b_data(head_list(id))
        let held_in = lookup_value(own, id, _)
        let value = un_value_data(second(out))
        let held = held_in(value)
        let issued = supply() - held
        let burnt = fn(n) { held_in(un_value_data(mint)) + n == 0 }
        let pays = fn(position, n) {
          let paid = at(outputs, position)
          ( first(paid) == head_list(writer) )
            |> both(n >= 1)
            |> both(datum_of(paid) == ref)
            |> both(latest(validity) <= end)
            |> both(
                n * un_i_data(head_list(num)) <= lookup_value(
                  un_b_data(head_list(tail_list(give_name))),
                  un_b_data(head_list(strike_name)),
                  un_value_data(second(paid)),
                ) * second_int(num),
              )
        }
        ( first(input) == ref )
          // Only the genuine state keeps most claims.
          |> both(issued <= held)
          |> both(
              when as_redeemer(redeemer) is {
                Exercise -> {
                  let next = at(outputs, second(redeemer))
                  let next_held = held_in(un_value_data(second(next)))
                  let n = next_held - held
                  let give = un_b_data(head_list(tail_list(writer)))
                  let give_name = un_b_data(head_list(give_name))
                  pays(third(redeemer), n)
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
                LastExercise ->
                  pays(second(redeemer), issued) |> both(burnt(supply()))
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
  Buy(Data, Data, Data, Data)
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
      Buy(own, next, term, payment) -> {
        let written = un_b_data(written_hash)
        let give_name = tail_list(tail_list(writer))
        let premium = un_list_data(
          head_list(
            drop_list(
              un_i_data(term),
              un_list_data(head_list(tail_list(tail_list(give_name)))),
            ),
          ),
        )
        let premium_name = tail_list(premium)
        let premium_amount = tail_list(premium_name)
        let strike = tail_list(premium_amount)
        let amount = second_int(give_name)
        let input = at(inputs, own)
        let next = at(outputs, next)
        let paid = at(outputs, payment)
        let id = head_list(un_list_data(datum_of(next)))
        ( first(input) == ref )
          |> both(un_b_data(id) == vow.id_from(ref))
          |> both(amount <= most())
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
                      supply() - amount,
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
                              head_list(tail_list(writer)),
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
      Cancel(sign) ->
        approves(withdrawals, signatories, first(writer_address), sign)
      _ -> fail
    }
  }
}
