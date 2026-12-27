use aiken/builtin.{
  head_list, insert_value, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data,
}
use vow.{
  Context, Tx, at, both, datum_of, earliest, first, latest, receives, retagged,
  second, second_int, third,
}

pub type Redeemer {
  Add
  Award
  Expire
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: tag, sponsor, judge (policy, name), until, grace.
validator prize {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, reference_inputs, outputs, validity, .. } = tx
    let ref = first(purpose)
    let sponsor = tail_list(un_list_data(first(second(purpose))))
    let judge = tail_list(sponsor)
    let until_slot = tail_list(tail_list(judge))
    let end = fn() { un_i_data(head_list(until_slot)) + second_int(until_slot) }
    let index = first(redeemer)
    let input = at(inputs, index)
    let out = second(input)
    let value = un_value_data(second(out))
    let rest = fn(position, to) {
      receives(at(outputs, position), to, value, ref)
    }
    ( first(input) == ref )
      |> both(
          when as_redeemer(redeemer) is {
            Add -> {
              let next = at(outputs, second(redeemer))
              let after = lookup_value("", "", un_value_data(second(next)))
              ( latest(validity) <= un_i_data(head_list(until_slot)) )
                |> both(lookup_value("", "", value) < after)
                |> both(
                    next == retagged(
                      out,
                      index,
                      insert_value("", "", after, value),
                    ),
                  )
            }
            Award -> {
              let verdict = second(at(reference_inputs, second(redeemer)))
              let winner = un_list_data(datum_of(verdict))
              let time = second_int(winner)
              (
                lookup_value(
                  un_b_data(head_list(judge)),
                  un_b_data(head_list(tail_list(judge))),
                  un_value_data(second(verdict)),
                ) >= 1
              )
                |> both(time >= 0)
                |> both(time <= end())
                |> both(rest(third(redeemer), head_list(winner)))
            }
            Expire ->
              ( end() <= earliest(validity) )
                |> both(rest(second(redeemer), head_list(sponsor)))
            _ -> fail
          },
        )
  }
}
