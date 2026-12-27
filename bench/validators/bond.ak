use aiken/builtin.{
  constr_data, drop_list, head_list, i_data, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, earliest,
  first, is_owned, latest, none, owner_of, second, second_int, supply, third,
  with_value,
}

pub type Redeemer {
  Lend
  Draw
  Refund
  LastRefund
  Reclaim
  LastReclaim
  Pay
  Redeem
  LastRedeem
  Close
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

fn first_int(slots) {
  un_i_data(head_list(slots))
}

fn money() -> ByteArray {
  #"72c439e95f2fc4cd7b3287c2847da2b7a8fb71bb9eddf65ae8a616cd"
}

fn money_name() {
  "Usd"
}

fn moneys(value) {
  lookup_value(money(), money_name(), value)
}

// The issuer is the staking part of the address. Datum: id, target, coupon (num, den), until, due,
// funded.
validator issue {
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
          fn(own, id, out, slots, _) {
            let target = tail_list(slots)
            let num = tail_list(target)
            let until_slot = drop_list(2, num)
            let due_slot = tail_list(until_slot)
            let until = first_int(until_slot)
            let den = second_int(num)
            let num = first_int(num)
            let value = un_value_data(second(out))
            let amount = moneys(value)
            let held = lookup_value(un_b_data(own), un_b_data(id), value)
            is_owned(out)
              |> both(amount >= 1)
              |> both(amount <= held)
              |> both(first_int(target) >= 1)
              |> both(num >= 0)
              |> both(num <= den)
              |> both(den >= 1)
              |> both(until >= 0)
              |> both(until <= first_int(due_slot))
              |> both(second_int(due_slot) == 0)
              |> both(amount + held == supply())
          },
        )
      Spending -> {
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(second(purpose)))
        let target_slot = tail_list(id)
        let num_slot = tail_list(target_slot)
        let until_slot = drop_list(2, num_slot)
        let due_slot = tail_list(until_slot)
        let own = un_b_data(first(first(first(out))))
        let name = un_b_data(head_list(id))
        let notes = lookup_value(own, name, _)
        let value = un_value_data(second(out))
        let held = notes(value)
        let issued = supply() - held
        let before = moneys(value)
        let funded = second_int(due_slot)
        let burnt = fn(ok) {
          ( notes(un_value_data(mint)) + supply() == 0 )
            |> both(issued >= 1)
            |> both(ok)
        }
        let repaid = fn(ok) { ok |> both(before == issued) |> burnt }
        // Not enough was lent in time.
        let failed = fn() {
          ( funded == 0 )
            |> both(issued < first_int(target_slot))
            |> both(first_int(until_slot) <= earliest(validity))
        }
        let is_due = fn(state) {
          ( funded == state ) |> both(first_int(due_slot) <= earliest(validity))
        }
        let den = second_int(num_slot)
        // A note and its coupon, times the denominator.
        let worth = fn() { first_int(num_slot) + den }
        ( first(input) == ref )
          // Only the genuine state keeps most claims.
          |> both(issued <= held)
          |> both(
              when as_redeemer(redeemer) is {
                Draw ->
                  approves(
                    withdrawals,
                    signatories,
                    owner_of(out),
                    third(redeemer),
                  )
                    |> both(latest(validity) <= first_int(due_slot))
                    |> both(first_int(until_slot) <= earliest(validity))
                    |> both(funded == 0)
                    |> both(issued >= first_int(target_slot))
                    |> both(
                        at(outputs, second(redeemer)) == constr_data(
                          0,
                          [
                            first(out),
                            value_data(
                              insert_value(money(), money_name(), 0, value),
                            ),
                            constr_data(
                              2,
                              [
                                list_data(
                                  [
                                    head_list(id),
                                    head_list(target_slot),
                                    head_list(num_slot),
                                    head_list(tail_list(num_slot)),
                                    head_list(until_slot),
                                    head_list(due_slot),
                                    i_data(1),
                                  ],
                                ),
                              ],
                            ),
                            none(),
                          ],
                        ),
                      )
                Close ->
                  approves(
                    withdrawals,
                    signatories,
                    owner_of(out),
                    second(redeemer),
                  )
                    |> both(notes(un_value_data(mint)) + supply() == 0)
                    |> both(issued == 0)
                LastRefund -> failed() |> repaid
                LastReclaim -> is_due(0) |> repaid
                LastRedeem ->
                  is_due(1)
                    |> both(before * den == issued * worth())
                    |> burnt
                _ -> {
                  let next = at(outputs, second(redeemer))
                  let next_value = un_value_data(second(next))
                  let after = moneys(next_value)
                  let next_held = notes(next_value)
                  let returned = next_held - held
                  let even = fn(ok) { ok |> both(before - after == returned) }
                  (
                    next == with_value(
                      out,
                      insert_value(
                        money(),
                        money_name(),
                        after,
                        insert_value(own, name, next_held, value),
                      ),
                    )
                  )
                    |> both(
                        when as_redeemer(redeemer) is {
                          Lend ->
                            ( latest(validity) <= first_int(until_slot) )
                              |> both(funded == 0)
                              |> both(returned < 0)
                              |> both(supply() - next_held <= next_held)
                              |> even
                          Redeem ->
                            is_due(1)
                              |> both(returned >= 1)
                              |> both(before * den >= issued * worth())
                              |> both(
                                  ( before - after ) * den <= returned * worth(),
                                )
                          Pay ->
                            ( funded == 1 )
                              |> both(returned == 0)
                              |> both(before < after)
                          Refund ->
                            failed()
                              |> both(returned >= 1)
                              |> even
                          Reclaim ->
                            is_due(0)
                              |> both(returned >= 1)
                              |> even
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
