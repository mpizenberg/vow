use aiken/builtin.{
  b_data, cons_list, constr_data, drop_list, head_list, i_data, insert_value,
  list_data, lookup_value, tail_list, un_b_data, un_constr_data, un_i_data,
  un_list_data, un_value_data, value_data,
}
use vow.{approves, at, earliest, field, fields, latest, supply, tag}

// Stands for the hash of the validator `written`.
const written_hash: ByteArray =
  #"65e87b2b6932c7e27880c3bf96073d81c9393d2bd73d14fe70288297"

// Datum of a sold option: id, writer, give (policy, name), strike (policy, name, num, den), until.
validator written {
  mint(plan: Data, own: ByteArray, tx: Data) {
    vow.minting(
      plan,
      own,
      tx,
      fn(id, out, slots) {
        expect [name, writer, policy, asset, _, _, num, den, until] = slots
        let value = un_value_data(head_list(tail_list(out)))
        and {
          un_b_data(name) == id,
          head_list(tail_list(fields(head_list(out)))) == head_list(
            tail_list(fields(writer)),
          ),
          un_i_data(num) >= 0,
          un_i_data(den) >= 1,
          un_i_data(until) >= 0,
          lookup_value(own, id, value) + lookup_value(
            un_b_data(policy),
            un_b_data(asset),
            value,
          ) == supply,
        }
      },
    )
  }

  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    let slots = un_list_data(datum)
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let after_id = tail_list(slots)
    let writer = head_list(after_id)
    let position = un_i_data(head_list(redeemer.2nd))
    let input = fields(
      head_list(drop_list(position, un_list_data(head_list(info)))),
    )
    let out = fields(head_list(tail_list(input)))
    let address = head_list(out)
    let own = un_b_data(head_list(fields(head_list(fields(address)))))
    let id = un_b_data(head_list(slots))
    let after_value = tail_list(out)
    let value = un_value_data(head_list(after_value))
    let held = lookup_value(own, id, value)
    let info2 = tail_list(tail_list(info))
    if redeemer.1st == 2 {
      and {
        head_list(input) == ref,
        approves(
          info,
          head_list(fields(writer)),
          head_list(tail_list(redeemer.2nd)),
        ),
        earliest(info) >= un_i_data(head_list(drop_list(8, slots))),
        lookup_value(
          own,
          id,
          un_value_data(head_list(tail_list(tail_list(info2)))),
        ) == -held,
      }
    } else {
      expect  
          [give_policy, give_name, strike_policy, strike_name, num, den, until]
        = tail_list(after_id)
      let outputs = un_list_data(head_list(info2))
      let paid = fields(at(outputs, head_list(tail_list(redeemer.2nd))))
      let paid2 = tail_list(paid)
      let received = lookup_value(
        un_b_data(strike_policy),
        un_b_data(strike_name),
        un_value_data(head_list(paid2)),
      )
      if and {
        head_list(input) == ref,
        head_list(paid) == writer,
        head_list(tail_list(paid2)) == tag(ref),
        latest(info) <= un_i_data(until),
      } {
        if redeemer.1st == 0 {
          let policy = un_b_data(give_policy)
          let name = un_b_data(give_name)
          let next = head_list(drop_list(position, outputs))
          let next_held = lookup_value(
            own,
            id,
            un_value_data(head_list(tail_list(fields(next)))),
          )
          let n = next_held - held
          and {
            n >= 1,
            n * un_i_data(num) <= received * un_i_data(den),
            next == constr_data(
              0,
              cons_list(
                address,
                cons_list(
                  value_data(
                    insert_value(
                      policy,
                      name,
                      lookup_value(policy, name, value) - n,
                      insert_value(own, id, next_held, value),
                    ),
                  ),
                  tail_list(after_value),
                ),
              ),
            ),
          }
        } else {
          and {
            redeemer.1st == 1,
            ( supply - held ) * un_i_data(num) <= received * un_i_data(den),
            lookup_value(
              own,
              id,
              un_value_data(head_list(tail_list(tail_list(info2)))),
            ) == -supply,
          }
        }
      } else {
        fail
      }
    }
  }

  else(_) {
    fail
  }
}

// Datum of an offer: writer, give (policy, name, amount), menu.
validator listed {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    expect [writer, policy, name, amount, menu] = un_list_data(datum)
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let writer_parts = fields(writer)
    if redeemer.1st == 0 {
      approves(info, head_list(writer_parts), head_list(redeemer.2nd))
    } else {
      expect [position, term, payment] = redeemer.2nd
      expect  
          [
            premium_policy, premium_name, premium, strike_policy, strike_name,
            num, den, until,
          ]
        = un_list_data(at(un_list_data(menu), term))
      let input = fields(at(un_list_data(head_list(info)), position))
      let out = fields(head_list(tail_list(input)))
      let outputs = un_list_data(head_list(tail_list(tail_list(info))))
      let paid = fields(at(outputs, payment))
      let paid2 = tail_list(paid)
      let next = at(outputs, position)
      let id = head_list(
        un_list_data(
          head_list(fields(head_list(tail_list(tail_list(fields(next)))))),
        ),
      )
      and {
        redeemer.1st == 1,
        head_list(input) == ref,
        latest(info) <= un_i_data(until),
        head_list(paid) == writer,
        head_list(tail_list(paid2)) == tag(ref),
        un_i_data(premium) <= lookup_value(
          un_b_data(premium_policy),
          un_b_data(premium_name),
          un_value_data(head_list(paid2)),
        ),
        next == constr_data(
          0,
          [
            constr_data(
              0,
              [
                constr_data(1, [b_data(written_hash)]),
                head_list(tail_list(writer_parts)),
              ],
            ),
            value_data(
              insert_value(
                written_hash,
                un_b_data(id),
                supply - un_i_data(amount),
                un_value_data(head_list(tail_list(out))),
              ),
            ),
            constr_data(
              2,
              [
                list_data(
                  [
                    id, writer, policy, name, strike_policy, strike_name, num,
                    den, until,
                  ],
                ),
              ],
            ),
            constr_data(1, []),
          ],
        ),
      }
    }
  }

  else(_) {
    fail
  }
}
