use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, insert_value, lookup_value,
  tail_list, un_b_data, un_constr_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{approves, fields, latest}

// Datum: give (policy, name), price (policy, name, num, den), until. The owner is the staking part
// of the address.
validator order {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let position = un_i_data(head_list(redeemer.2nd))
    let input = fields(
      head_list(drop_list(position, un_list_data(head_list(info)))),
    )
    let out = fields(head_list(tail_list(input)))
    let address = head_list(out)
    if head_list(input) == ref {
      if redeemer.1st == 0 {
        expect Some(datum) = datum
        expect  
            [give_policy, give_name, price_policy, price_name, num, den, until]
          = un_list_data(datum)
        let next = head_list(
          drop_list(
            position,
            un_list_data(head_list(tail_list(tail_list(info)))),
          ),
        )
        let after_value = tail_list(out)
        let value = un_value_data(head_list(after_value))
        let next_value = un_value_data(head_list(tail_list(fields(next))))
        let give_policy = un_b_data(give_policy)
        let give_name = un_b_data(give_name)
        let price_policy = un_b_data(price_policy)
        let price_name = un_b_data(price_name)
        let next_give = lookup_value(give_policy, give_name, next_value)
        let next_paid = lookup_value(price_policy, price_name, next_value)
        let taken = lookup_value(give_policy, give_name, value) - next_give
        and {
          latest(info) <= un_i_data(until),
          taken >= 1,
          taken * un_i_data(num) <= (
            next_paid - lookup_value(price_policy, price_name, value)
          ) * un_i_data(den),
          next == constr_data(
            0,
            cons_list(
              address,
              cons_list(
                value_data(
                  insert_value(
                    give_policy,
                    give_name,
                    next_give,
                    insert_value(price_policy, price_name, next_paid, value),
                  ),
                ),
                tail_list(after_value),
              ),
            ),
          ),
        }
      } else {
        let owner = head_list(
          fields(head_list(fields(head_list(tail_list(fields(address)))))),
        )
        and {
          approves(info, owner, head_list(tail_list(redeemer.2nd))),
          redeemer.1st == 1,
        }
      }
    } else {
      fail
    }
  }

  else(_) {
    fail
  }
}
