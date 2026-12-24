use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, insert_value, lookup_value,
  tail_list, un_b_data, un_constr_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{fields, supply}

const policy: ByteArray =
  #"64da6530b690d20e42c9e0a699d342593dc33daea95af28d99dc29a5"

const name: ByteArray = "Gold"

validator pool {
  mint(plan: Data, own: ByteArray, tx: Data) {
    vow.minting(
      plan,
      own,
      tx,
      fn(id, out, slots) {
        let value = un_value_data(head_list(tail_list(out)))
        let amount = lookup_value(policy, name, value)
        and {
          un_b_data(head_list(slots)) == id,
          head_list(tail_list(fields(head_list(out)))) == constr_data(1, []),
          amount >= 1,
          amount + lookup_value(own, id, value) == supply,
        }
      },
    )
  }

  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(slots) = datum
    let id = un_b_data(head_list(un_list_data(slots)))
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let position = un_i_data(head_list(redeemer.2nd))
    let input = fields(
      head_list(drop_list(position, un_list_data(head_list(info)))),
    )
    let out = fields(head_list(tail_list(input)))
    let address = head_list(out)
    let own = un_b_data(head_list(fields(head_list(fields(address)))))
    let info2 = tail_list(tail_list(info))
    if head_list(input) == ref {
      when redeemer.1st is {
        0 -> {
          let next = head_list(
            drop_list(position, un_list_data(head_list(info2))),
          )
          let value = un_value_data(head_list(tail_list(out)))
          let next_value = un_value_data(head_list(tail_list(fields(next))))
          let held = lookup_value(own, id, value)
          let amount = lookup_value(policy, name, value)
          let next_held = lookup_value(own, id, next_value)
          let next_amount = lookup_value(policy, name, next_value)
          and {
            next_held < supply,
            ( supply - next_held ) * amount <= next_amount * ( supply - held ),
            next == constr_data(
              0,
              cons_list(
                address,
                cons_list(
                  value_data(
                    insert_value(
                      own,
                      id,
                      next_held,
                      insert_value(policy, name, next_amount, value),
                    ),
                  ),
                  tail_list(tail_list(out)),
                ),
              ),
            ),
          }
        }
        1 ->
          lookup_value(
            own,
            id,
            un_value_data(head_list(tail_list(tail_list(info2)))),
          ) == -supply
        _ -> fail
      }
    } else {
      fail
    }
  }

  else(_) {
    fail
  }
}
