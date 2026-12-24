use aiken/builtin.{
  constr_data, cons_list, drop_list, head_list, insert_value, lookup_value,
  tail_list, un_b_data, un_constr_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{fields, supply}

const a_policy: ByteArray =
  #"64da6530b690d20e42c9e0a699d342593dc33daea95af28d99dc29a5"

const a_name: ByteArray = "Gold"

const b_policy: ByteArray =
  #"72c439e95f2fc4cd7b3287c2847da2b7a8fb71bb9eddf65ae8a616cd"

const b_name: ByteArray = "Usd"

// A trader keeps 997 parts of 1000.
const whole: Int = 1000

const kept: Int = 997

validator pool {
  mint(plan: Data, own: ByteArray, tx: Data) {
    vow.minting(
      plan,
      own,
      tx,
      fn(id, out, slots) {
        let value = un_value_data(head_list(tail_list(out)))
        and {
          un_b_data(head_list(slots)) == id,
          head_list(tail_list(fields(head_list(out)))) == constr_data(1, []),
          lookup_value(a_policy, a_name, value) >= 1,
          lookup_value(b_policy, b_name, value) >= 1,
          lookup_value(own, id, value) < supply,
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
    let input =
      fields(head_list(drop_list(position, un_list_data(head_list(info)))))
    let out = fields(head_list(tail_list(input)))
    let address = head_list(out)
    let own = un_b_data(head_list(fields(head_list(fields(address)))))
    let info2 = tail_list(tail_list(info))
    if head_list(input) == ref {
      if redeemer.1st == 3 {
        lookup_value(
          own,
          id,
          un_value_data(head_list(tail_list(tail_list(info2)))),
        ) == -supply
      } else {
        let next = head_list(drop_list(position, un_list_data(head_list(info2))))
        let after_value = tail_list(out)
        let value = un_value_data(head_list(after_value))
        let next_value = un_value_data(head_list(tail_list(fields(next))))
        let a = lookup_value(a_policy, a_name, value)
        let b = lookup_value(b_policy, b_name, value)
        let next_a = lookup_value(a_policy, a_name, next_value)
        let next_b = lookup_value(b_policy, b_name, next_value)
        let with_amounts =
          insert_value(
            a_policy,
            a_name,
            next_a,
            insert_value(b_policy, b_name, next_b, value),
          )
        let successor =
          fn(expected) {
            next == constr_data(
              0,
              cons_list(
                address,
                cons_list(value_data(expected), tail_list(after_value)),
              ),
            )
          }
        if redeemer.1st == 0 {
          let sold = tail_list(redeemer.2nd)
          let sold_a = un_i_data(head_list(sold))
          let sold_b = un_i_data(head_list(tail_list(sold)))
          let all_a = a + sold_a
          let all_b = b + sold_b
          and {
            sold_a >= 0,
            sold_b >= 0,
            // b leaves at one price for all, less the fee.
            ( all_b - next_b ) * ( whole * all_a ) <= sold_a * ( kept * all_b ),
            ( all_a - next_a ) * ( whole * all_b ) <= sold_b * ( kept * all_a ),
            successor(with_amounts),
          }
        } else {
          let next_held = lookup_value(own, id, next_value)
          let lp = supply - lookup_value(own, id, value)
          let next_lp = supply - next_held
          and {
            if redeemer.1st == 1 {
              next_lp > lp
            } else {
              and {
                redeemer.1st == 2,
                next_lp < lp,
                next_lp >= 1,
              }
            },
            next_lp * a <= next_a * lp,
            next_lp * b <= next_b * lp,
            successor(insert_value(own, id, next_held, with_amounts)),
          }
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
