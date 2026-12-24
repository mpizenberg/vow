use aiken/builtin.{
  drop_list, head_list, insert_value, lookup_value, tail_list, un_b_data,
  un_i_data, un_list_data, un_value_data,
}
use vow.{Context, Tx, approves, first, latest, second, with_value}

pub type Redeemer {
  Fill
  Cancel
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

validator order {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let own = un_i_data(first(redeemer))
    let input = head_list(drop_list(own, inputs))
    let out = second(input)
    expect first(input) == ref
    when as_redeemer(redeemer) is {
      Fill -> {
        let next = head_list(drop_list(own, outputs))
        let slots = un_list_data(first(datum))
        let give = un_b_data(head_list(slots))
        let slots = tail_list(slots)
        let give_name = un_b_data(head_list(slots))
        let slots = tail_list(slots)
        let price = un_b_data(head_list(slots))
        let slots = tail_list(slots)
        let price_name = un_b_data(head_list(slots))
        let slots = tail_list(slots)
        let num = tail_list(slots)
        let value = un_value_data(second(out))
        let next_value = un_value_data(second(next))
        let next_give = lookup_value(give, give_name, next_value)
        let next_paid = lookup_value(price, price_name, next_value)
        let taken = lookup_value(give, give_name, value) - next_give
        expect latest(validity) <= un_i_data(head_list(tail_list(num)))
        expect taken >= 1
        expect
          taken * un_i_data(head_list(slots)) <= (
            next_paid - lookup_value(price, price_name, value)
          ) * un_i_data(head_list(num))
        next == with_value(
          out,
          insert_value(
            give,
            give_name,
            next_give,
            insert_value(price, price_name, next_paid, value),
          ),
        )
      }
      Cancel ->
        approves(
          withdrawals,
          signatories,
          first(first(second(first(out)))),
          second(redeemer),
        )
      _ -> fail
    }
  }
}
