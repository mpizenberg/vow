use aiken/builtin.{
  drop_list, head_list, insert_value, lookup_value, tail_list, un_b_data,
  un_i_data, un_list_data, un_value_data,
}
use vow.{Context, Tx, approves, earliest, first, second, with_value}

pub type Redeemer {
  Release
  Finish
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: asset (policy, name), granted, start, end. The holder is the staking part of the address.
validator grant {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let own = un_i_data(first(redeemer))
    let input = head_list(drop_list(own, inputs))
    let out = second(input)
    let slots = un_list_data(first(datum))
    let after_policy = tail_list(slots)
    let granted = tail_list(after_policy)
    let start = tail_list(granted)
    let end = un_i_data(head_list(tail_list(start)))
    let left = end - earliest(validity)
    expect first(input) == ref
    expect
      approves(
        withdrawals,
        signatories,
        first(first(second(first(out)))),
        second(redeemer),
      )
    when as_redeemer(redeemer) is {
      Release -> {
        let next = head_list(drop_list(own, outputs))
        let policy = un_b_data(head_list(slots))
        let name = un_b_data(head_list(after_policy))
        let value = un_value_data(second(out))
        let kept = lookup_value(policy, name, un_value_data(second(next)))
        expect kept < lookup_value(policy, name, value)
        expect
          un_i_data(head_list(granted)) * left <= (
            end - un_i_data(head_list(start))
          ) * kept
        next == with_value(out, insert_value(policy, name, kept, value))
      }
      Finish -> left <= 0
      _ -> fail
    }
  }
}
