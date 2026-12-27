use aiken/builtin.{
  head_list, insert_value, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data,
}
use vow.{
  Context, Tx, approves, at, earliest, first, owner_of, retagged, second, third,
}

pub type Redeemer {
  Release
  Finish
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: tag, asset (policy, name), granted, start, end. The holder is the staking part of the address.
validator grant {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let own = first(redeemer)
    let input = at(inputs, own)
    let out = second(input)
    let slots = tail_list(un_list_data(first(datum)))
    let granted = tail_list(tail_list(slots))
    let end = un_i_data(head_list(tail_list(tail_list(granted))))
    let left = end - earliest(validity)
    expect first(input) == ref
    let signed = fn(sign) {
      approves(withdrawals, signatories, owner_of(out), sign)
    }
    when as_redeemer(redeemer) is {
      Release -> {
        expect signed(third(redeemer))
        let next = at(outputs, second(redeemer))
        let policy = un_b_data(head_list(slots))
        let name = un_b_data(head_list(tail_list(slots)))
        let value = un_value_data(second(out))
        let kept = lookup_value(policy, name, un_value_data(second(next)))
        expect kept < lookup_value(policy, name, value)
        expect
          un_i_data(head_list(granted)) * left <= (
            end - un_i_data(head_list(tail_list(granted)))
          ) * kept
        next == retagged(out, own, insert_value(policy, name, kept, value))
      }
      Finish -> {
        expect signed(second(redeemer))
        left <= 0
      }
      _ -> fail
    }
  }
}
