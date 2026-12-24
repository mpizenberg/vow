use aiken/builtin.{
  drop_list, head_list, insert_value, lookup_value, map_data, tail_list,
  un_b_data, un_i_data, un_list_data, un_value_data,
}
use vow.{
  Context, Tx, approves, at, both, earliest, first, latest, receives, second,
  third,
}

pub type Redeemer {
  Release
  Refund
  Expire
  Settle
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

pub type SettleHints {
  own: Data,
  sign: Data,
  n: Int,
  pay: Data,
  pay_rest: Data,
}

fn as_hints(d: Data) -> SettleHints {
  let read: fn(Data) -> SettleHints = fn(x: SettleHints) { x }
  read(d)
}

// Datum: buyer, seller, arbiter, price (policy, name, amount), until.
validator deal {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let buyer = un_list_data(first(datum))
    let seller = tail_list(buyer)
    let value = fn() {
      let input = at(inputs, first(redeemer))
      if first(input) == ref {
        un_value_data(second(second(input)))
      } else {
        fail
      }
    }
    let signed = fn(who, sign) {
      approves(withdrawals, signatories, first(head_list(who)), sign)
    }
    let rest = fn(out, to, value) { receives(out, head_list(to), value, ref) }
    let gives = fn(from, to) {
      signed(from, second(redeemer))
        |> both(rest(at(outputs, third(redeemer)), to, value()))
    }
    when as_redeemer(redeemer) is {
      Release -> gives(buyer, seller)
      Expire ->
        signed(buyer, first(redeemer))
          |> both(
              earliest(validity) >= un_i_data(
                head_list(drop_list(4, tail_list(seller))),
              ),
            )
      Settle -> {
        let SettleHints { sign, n, pay, pay_rest, .. } = as_hints(redeemer)

        let after = tail_list(tail_list(seller))
        let policy = un_b_data(head_list(after))
        let name = un_b_data(head_list(tail_list(after)))
        let value = value()
        let from = drop_list(un_i_data(pay), outputs)
        ( head_list(tail_list(seller)) == at(signatories, sign) )
          |> both(latest(validity) <= un_i_data(head_list(drop_list(3, after))))
          |> both(n >= 1)
          |> both(
              rest(
                head_list(from),
                seller,
                insert_value(policy, name, n, un_value_data(map_data([]))),
              ),
            )
          |> both(
              rest(
                at(tail_list(from), pay_rest),
                buyer,
                insert_value(
                  policy,
                  name,
                  lookup_value(policy, name, value) - n,
                  value,
                ),
              ),
            )
      }
      Refund -> gives(seller, buyer)
      _ -> fail
    }
  }
}
