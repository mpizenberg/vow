use aiken/builtin.{
  constr_data, drop_list, head_list, insert_value, lookup_value, tail_list,
  un_b_data, un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Tx, approves, at, both, datum_of, earliest, first, latest, none,
  second, third,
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
    let arbiter = tail_list(seller)
    let value = fn() {
      let input = at(inputs, first(redeemer))
      if first(input) == ref {
        second(second(input))
      } else {
        fail
      }
    }
    let signed = fn(who, sign) {
      approves(withdrawals, signatories, first(head_list(who)), sign)
    }
    // Everything goes to someone, in one output.
    let rest = fn(position, to, value) {
      at(outputs, position) == constr_data(
        0,
        [head_list(to), value, constr_data(2, [ref]), none()],
      )
    }
    let gives = fn(from, to) {
      signed(from, second(redeemer)) |> both(rest(third(redeemer), to, value()))
    }
    when as_redeemer(redeemer) is {
      Release -> gives(buyer, seller)
      Refund -> gives(seller, buyer)
      Expire ->
        signed(buyer, first(redeemer))
          |> both(
              earliest(validity) >= un_i_data(head_list(drop_list(4, arbiter))),
            )
      Settle -> {
        let SettleHints { sign, n, pay, pay_rest, .. } = as_hints(redeemer)

        let after = tail_list(arbiter)
        let policy = un_b_data(head_list(after))
        let after = tail_list(after)
        let name = un_b_data(head_list(after))
        let value = un_value_data(value())
        let paid = at(outputs, pay)
        ( head_list(arbiter) == at(signatories, sign) )
          |> both(
              latest(validity) <= un_i_data(
                head_list(tail_list(tail_list(after))),
              ),
            )
          |> both(n >= 1)
          |> both(first(paid) == head_list(seller))
          |> both(datum_of(paid) == ref)
          |> both(n <= lookup_value(policy, name, un_value_data(second(paid))))
          |> both(
              rest(
                pay_rest,
                buyer,
                value_data(
                  insert_value(
                    policy,
                    name,
                    lookup_value(policy, name, value) - n,
                    value,
                  ),
                ),
              ),
            )
      }
      _ -> fail
    }
  }
}
