use aiken/builtin.{
  constr_data, head_list, insert_value, lookup_value, un_b_data, un_list_data,
  un_value_data,
}
use vow.{
  Context, Tx, approves, at, both, datum_of, first, owner_of, second, with_value,
}

pub type Redeemer {
  Transfer
  Move
  Seize
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

/// Positions, of which `Seize` has all but `me`.
pub type Hints {
  own: Data,
  sign: Data,
  roster: Data,
  me: Data,
  pay: Data,
  to: Data,
}

fn as_hints(d: Data) -> Hints {
  let read: fn(Data) -> Hints = fn(x: Hints) { x }
  read(d)
}

// The owner is the staking part of the address.
validator holding(
  token: Data,
  token_name: ByteArray,
  registry: Data,
  registry_name: Data,
  issuer: Data,
) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, reference_inputs, outputs, withdrawals, signatories, .. } = tx
    let ref = first(purpose)
    let Hints { own, sign, roster, .. } = as_hints(redeemer)
    let input = at(inputs, own)
    let out = second(input)
    let value = un_value_data(second(out))
    let tokens = lookup_value(un_b_data(token), token_name, _)
    let roster = second(at(reference_inputs, roster))
    let member = at(un_list_data(head_list(un_list_data(datum_of(roster)))), _)
    // A new holding gets at least an amount.
    let held = tokens(value)
    let pays = fn(pay, to, amount) {
      let paid = at(outputs, pay)
      (
        first(paid) == constr_data(
          0,
          [first(first(out)), constr_data(0, [constr_data(0, [member(to)])])],
        )
      )
        |> both(datum_of(paid) == ref)
        |> both(amount <= tokens(un_value_data(second(paid))))
    }
    let sends = fn(amount) {
      let Hints { me, pay, to, .. } = as_hints(redeemer)
      let owner = owner_of(out)
      approves(withdrawals, signatories, owner, sign)
        |> both(member(me) == owner)
        |> both(pays(pay, to, amount))
    }
    ( first(input) == ref )
      |> both(
          lookup_value(
            un_b_data(registry),
            un_b_data(registry_name),
            un_value_data(second(roster)),
          ) >= 1,
        )
      |> both(
          when as_redeemer(redeemer) is {
            Transfer -> {
              let next = at(outputs, own)
              let left = tokens(un_value_data(second(next)))
              let n = held - left
              sends(n)
                |> both(n >= 1)
                |> both(
                    next == with_value(
                      out,
                      insert_value(un_b_data(token), token_name, left, value),
                    ),
                  )
            }
            Move -> sends(held)
            Seize -> {
              let Hints { me: pay, pay: to, .. } = as_hints(redeemer)
              ( at(signatories, sign) == issuer )
                |> both(pays(pay, to, held))
            }
            _ -> fail
          },
        )
  }
}
