use aiken/builtin.{
  b_data, constr_data, drop_list, head_list, insert_value, lookup_value,
  un_i_data, un_list_data, un_value_data,
}
use vow.{
  Context, Tx, approves, at, both, datum_of, first, fourth, none, owner_of,
  second, with_value,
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
fn token() -> ByteArray {
  #"e416290f3b7ad8040248f1063937a1dd0af2da014828e8a72ae2f63a"
}

const token_name: ByteArray = "Bond"

const registry: ByteArray =
  #"03de0ffa028dfb482ed143f6c2ed916412c52feb0a309c52cc98a65b"

const registry_name: ByteArray = "Registry"

const issuer: ByteArray =
  #"e77116a6dd6d33dc53d07256b6248809aee9adfd57f41c4844a19b2a"

validator holding {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, reference_inputs, outputs, withdrawals, signatories, .. } = tx
    let ref = first(purpose)
    let Hints { own, sign, roster, .. } = as_hints(redeemer)
    let input = at(inputs, own)
    let out = second(input)
    let value = un_value_data(second(out))
    let tokens = lookup_value(token(), token_name, _)
    let roster = second(at(reference_inputs, roster))
    let member = at(un_list_data(head_list(un_list_data(datum_of(roster)))), _)
    // A new holding gets at least an amount. It comes after all successors, because one of them could
    // look just like it.
    let pays = fn(pay, to, amount) {
      let paid = at(outputs, pay)
      (
        first(paid) == constr_data(
          0,
          [first(first(out)), constr_data(0, [constr_data(0, [member(to)])])],
        )
      )
        |> both(drop_list(un_i_data(pay), inputs) == [])
        |> both(datum_of(paid) == ref)
        |> both(fourth(paid) == none())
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
          lookup_value(registry, registry_name, un_value_data(second(roster))) >= 1,
        )
      |> both(
          when as_redeemer(redeemer) is {
            Move -> sends(tokens(value))
            Transfer -> {
              let next = at(outputs, own)
              let left = tokens(un_value_data(second(next)))
              let n = tokens(value) - left
              sends(n)
                |> both(n >= 1)
                |> both(
                    next == with_value(
                      out,
                      insert_value(token(), token_name, left, value),
                    ),
                  )
            }
            Seize -> {
              let Hints { me: pay, pay: to, .. } = as_hints(redeemer)
              ( at(signatories, sign) == b_data(issuer) )
                |> both(pays(pay, to, tokens(value)))
            }
            _ -> fail
          },
        )
  }
}
