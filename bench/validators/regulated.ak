use aiken/builtin.{
  b_data, constr_data, head_list, insert_value, list_data, lookup_value,
  un_list_data, un_value_data,
}
use vow.{
  Context, Tx, after, approves, at, both, datum_of, first, fourth, none,
  owner_of, retagged, second,
}

/// Positions.
pub type Redeemer {
  Transfer {
    own: Data,
    next: Data,
    sign: Data,
    roster: Data,
    me: Data,
    pay: Data,
    to: Data,
  }
  Move { own: Data, sign: Data, roster: Data, me: Data, pay: Data, to: Data }
  Seize { own: Data, sign: Data, roster: Data, pay: Data, to: Data }
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// The owner is the staking part of the address. Datum: tag.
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
    let own = first(redeemer)
    let input = at(inputs, own)
    let out = second(input)
    let value = un_value_data(second(out))
    let tokens = lookup_value(token(), token_name, _)
    let member = fn(roster, i) {
      let roster = second(at(reference_inputs, roster))
      expect
        lookup_value(registry, registry_name, un_value_data(second(roster))) >= 1
      at(un_list_data(head_list(un_list_data(datum_of(roster)))), i)
    }
    // A new holding gets at least an amount.
    let pays = fn(paid, to, amount) {
      (
        first(paid) == constr_data(
          0,
          [first(first(out)), constr_data(0, [constr_data(0, [to])])],
        )
      )
        |> both(datum_of(paid) == list_data([own]))
        |> both(fourth(paid) == none())
        |> both(amount <= tokens(un_value_data(second(paid))))
    }
    let signed = fn(sign, me) {
      let owner = owner_of(out)
      approves(withdrawals, signatories, owner, sign) |> both(me == owner)
    }
    ( first(input) == ref )
      |> both(
          when as_redeemer(redeemer) is {
            Transfer { next, sign, roster, me, pay, to, .. } -> {
              let member = member(roster, _)
              let new = after(outputs, next, pay)
              let next = at(outputs, next)
              let left = tokens(un_value_data(second(next)))
              let n = tokens(value) - left
              signed(sign, member(me))
                |> both(pays(new, member(to), n))
                |> both(n >= 1)
                |> both(
                    next == retagged(
                      out,
                      own,
                      insert_value(token(), token_name, left, value),
                    ),
                  )
            }
            Move { sign, roster, me, pay, to, .. } -> {
              let member = member(roster, _)
              signed(sign, member(me))
                |> both(pays(at(outputs, pay), member(to), tokens(value)))
            }
            Seize { sign, roster, pay, to, .. } ->
              ( at(signatories, sign) == b_data(issuer) )
                |> both(
                    pays(at(outputs, pay), member(roster, to), tokens(value)),
                  )
            _ -> fail
          },
        )
  }
}
