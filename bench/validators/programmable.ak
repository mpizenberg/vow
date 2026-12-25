use aiken/builtin.{
  constr_data, drop_list, head_list, insert_value, length_of_bytearray,
  less_than_bytearray, list_data, lookup_value, tail_list, un_b_data,
  un_constr_data, un_i_data, un_list_data, un_value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  first, fourth, hash_of, keeps_most, none, owner_of, second, supply, with_value,
}

pub type HoldingRedeemer {
  Transfer {
    own: Data,
    sign: Data,
    coin: Data,
    rule: Data,
    gap: Data,
    pay: Data,
  }
  Close { own: Data, sign: Data }
  Seize { own: Data, who: Data, coin: Data, sign: Data, pay: Data }
  Redeem { own: Data, sign: Data, coin: Data, issuer: Data }
  UnknownHolding
}

fn as_holding(d: Data) -> HoldingRedeemer {
  let read: fn(Data) -> HoldingRedeemer = fn(x: HoldingRedeemer) { x }
  read(d)
}

pub type CoinRedeemer {
  Issue
  Retire
  UnknownCoin
}

fn as_coin(d: Data) -> CoinRedeemer {
  let read: fn(Data) -> CoinRedeemer = fn(x: CoinRedeemer) { x }
  read(d)
}

/// A new state comes after all successors, because one of them could look just like it.
fn comes_last(inputs: List<Data>, position: Data) -> Bool {
  drop_list(un_i_data(position), inputs) == []
}

// The owner is the staking part of the address. Datum: token (policy, name), and what made it.
validator holding {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, reference_inputs, outputs, withdrawals, signatories, .. } = tx
    let ref = first(purpose)
    let own = first(redeemer)
    let input = at(inputs, own)
    let out = second(input)
    let value = un_value_data(second(out))
    let policy = un_list_data(datum_of(out))
    let name = tail_list(policy)
    let tokens = lookup_value(
      un_b_data(head_list(policy)),
      un_b_data(head_list(name)),
      _,
    )
    // Whoever holds most claims is the coin itself.
    let rules = fn(coin) {
      let coin = second(at(reference_inputs, coin))
      expect keeps_most(tokens(un_value_data(second(coin))))
      tail_list(un_list_data(datum_of(coin)))
    }
    let signed = fn(who, sign) { approves(withdrawals, signatories, who, sign) }
    let sends = fn(pay, n) {
      let new = at(outputs, pay)
      comes_last(inputs, pay)
        |> both(first(first(new)) == first(first(out)))
        |> both(vow.is_owned(new))
        |> both(
            datum_of(new) == list_data(
              [head_list(policy), head_list(name), ref],
            ),
          )
        |> both(fourth(new) == none())
        |> both(n <= tokens(un_value_data(second(new))))
    }
    // The holding stays, with less.
    let gives = fn(allows) {
      let next = at(outputs, own)
      let left = tokens(un_value_data(second(next)))
      let n = tokens(value) - left
      ( n >= 1 )
        |> both(
            next == with_value(
              out,
              insert_value(
                un_b_data(head_list(policy)),
                un_b_data(head_list(name)),
                left,
                value,
              ),
            ),
          )
        |> both(allows(n))
    }
    ( first(input) == ref )
      |> both(
          when as_holding(redeemer) is {
            Transfer { sign, coin, rule, gap, pay, .. } -> {
              let rest = tail_list(tail_list(rules(coin)))
              let denylist = tail_list(rest)
              let owner = owner_of(out)
              let hash = un_b_data(first(owner))
              let gap = second(at(reference_inputs, gap))
              let slots = un_list_data(datum_of(gap))
              signed(owner, sign)
                |> both(signed(head_list(rest), rule))
                |> both(
                    lookup_value(
                      un_b_data(head_list(denylist)),
                      un_b_data(head_list(tail_list(denylist))),
                      un_value_data(second(gap)),
                    ) >= 1,
                  )
                |> both(less_than_bytearray(un_b_data(head_list(slots)), hash))
                |> both(
                    less_than_bytearray(
                      hash,
                      un_b_data(head_list(tail_list(slots))),
                    ),
                  )
                |> both(gives(sends(pay, _)))
            }
            Close { sign, .. } ->
              signed(owner_of(out), sign) |> both(tokens(value) == 0)
            Seize { who, coin, sign, pay, .. } -> {
              let issuer = rules(coin)
              let officer = head_list(tail_list(issuer))
              ( un_i_data(who) >= 0 )
                |> both(signed(at([officer, head_list(issuer)], who), sign))
                |> both(gives(sends(pay, _)))
            }
            Redeem { sign, coin, issuer, .. } ->
              signed(owner_of(out), sign)
                |> both(signed(head_list(rules(coin)), issuer))
                |> both(gives(fn(_) { True }))
            _ -> fail
          },
        )
  }
}

// Datum: id, issuer, officer, rule, denylist (policy, name).
validator coin(holding_hash: Data) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, withdrawals, signatories, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          fn(own, id, out, slots, _) {
            let issuer = tail_list(slots)
            let officer = tail_list(issuer)
            let rule = tail_list(officer)
            let policy = tail_list(rule)
            let value = un_value_data(second(out))
            is_someone(head_list(issuer))
              |> both(is_someone(head_list(officer)))
              |> both(is_someone(head_list(rule)))
              |> both(vow.is_short(policy))
              |> both(vow.is_short(tail_list(policy)))
              |> both(second(first(out)) == none())
              |> both(lookup_value("", "", value) == 2000000)
              |> both(
                  lookup_value(un_b_data(own), un_b_data(id), value) == supply(),
                )
          },
        )
      Spending -> {
        let slots = un_list_data(first(second(purpose)))
        let own = first(redeemer)
        let input = at(inputs, own)
        let out = second(input)
        let next = at(outputs, own)
        let id = head_list(slots)
        let policy = hash_of(out)
        let claims = lookup_value(un_b_data(policy), un_b_data(id), _)
        let value = un_value_data(second(out))
        let left = claims(un_value_data(second(next)))
        let n = claims(value) - left
        ( first(input) == ref )
          |> both(keeps_most(left))
          |> both(
              next == with_value(
                out,
                insert_value(un_b_data(policy), un_b_data(id), left, value),
              ),
            )
          |> both(
              approves(
                withdrawals,
                signatories,
                head_list(tail_list(slots)),
                second(redeemer),
              ),
            )
          |> both(
              when as_coin(redeemer) is {
                Issue -> {
                  let pay = vow.third(redeemer)
                  let new = at(outputs, pay)
                  ( n >= 1 )
                    |> both(comes_last(inputs, pay))
                    |> both(first(first(new)) == constr_data(1, [holding_hash]))
                    |> both(vow.is_owned(new))
                    |> both(datum_of(new) == list_data([policy, id, ref]))
                    |> both(fourth(new) == none())
                    |> both(n <= claims(un_value_data(second(new))))
                }
                Retire -> keeps_most(claims(value)) |> both(n < 0)
                _ -> fail
              },
            )
      }
    }
  }
}

/// A key or a script.
fn is_someone(who: Data) -> Bool {
  let Pair(tag, fields) = un_constr_data(who)
  ( tag < 2 )
    |> both(length_of_bytearray(un_b_data(head_list(fields))) == 28)
    |> both(tail_list(fields) == [])
}
