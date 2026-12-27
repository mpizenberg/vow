use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, i_data, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{
  Context, Tx, at, both, earliest, first, fourth, latest, none, second, third,
}

pub type Redeemer {
  Control
  Spend
  Renew
  Unknown
}

pub type Signers {
  a: Int,
  sign_a: Data,
  b: Int,
  sign_b: Data,
}

fn as_signers(d: Data) -> Signers {
  let read: fn(Data) -> Signers = fn(x: Signers) { x }
  read(d)
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: tag, owners, agent, budget (policy, name, amount), spent, period, renews.
validator account {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, validity, signatories, .. } = tx
    let owners = tail_list(un_list_data(first(second(purpose))))
    let agent = tail_list(owners)
    let policy = tail_list(agent)
    let name = tail_list(policy)
    let amount = tail_list(name)
    let period = tail_list(tail_list(amount))
    when as_redeemer(redeemer) is {
      Control -> {
        let Signers { a, sign_a, b, sign_b } = as_signers(redeemer)
        let signs = fn(who, sign) {
          head_list(drop_list(who, un_list_data(head_list(owners)))) == at(
            signatories,
            sign,
          )
        }
        // In increasing order, the owners are different.
        ( a >= 0 )
          |> both(a < b)
          |> both(signs(a, sign_a))
          |> both(signs(b, sign_b))
      }
      _ -> {
        let amount_slot = head_list(amount)

        // The agent takes some of the budget.
        let own = first(redeemer)
        let input = at(inputs, own)
        let next = at(outputs, second(redeemer))
        let out = second(input)
        let policy_bytes = un_b_data(head_list(policy))
        let name_bytes = un_b_data(head_list(name))
        let value = un_value_data(second(out))
        let left = lookup_value(
          policy_bytes,
          name_bytes,
          un_value_data(second(next)),
        )
        let taken = lookup_value(policy_bytes, name_bytes, value) - left
        let renews = un_i_data(head_list(tail_list(period)))
        // What changes in the datum: what is spent and what follows.
        let slots = when as_redeemer(redeemer) is {
          Spend ->
            if latest(validity) <= renews {
              cons_list(
                i_data(un_i_data(head_list(tail_list(amount))) + taken),
                period,
              )
            } else {
              fail
            }
          Renew -> {
            let start = un_i_data(fourth(redeemer))
            if ( start >= renews ) |> both(start <= earliest(validity)) {
              [
                i_data(taken),
                head_list(period),
                i_data(start + un_i_data(head_list(period))),
              ]
            } else {
              fail
            }
          }
          _ -> fail
        }
        ( first(input) == first(purpose) )
          |> both(
              head_list(drop_list(un_i_data(third(redeemer)), signatories)) == head_list(
                agent,
              ),
            )
          |> both(taken >= 1)
          |> both(un_i_data(head_list(slots)) <= un_i_data(amount_slot))
          |> both(
              next == constr_data(
                0,
                [
                  first(out),
                  value_data(
                    insert_value(policy_bytes, name_bytes, left, value),
                  ),
                  constr_data(
                    2,
                    [
                      list_data(
                        cons_list(
                          own,
                          cons_list(
                            head_list(owners),
                            cons_list(
                              head_list(agent),
                              cons_list(
                                head_list(policy),
                                cons_list(
                                  head_list(name),
                                  cons_list(amount_slot, slots),
                                ),
                              ),
                            ),
                          ),
                        ),
                      ),
                    ],
                  ),
                  none(),
                ],
              ),
            )
      }
    }
  }
}
