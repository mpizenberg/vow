use aiken/builtin.{
  cons_list, constr_data, drop_list, head_list, i_data, insert_value, list_data,
  lookup_value, tail_list, un_b_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{Context, Tx, at, both, earliest, first, latest, none, second, third}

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

// Datum: owners, agent, budget (policy, name, amount), spent, period, renews.
validator account {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, validity, signatories, .. } = tx
    let owners = un_list_data(first(second(purpose)))
    let agent = tail_list(owners)
    let policy = tail_list(agent)
    let name = tail_list(policy)
    let amount = tail_list(name)
    let spent = tail_list(amount)
    let period = tail_list(spent)
    let renews = head_list(tail_list(period))
    // The agent takes some of the budget, of which `spent` is already gone.
    let takes = fn(spent, after) {
      let own = un_i_data(first(redeemer))
      let input = head_list(drop_list(own, inputs))
      let next = head_list(drop_list(own, outputs))
      let out = second(input)
      let policy_bytes = un_b_data(head_list(policy))
      let name_bytes = un_b_data(head_list(name))
      let value = un_value_data(second(out))
      let held = lookup_value(policy_bytes, name_bytes, _)
      let left = held(un_value_data(second(next)))
      let taken = held(value) - left
      let next_spent = spent + taken
      ( first(input) == first(purpose) )
        |> both(at(signatories, second(redeemer)) == head_list(agent))
        |> both(taken >= 1)
        |> both(next_spent <= un_i_data(head_list(amount)))
        |> both(
            next == constr_data(
              0,
              [
                first(out),
                value_data(insert_value(policy_bytes, name_bytes, left, value)),
                constr_data(
                  2,
                  [
                    list_data(
                      cons_list(
                        head_list(owners),
                        cons_list(
                          head_list(agent),
                          cons_list(
                            head_list(policy),
                            cons_list(
                              head_list(name),
                              cons_list(
                                head_list(amount),
                                cons_list(i_data(next_spent), after),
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
    when as_redeemer(redeemer) is {
      Control -> {
        let Signers { a, sign_a, b, sign_b } = as_signers(redeemer)
        let owners = un_list_data(head_list(owners))
        let signs = fn(who, sign) {
          head_list(drop_list(who, owners)) == at(signatories, sign)
        }
        // In increasing order, the owners are different.
        ( a >= 0 )
          |> both(a < b)
          |> both(signs(a, sign_a))
          |> both(signs(b, sign_b))
      }
      Spend ->
        takes(un_i_data(head_list(spent)), period)
          |> both(latest(validity) <= un_i_data(renews))
      Renew -> {
        let start = un_i_data(third(redeemer))
        takes(
          0,
          [head_list(period), i_data(start + un_i_data(head_list(period)))],
        )
          |> both(start >= un_i_data(renews))
          |> both(start <= earliest(validity))
      }
      _ -> fail
    }
  }
}
