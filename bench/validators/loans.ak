use aiken/builtin.{
  b_data, cons_list, constr_data, drop_list, head_list, i_data, insert_value,
  list_data, lookup_value, tail_list, un_b_data, un_i_data, un_list_data,
  un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, is_owned, latest, none, owner_of, second, supply, third,
}

pub type Redeemer {
  Pay
  Settle
  Assign
  Seize
  Unlock
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: id, lender, asset (policy, name), due, pledge (policy, name), deadline, release.
// The borrower is the staking part of the address.
validator loan {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          ctx,
          fn(_, _, out, slots) {
            let due = drop_list(4, slots)
            let deadline = drop_list(3, due)
            is_owned(out)
              |> both(un_i_data(head_list(due)) >= 1)
              |> both(un_i_data(head_list(deadline)) >= 0)
              |> both(un_i_data(head_list(tail_list(deadline))) >= 0)
          },
        )
      Spending -> {
        let ref = first(purpose)
        let datum = second(purpose)
        let Tx { inputs, outputs, mint, withdrawals, validity, signatories, .. }
          = tx
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let lender = tail_list(id)
        let asset = tail_list(lender)
        let asset_name = tail_list(asset)
        let due_ = tail_list(asset_name)
        let pledge = tail_list(due_)
        let pledge_name = tail_list(pledge)
        let deadline = tail_list(pledge_name)
        let own = un_b_data(first(first(first(out))))
        let bonds = lookup_value(own, un_b_data(head_list(id)), _)
        let value = un_value_data(second(out))
        let due = un_i_data(head_list(due_))
        let after = fn(slots) {
          earliest(validity) >= un_i_data(head_list(slots))
        }
        // The claims that this state still holds and those returned disappear.
        let ends = fn(returned) {
          bonds(un_value_data(mint)) + bonds(value) + returned == 0
        }
        let signed = fn() {
          approves(withdrawals, signatories, owner_of(out), second(redeemer))
        }
        let pays = fn(position, to) {
          let paid = at(outputs, position)
          if ( first(paid) == to ) |> both(datum_of(paid) == ref) {
            un_value_data(second(paid))
          } else {
            fail
          }
        }
        let repays = fn(least) {
          signed()
            |> both(latest(validity) <= un_i_data(head_list(deadline)))
            |> both(
                least <= lookup_value(
                  un_b_data(head_list(asset)),
                  un_b_data(head_list(asset_name)),
                  pays(third(redeemer), head_list(lender)),
                ),
              )
        }
        let becomes = fn(value, slots) {
          at(outputs, index) == constr_data(
            0,
            [
              first(out),
              value,
              constr_data(2, [list_data(cons_list(head_list(id), slots))]),
              none(),
            ],
          )
        }
        ( first(input) == ref )
          |> both(
              when as_redeemer(redeemer) is {
                Pay -> {
                  let next = at(outputs, index)
                  let next_due_ = head_list(
                    drop_list(4, un_list_data(datum_of(next))),
                  )
                  let next_due = un_i_data(next_due_)
                  let policy = un_b_data(head_list(pledge))
                  let name = un_b_data(head_list(pledge_name))
                  let next_pledge = lookup_value(
                    policy,
                    name,
                    un_value_data(second(next)),
                  )
                  repays(due - next_due)
                    |> both(next_due >= 1)
                    |> both(next_due < due)
                    |> both(
                        next_due * lookup_value(policy, name, value) <= next_pledge * due,
                      )
                    |> both(
                        becomes(
                          value_data(
                            insert_value(policy, name, next_pledge, value),
                          ),
                          cons_list(
                            head_list(lender),
                            cons_list(
                              head_list(asset),
                              cons_list(
                                head_list(asset_name),
                                cons_list(next_due_, pledge),
                              ),
                            ),
                          ),
                        ),
                      )
                }
                Settle -> repays(due) |> both(ends(0))
                Assign -> {
                  let next = at(outputs, index)
                  let to = head_list(tail_list(un_list_data(datum_of(next))))
                  ( bonds(pays(second(redeemer), to)) >= 1 )
                    |> both(becomes(second(out), cons_list(to, asset)))
                }
                Seize -> after(deadline) |> both(ends(1))
                Unlock ->
                  signed() |> both(after(tail_list(deadline))) |> both(ends(0))
                _ -> fail
              },
            )
      }
    }
  }
}

pub type Choice {
  Cancel(Data)
  Accept(Int, Data, Data, Data, Data)
  UnknownChoice
}

fn as_choice(d: Data) -> Choice {
  let read: fn(Data) -> Choice = fn(x: Choice) { x }
  read(d)
}

// Datum: lender, borrower, principal (policy, name, amount), interest (num, den), pledges, term,
// grace, until.
validator offer(loan_hash: Data) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let lender = un_list_data(first(datum))
    let signed = fn(who, sign) { approves(withdrawals, signatories, who, sign) }
    when as_choice(redeemer) is {
      Cancel(sign) -> signed(first(head_list(lender)), sign)
      Accept(own, sign, start_, choice, payment) -> {
        let loan_bytes = un_b_data(loan_hash)
        let borrower = tail_list(lender)
        let asset = tail_list(borrower)
        let asset_name = tail_list(asset)
        let principal_ = tail_list(asset_name)
        let num = tail_list(principal_)
        let den = tail_list(num)
        let pledges = tail_list(den)
        let term = tail_list(pledges)
        let grace = tail_list(term)
        let pledge = un_list_data(at(un_list_data(head_list(pledges)), choice))
        let pledge_name = tail_list(pledge)
        let pledge_num = tail_list(pledge_name)
        let input = head_list(drop_list(own, inputs))
        let next = head_list(drop_list(own, outputs))
        let paid = at(outputs, payment)
        let next_slots = un_list_data(datum_of(next))
        let id = head_list(next_slots)
        let due_ = head_list(drop_list(4, next_slots))
        let due = un_i_data(due_)
        let start = un_i_data(start_)
        let deadline = start + un_i_data(head_list(term))
        let principal = un_i_data(head_list(principal_))
        let den = un_i_data(head_list(den))
        let value = un_value_data(second(second(input)))
        let policy = un_b_data(head_list(asset))
        let name = un_b_data(head_list(asset_name))
        let pledge_policy = un_b_data(head_list(pledge))
        let pledge_name = un_b_data(head_list(pledge_name))
        let id_bytes = un_b_data(id)
        let next_pledge = lookup_value(
          pledge_policy,
          pledge_name,
          un_value_data(second(next)),
        )
        signed(head_list(borrower), sign)
          |> both(first(input) == ref)
          |> both(first(paid) == head_list(lender))
          |> both(datum_of(paid) == ref)
          |> both(latest(validity) <= un_i_data(head_list(tail_list(grace))))
          |> both(earliest(validity) >= start)
          |> both(start >= 0)
          |> both(due >= 1)
          |> both(principal * ( un_i_data(head_list(num)) + den ) <= due * den)
          |> both(
              principal * un_i_data(head_list(pledge_num)) <= (
                next_pledge - lookup_value(pledge_policy, pledge_name, value)
              ) * un_i_data(head_list(tail_list(pledge_num))),
            )
          |> both(
              lookup_value(loan_bytes, id_bytes, un_value_data(second(paid))) >= 1,
            )
          |> both(
              next == constr_data(
                0,
                [
                  constr_data(
                    0,
                    [
                      constr_data(1, [loan_hash]),
                      constr_data(0, [constr_data(0, [head_list(borrower)])]),
                    ],
                  ),
                  value_data(
                    insert_value(
                      loan_bytes,
                      id_bytes,
                      supply() - 1,
                      insert_value(
                        pledge_policy,
                        pledge_name,
                        next_pledge,
                        insert_value(
                          policy,
                          name,
                          lookup_value(policy, name, value) - principal,
                          value,
                        ),
                      ),
                    ),
                  ),
                  constr_data(
                    2,
                    [
                      list_data(
                        [
                          id,
                          head_list(lender),
                          head_list(asset),
                          head_list(asset_name),
                          due_,
                          head_list(pledge),
                          b_data(pledge_name),
                          i_data(deadline),
                          i_data(deadline + un_i_data(head_list(grace))),
                        ],
                      ),
                    ],
                  ),
                  none(),
                ],
              ),
            )
      }
      _ -> fail
    }
  }
}
