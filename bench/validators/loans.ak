use aiken/builtin.{
  append_bytearray, b_data, cons_list, constr_data, drop_list, head_list, i_data,
  insert_value, list_data, lookup_value, tail_list, un_b_data, un_i_data,
  un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Minting, Spending, Tx, approves, as_purpose, at, both, datum_of,
  earliest, first, is_short, latest, none, owner_of, second, second_int, supply,
  third,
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
fn first_bytes(slots) {
  un_b_data(head_list(slots))
}

validator loan {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { inputs, outputs, mint, withdrawals, validity, signatories, .. } = tx
    let ref = first(purpose)
    when as_purpose(purpose) is {
      Minting ->
        vow.minting(
          inputs,
          outputs,
          mint,
          ref,
          redeemer,
          fn(own, id, out, slots, hints) {
            let lender = tail_list(slots)
            let asset = tail_list(lender)
            let due = tail_list(tail_list(asset))
            let pledge = tail_list(due)
            let pledge_name = tail_list(pledge)
            // This also proves that the address shows a real owner.
            approves(
              withdrawals,
              signatories,
              owner_of(out),
              head_list(hints()),
            )
              |> both(is_short(asset))
              |> both(is_short(tail_list(asset)))
              |> both(is_short(pledge))
              |> both(is_short(pledge_name))
              |> both(
                  head_list(lender) == first(
                    at(outputs, head_list(tail_list(hints()))),
                  ),
                )
              |> both(
                  lookup_value(
                    un_b_data(own),
                    un_b_data(id),
                    un_value_data(second(out)),
                  ) + 1 == supply(),
                )
              // The name of a claim is a hash that no other token has.
              |> both(head_list(pledge_name) != id)
              |> both(un_i_data(head_list(due)) >= 1)
              |> both(un_i_data(head_list(tail_list(pledge_name))) >= 0)
              |> both(
                  un_i_data(head_list(tail_list(tail_list(pledge_name)))) >= 0,
                )
          },
        )
      Spending -> {
        let datum = second(purpose)
        let index = first(redeemer)
        let input = at(inputs, index)
        let out = second(input)
        let id = un_list_data(first(datum))
        let lender = tail_list(id)
        let asset = tail_list(lender)
        let asset_name = tail_list(asset)
        let pledge = tail_list(tail_list(asset_name))
        let deadline = tail_list(tail_list(pledge))
        let bonds = lookup_value(
          un_b_data(first(first(first(out)))),
          first_bytes(id),
          _,
        )
        let value = un_value_data(second(out))
        let held = bonds(value)
        let due = un_i_data(head_list(tail_list(asset_name)))
        let after = fn(slots) {
          earliest(validity) >= un_i_data(head_list(slots))
        }
        // The claims that this state still holds and those returned disappear.
        let ends = fn(returned) {
          bonds(un_value_data(mint)) + held + returned == 0
        }
        let signed = fn(position) {
          approves(withdrawals, signatories, owner_of(out), position)
        }
        let pays = fn(position, to) {
          let paid = at(outputs, position)
          if ( first(paid) == to ) |> both(datum_of(paid) == ref) {
            un_value_data(second(paid))
          } else {
            fail
          }
        }
        let repays = fn(least, sign, payment) {
          signed(sign)
            |> both(latest(validity) <= un_i_data(head_list(deadline)))
            |> both(
                least <= lookup_value(
                  first_bytes(asset),
                  first_bytes(asset_name),
                  pays(payment, head_list(lender)),
                ),
              )
        }
        let becomes = fn(value, slots) {
          at(outputs, second(redeemer)) == constr_data(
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
          // Only the genuine state keeps most claims.
          |> both(supply() - held <= held)
          |> both(
              when as_redeemer(redeemer) is {
                Pay -> {
                  let next = at(outputs, second(redeemer))
                  let next_due_ = head_list(
                    drop_list(4, un_list_data(datum_of(next))),
                  )
                  let next_due = un_i_data(next_due_)
                  let policy = first_bytes(pledge)
                  let name = first_bytes(tail_list(pledge))
                  let next_pledge = lookup_value(
                    policy,
                    name,
                    un_value_data(second(next)),
                  )
                  repays(due - next_due, third(redeemer), vow.fourth(redeemer))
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
                Settle ->
                  repays(due, second(redeemer), third(redeemer))
                    |> both(ends(0))
                Assign -> {
                  let next = at(outputs, second(redeemer))
                  let to = head_list(tail_list(un_list_data(datum_of(next))))
                  ( bonds(pays(third(redeemer), to)) >= 1 )
                    |> both(becomes(second(out), cons_list(to, asset)))
                }
                Seize -> after(deadline) |> both(ends(1))
                Unlock ->
                  signed(second(redeemer))
                    |> both(after(tail_list(deadline)))
                    |> both(ends(0))
                _ -> fail
              },
            )
      }
    }
  }
}

pub type Choice {
  Cancel(Data)
  Accept(Data, Data, Data, Data, Data, Data)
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
      Accept(own, next, sign, start_, choice, payment) -> {
        let loan_bytes = un_b_data(loan_hash)
        let borrower = tail_list(lender)
        let asset = tail_list(borrower)
        let asset_name = tail_list(asset)
        let principal_ = tail_list(asset_name)
        let num = tail_list(principal_)
        let den = tail_list(num)
        let pledges = tail_list(den)
        let grace = tail_list(tail_list(pledges))
        let pledge = un_list_data(
          head_list(
            drop_list(un_i_data(choice), un_list_data(head_list(pledges))),
          ),
        )
        let pledge_num = tail_list(tail_list(pledge))
        let pledge_den = second_int(pledge_num)
        let input = at(inputs, own)
        let next = at(outputs, next)
        let paid = at(outputs, payment)
        let next_slots = un_list_data(datum_of(next))
        let id = head_list(next_slots)
        let due_ = head_list(drop_list(4, next_slots))
        let due = un_i_data(due_)
        let start = un_i_data(start_)
        let deadline = start + un_i_data(head_list(tail_list(pledges)))
        let principal = un_i_data(head_list(principal_))
        let den = un_i_data(head_list(den))
        let value = un_value_data(second(second(input)))
        let policy = first_bytes(asset)
        let name = first_bytes(asset_name)
        let pledge_policy = first_bytes(pledge)
        let pledge_name = first_bytes(tail_list(pledge))
        let id_bytes = un_b_data(id)
        let next_pledge = lookup_value(
          pledge_policy,
          pledge_name,
          un_value_data(second(next)),
        )
        signed(head_list(borrower), sign)
          |> both(
              append_bytearray(policy, name) != append_bytearray(
                pledge_policy,
                pledge_name,
              ),
            )
          |> both(first(input) == ref)
          |> both(id_bytes == vow.id_from(ref))
          |> both(first(paid) == head_list(lender))
          |> both(datum_of(paid) == ref)
          |> both(latest(validity) <= un_i_data(head_list(tail_list(grace))))
          |> both(earliest(validity) >= start)
          |> both(start >= 0)
          |> both(pledge_den >= 1)
          |> both(due >= 1)
          |> both(principal * ( un_i_data(head_list(num)) + den ) <= due * den)
          |> both(
              principal * un_i_data(head_list(pledge_num)) <= (
                next_pledge - lookup_value(pledge_policy, pledge_name, value)
              ) * pledge_den,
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
      Cancel(sign) -> signed(first(head_list(lender)), sign)
      _ -> fail
    }
  }
}
