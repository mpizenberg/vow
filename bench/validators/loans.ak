use aiken/builtin.{
  b_data, cons_list, constr_data, drop_list, head_list, i_data, insert_value,
  list_data, lookup_value, tail_list, un_b_data, un_constr_data, un_i_data,
  un_list_data, un_value_data, value_data,
}
use vow.{approves, at, earliest, fields, latest, supply, tag}

// Datum: id, lender, asset (policy, name), due, pledge (policy, name), deadline, release.
// The borrower is the staking part of the address.
validator loan {
  mint(plan: Data, own: ByteArray, tx: Data) {
    vow.minting(
      plan,
      own,
      tx,
      fn(id, out, slots) {
        expect [name, _, _, _, due, _, _, deadline, release] = slots
        expect [_] = fields(head_list(tail_list(fields(head_list(out)))))
        and {
          un_b_data(name) == id,
          un_i_data(due) >= 1,
          un_i_data(deadline) >= 0,
          un_i_data(release) >= 0,
        }
      },
    )
  }

  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    expect  
        [
          name, lender, policy, asset, due_data, pledge_policy, pledge_name,
          deadline, release,
        ]
      = un_list_data(datum)
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let position = un_i_data(head_list(redeemer.2nd))
    let input = fields(
      head_list(drop_list(position, un_list_data(head_list(info)))),
    )
    let out = fields(head_list(tail_list(input)))
    let address = head_list(out)
    let address_parts = fields(address)
    let borrower = head_list(
      fields(head_list(fields(head_list(tail_list(address_parts))))),
    )
    let own = un_b_data(head_list(fields(head_list(address_parts))))
    let id = un_b_data(name)
    let after_value = tail_list(out)
    let value = un_value_data(head_list(after_value))
    let info2 = tail_list(tail_list(info))
    let outputs = un_list_data(head_list(info2))
    // The claims that this state still holds and those returned disappear.
    let ends = fn(returned: Int) {
      lookup_value(
        own,
        id,
        un_value_data(head_list(tail_list(tail_list(info2)))),
      ) == -(lookup_value(own, id, value) + returned)
    }
    let due = un_i_data(due_data)
    if head_list(input) == ref {
      if redeemer.1st <= 1 {
        let sign = tail_list(redeemer.2nd)
        let paid = fields(at(outputs, head_list(tail_list(sign))))
        let paid2 = tail_list(paid)
        let received = lookup_value(
          un_b_data(policy),
          un_b_data(asset),
          un_value_data(head_list(paid2)),
        )
        and {
          approves(info, borrower, head_list(sign)),
          latest(info) <= un_i_data(deadline),
          head_list(paid) == lender,
          head_list(tail_list(paid2)) == tag(ref),
          if redeemer.1st == 0 {
            let next = head_list(drop_list(position, outputs))
            let next2 = tail_list(fields(next))
            let next_due_data = head_list(
              drop_list(
                4,
                un_list_data(head_list(fields(head_list(tail_list(next2))))),
              ),
            )
            let next_due = un_i_data(next_due_data)
            let pledge_policy_bytes = un_b_data(pledge_policy)
            let pledge_name_bytes = un_b_data(pledge_name)
            let next_pledge = lookup_value(
              pledge_policy_bytes,
              pledge_name_bytes,
              un_value_data(head_list(next2)),
            )
            and {
              next_due >= 1,
              next_due < due,
              due - next_due <= received,
              next_due * lookup_value(
                pledge_policy_bytes,
                pledge_name_bytes,
                value,
              ) <= next_pledge * due,
              next == constr_data(
                0,
                [
                  address,
                  value_data(
                    insert_value(
                      pledge_policy_bytes,
                      pledge_name_bytes,
                      next_pledge,
                      value,
                    ),
                  ),
                  constr_data(
                    2,
                    [
                      list_data(
                        [
                          name, lender, policy, asset, next_due_data,
                          pledge_policy, pledge_name, deadline, release,
                        ],
                      ),
                    ],
                  ),
                  constr_data(1, []),
                ],
              ),
            }
          } else {
            and {
              due <= received,
              ends(0),
            }
          },
        }
      } else if redeemer.1st == 2 {
        let next = head_list(drop_list(position, outputs))
        let to = head_list(
          tail_list(
            un_list_data(
              head_list(fields(head_list(tail_list(tail_list(fields(next)))))),
            ),
          ),
        )
        let paid = fields(at(outputs, head_list(tail_list(redeemer.2nd))))
        let paid2 = tail_list(paid)
        and {
          head_list(paid) == to,
          head_list(tail_list(paid2)) == tag(ref),
          lookup_value(own, id, un_value_data(head_list(paid2))) >= 1,
          next == constr_data(
            0,
            cons_list(
              address,
              cons_list(
                head_list(after_value),
                [
                  constr_data(
                    2,
                    [
                      list_data(
                        [
                          name, to, policy, asset, due_data, pledge_policy,
                          pledge_name, deadline, release,
                        ],
                      ),
                    ],
                  ),
                  constr_data(1, []),
                ],
              ),
            ),
          ),
        }
      } else if redeemer.1st == 3 {
        and {
          earliest(info) >= un_i_data(deadline),
          ends(1),
        }
      } else {
        and {
          redeemer.1st == 4,
          approves(info, borrower, head_list(tail_list(redeemer.2nd))),
          earliest(info) >= un_i_data(release),
          ends(0),
        }
      }
    } else {
      fail
    }
  }

  else(_) {
    fail
  }
}

// Datum: lender, borrower, principal (policy, name, amount), interest (num, den), pledges, term,
// grace, until.
validator offer(loan_hash: ByteArray) {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    if redeemer.1st == 0 {
      approves(
        info,
        head_list(fields(head_list(un_list_data(datum)))),
        head_list(redeemer.2nd),
      )
    } else {
      expect  
          [
            lender, borrower, policy, asset, principal, num, den, pledges, term,
            grace, until,
          ]
        = un_list_data(datum)
      expect [position, sign, start, choice, payment] = redeemer.2nd
      expect [pledge_policy,
            pledge_name,
            pledge_num,
            pledge_den] = un_list_data(at(un_list_data(pledges), choice))
      let input = fields(at(un_list_data(head_list(info)), position))
      let value = un_value_data(
        head_list(tail_list(fields(head_list(tail_list(input))))),
      )
      let outputs = un_list_data(head_list(tail_list(tail_list(info))))
      let paid = fields(at(outputs, payment))
      let paid2 = tail_list(paid)
      let next = at(outputs, position)
      let next2 = tail_list(fields(next))
      let next_slots = un_list_data(
        head_list(fields(head_list(tail_list(next2)))),
      )
      let id = head_list(next_slots)
      let id_bytes = un_b_data(id)
      let due = head_list(drop_list(4, next_slots))
      let start = un_i_data(start)
      let deadline = start + un_i_data(term)
      let principal = un_i_data(principal)
      let den = un_i_data(den)
      let policy_bytes = un_b_data(policy)
      let asset_bytes = un_b_data(asset)
      let pledge_policy_bytes = un_b_data(pledge_policy)
      let pledge_name_bytes = un_b_data(pledge_name)
      let next_pledge = lookup_value(
        pledge_policy_bytes,
        pledge_name_bytes,
        un_value_data(head_list(next2)),
      )
      and {
        redeemer.1st == 1,
        head_list(input) == ref,
        approves(info, borrower, sign),
        latest(info) <= un_i_data(until),
        earliest(info) >= start,
        start >= 0,
        un_i_data(due) >= 1,
        un_i_data(due) * den >= principal * ( un_i_data(num) + den ),
        (
          next_pledge - lookup_value(
            pledge_policy_bytes,
            pledge_name_bytes,
            value,
          )
        ) * un_i_data(pledge_den) >= principal * un_i_data(pledge_num),
        head_list(paid) == lender,
        head_list(tail_list(paid2)) == tag(ref),
        lookup_value(loan_hash, id_bytes, un_value_data(head_list(paid2))) >= 1,
        next == constr_data(
          0,
          [
            constr_data(
              0,
              [
                constr_data(1, [b_data(loan_hash)]),
                constr_data(0, [constr_data(0, [borrower])]),
              ],
            ),
            value_data(
              insert_value(
                loan_hash,
                id_bytes,
                supply - 1,
                insert_value(
                  pledge_policy_bytes,
                  pledge_name_bytes,
                  next_pledge,
                  insert_value(
                    policy_bytes,
                    asset_bytes,
                    lookup_value(policy_bytes, asset_bytes, value) - principal,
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
                    lender,
                    policy,
                    asset,
                    due,
                    pledge_policy,
                    pledge_name,
                    i_data(deadline),
                    i_data(deadline + un_i_data(grace)),
                  ],
                ),
              ],
            ),
            constr_data(1, []),
          ],
        ),
      }
    }
  }

  else(_) {
    fail
  }
}
