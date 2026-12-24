use aiken/builtin.{
  constr_data, head_list, i_data, insert_value, list_data, lookup_value,
  tail_list, un_b_data, un_constr_data, un_i_data, un_list_data, un_value_data,
  value_data,
}
use vow.{approves, at, earliest, fields, latest, tag}

/// The output at the given position pays at least an amount to someone, on behalf of `ref`.
fn pays(
  info: List<Data>,
  position: Data,
  to: Data,
  policy: Data,
  name: Data,
  amount: Int,
  ref: Data,
) -> Bool {
  let outputs = un_list_data(head_list(tail_list(tail_list(info))))
  let paid = fields(at(outputs, position))
  let after_address = tail_list(paid)
  and {
    head_list(paid) == to,
    head_list(tail_list(after_address)) == tag(ref),
    amount <= lookup_value(
      un_b_data(policy),
      un_b_data(name),
      un_value_data(head_list(after_address)),
    ),
  }
}

// Datum: seller, price (policy, name, amount).
validator sale {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    let slots = un_list_data(datum)
    let seller = head_list(slots)
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let hint = head_list(redeemer.2nd)
    if redeemer.1st == 0 {
      let policy = tail_list(slots)
      let name = tail_list(policy)
      pays(
        info,
        hint,
        seller,
        head_list(policy),
        head_list(name),
        un_i_data(head_list(tail_list(name))),
        ref,
      )
    } else {
      and {
        redeemer.1st == 1,
        approves(info, head_list(fields(seller)), hint),
      }
    }
  }

  else(_) {
    fail
  }
}

// Datum: bidder, item (policy, name), price (policy, name, amount).
validator bid {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    let slots = un_list_data(datum)
    let bidder = head_list(slots)
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let hint = head_list(redeemer.2nd)
    if redeemer.1st == 0 {
      let policy = tail_list(slots)
      pays(
        info,
        hint,
        bidder,
        head_list(policy),
        head_list(tail_list(policy)),
        1,
        ref,
      )
    } else {
      and {
        redeemer.1st == 1,
        approves(info, head_list(fields(bidder)), hint),
      }
    }
  }

  else(_) {
    fail
  }
}

// Datum: seller, bidder, price (policy, name, amount), deadline.
validator reserved {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    let slots = un_list_data(datum)
    let seller = head_list(slots)
    let after_seller = tail_list(slots)
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let sign = head_list(redeemer.2nd)
    let policy = tail_list(after_seller)
    let name = tail_list(policy)
    let amount = tail_list(name)
    if redeemer.1st == 0 {
      and {
        approves(info, head_list(fields(head_list(after_seller))), sign),
        pays(
          info,
          head_list(tail_list(redeemer.2nd)),
          seller,
          head_list(policy),
          head_list(name),
          un_i_data(head_list(amount)),
          ref,
        ),
      }
    } else {
      and {
        redeemer.1st == 1,
        approves(info, head_list(fields(seller)), sign),
        earliest(info) >= un_i_data(head_list(tail_list(amount))),
      }
    }
  }

  else(_) {
    fail
  }
}

// Datum: bidder, item (policy, name), price (policy, name, amount), until, deadline.
validator pledge(reserved_hash: ByteArray) {
  spend(datum: Option<Data>, redeemer: Data, ref: Data, tx: Data) {
    expect Some(datum) = datum
    let info = fields(tx)
    let redeemer = un_constr_data(redeemer)
    let hint = head_list(redeemer.2nd)
    if redeemer.1st == 0 {
      expect  
          [
            bidder, policy, name, price_policy, price_name, price, until,
            deadline,
          ]
        = un_list_data(datum)
      let input = fields(at(un_list_data(head_list(info)), hint))
      let value = un_value_data(
        head_list(tail_list(fields(head_list(tail_list(input))))),
      )
      let next = at(un_list_data(head_list(tail_list(tail_list(info)))), hint)
      let seller = head_list(
        un_list_data(
          head_list(fields(head_list(tail_list(tail_list(fields(next)))))),
        ),
      )
      let policy = un_b_data(policy)
      let name = un_b_data(name)
      and {
        head_list(input) == ref,
        latest(info) <= un_i_data(until),
        next == constr_data(
          0,
          [
            constr_data(
              0,
              [
                constr_data(1, [builtin.b_data(reserved_hash)]),
                head_list(tail_list(fields(seller))),
              ],
            ),
            value_data(
              insert_value(
                policy,
                name,
                lookup_value(policy, name, value) + 1,
                value,
              ),
            ),
            constr_data(
              2,
              [
                list_data(
                  [seller, bidder, price_policy, price_name, price, deadline],
                ),
              ],
            ),
            constr_data(1, []),
          ],
        ),
      }
    } else {
      and {
        redeemer.1st == 1,
        approves(info, head_list(fields(head_list(un_list_data(datum)))), hint),
      }
    }
  }

  else(_) {
    fail
  }
}
