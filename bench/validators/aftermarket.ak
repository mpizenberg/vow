use aiken/builtin.{
  cons_list, constr_data, head_list, insert_value, list_data, lookup_value,
  tail_list, un_b_data, un_i_data, un_list_data, un_value_data, value_data,
}
use vow.{
  Context, Tx, approves, at, datum_of, earliest, first, latest, none, second,
  third,
}

/// `Trade` is what the state is for, `Withdraw` is what its owner can always or later do.
pub type Redeemer {
  Trade(Data)
  Withdraw
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

/// The output at the given position pays at least an amount to someone, on behalf of `ref`.
fn pays(
  outputs,
  position,
  to: Data,
  asset: List<Data>,
  amount: Int,
  ref: Data,
) -> Bool {
  let paid = at(outputs, position)
  expect first(paid) == to
  expect datum_of(paid) == ref
  amount <= lookup_value(
    un_b_data(head_list(asset)),
    un_b_data(head_list(tail_list(asset))),
    un_value_data(second(paid)),
  )
}

// Datum: tag, seller, price (policy, name, amount).
validator sale {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { outputs, withdrawals, signatories, .. } = tx
    let slots = tail_list(un_list_data(first(datum)))
    when as_redeemer(redeemer) is {
      Trade(_) -> {
        let policy = tail_list(slots)
        pays(
          outputs,
          first(redeemer),
          head_list(slots),
          policy,
          un_i_data(head_list(tail_list(tail_list(policy)))),
          ref,
        )
      }
      Withdraw ->
        approves(
          withdrawals,
          signatories,
          first(head_list(slots)),
          first(redeemer),
        )
      _ -> fail
    }
  }
}

// Datum: bidder, item (policy, name), price (policy, name, amount).
validator bid {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { outputs, withdrawals, signatories, .. } = tx
    let slots = un_list_data(first(datum))
    when as_redeemer(redeemer) is {
      Trade(_) -> {
        let policy = tail_list(slots)
        pays(outputs, first(redeemer), head_list(slots), policy, 1, ref)
      }
      Withdraw ->
        approves(
          withdrawals,
          signatories,
          first(head_list(slots)),
          first(redeemer),
        )
      _ -> fail
    }
  }
}

// Datum: tag, seller, bidder, price (policy, name, amount), deadline.
validator reserved {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { outputs, withdrawals, validity, signatories, .. } = tx
    let seller = tail_list(un_list_data(first(datum)))
    let policy = tail_list(tail_list(seller))
    let name = tail_list(policy)
    let amount = tail_list(name)
    let signed = fn(who) {
      approves(withdrawals, signatories, first(head_list(who)), first(redeemer))
    }
    when as_redeemer(redeemer) is {
      Trade(_) -> {
        expect signed(tail_list(seller))
        pays(
          outputs,
          second(redeemer),
          head_list(seller),
          policy,
          un_i_data(head_list(amount)),
          ref,
        )
      }
      Withdraw -> {
        expect earliest(validity) >= un_i_data(head_list(tail_list(amount)))
        signed(seller)
      }
      _ -> fail
    }
  }
}

// Datum: bidder, item (policy, name), price (policy, name, amount), until, deadline.
validator pledge(reserved_hash: Data) {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let ref = first(purpose)
    let datum = second(purpose)
    let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
    let bidder = un_list_data(first(datum))
    when as_redeemer(redeemer) is {
      Trade(own) -> {
        let input = at(inputs, own)
        let next = at(outputs, second(redeemer))
        let seller = first(at(outputs, third(redeemer)))
        let policy = tail_list(bidder)
        let name = tail_list(policy)
        let price = tail_list(name)
        let price_name = tail_list(price)
        let amount = tail_list(price_name)
        let end = tail_list(amount)
        let value = un_value_data(second(second(input)))
        let policy = un_b_data(head_list(policy))
        let name = un_b_data(head_list(name))
        expect first(input) == ref
        expect latest(validity) <= un_i_data(head_list(end))
        next == constr_data(
          0,
          [
            constr_data(0, [constr_data(1, [reserved_hash]), second(seller)]),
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
                  cons_list(
                    own,
                    cons_list(
                      seller,
                      cons_list(
                        head_list(bidder),
                        cons_list(
                          head_list(price),
                          cons_list(
                            head_list(price_name),
                            cons_list(head_list(amount), tail_list(end)),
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
        )
      }
      Withdraw ->
        approves(
          withdrawals,
          signatories,
          first(head_list(bidder)),
          first(redeemer),
        )
      _ -> fail
    }
  }
}
