use aiken/builtin.{
  constr_data, i_data, lookup_value, un_b_data, un_i_data, un_value_data,
}
use vow.{
  Context, Tx, approves, at, both, datum_of, earliest, first, latest, none,
  second,
}

pub type Redeemer {
  Rent(Data, Data, Data, Data, Data)
  Withdraw(Data)
  Extend(Data, Data, Data)
  Expire(Data, Data)
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

pub type State {
  Listed {
    tag: Data,
    owner: Data,
    policy: Data,
    name: Data,
    amount: Data,
    period: Data,
  }
  Rented {
    tag: Data,
    owner: Data,
    policy: Data,
    name: Data,
    amount: Data,
    period: Data,
    renter: Data,
    until: Data,
  }
}

fn as_state(d: Data) -> State {
  let read: fn(Data) -> State = fn(x: State) { x }
  read(d)
}

fn rental(ctx: Context) -> Bool {
  let Context { tx, redeemer, purpose } = ctx
  let Tx { inputs, outputs, withdrawals, validity, signatories, .. } = tx
  let becomes = fn(own, next, party, state) {
    let input = at(inputs, own)
    let out = second(input)
    ( first(input) == first(purpose) )
      |> both(
          at(outputs, next) == constr_data(
            0,
            [
              constr_data(0, [first(first(out)), second(party)]),
              second(out),
              constr_data(2, [state]),
              none(),
            ],
          ),
        )
  }
  let pays = fn(position, to, policy, name, amount) {
    let paid = at(outputs, position)
    ( first(paid) == to )
      |> both(datum_of(paid) == first(purpose))
      |> both(
          un_i_data(amount) <= lookup_value(
            un_b_data(policy),
            un_b_data(name),
            un_value_data(second(paid)),
          ),
        )
  }
  when as_state(first(second(purpose))) is {
    Listed { owner, policy, name, amount, period, .. } ->
      when as_redeemer(redeemer) is {
        Rent(own, next, start, someone, payment) -> {
          let renter = first(at(outputs, someone))
          let start = un_i_data(start)
          pays(payment, owner, policy, name, amount)
            |> both(latest(validity) <= start)
            |> both(start <= earliest(validity) + 86_400_000)
            |> both(
                becomes(
                  own,
                  next,
                  renter,
                  constr_data(
                    1,
                    [
                      own,
                      owner,
                      policy,
                      name,
                      amount,
                      period,
                      renter,
                      i_data(start + un_i_data(period)),
                    ],
                  ),
                ),
              )
        }
        Withdraw(sign) -> approves(withdrawals, signatories, first(owner), sign)
        _ -> fail
      }
    Rented { owner, policy, name, amount, period, renter, until, .. } ->
      when as_redeemer(redeemer) is {
        Expire(own, next) ->
          ( un_i_data(until) <= earliest(validity) )
            |> both(
                becomes(
                  own,
                  next,
                  owner,
                  constr_data(0, [own, owner, policy, name, amount, period]),
                ),
              )
        Extend(own, next, payment) ->
          pays(payment, owner, policy, name, amount)
            |> both(latest(validity) <= un_i_data(until))
            |> both(
                becomes(
                  own,
                  next,
                  renter,
                  constr_data(
                    1,
                    [
                      own,
                      owner,
                      policy,
                      name,
                      amount,
                      period,
                      renter,
                      i_data(un_i_data(until) + un_i_data(period)),
                    ],
                  ),
                ),
              )
        _ -> fail
      }
  }
}

validator listed {
  else(ctx: Context) {
    rental(ctx)
  }
}

validator rented {
  else(ctx: Context) {
    rental(ctx)
  }
}
