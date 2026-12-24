use aiken/builtin.{
  head_list, lookup_value, tail_list, un_b_data, un_i_data, un_list_data,
  un_value_data,
}
use vow.{Context, Tx, approves, at, datum_of, earliest, first, latest, second}

pub type Redeemer {
  Buy
  Late
  Cancel
  Unknown
}

fn as_redeemer(d: Data) -> Redeemer {
  let read: fn(Data) -> Redeemer = fn(x: Redeemer) { x }
  read(d)
}

// Datum: seller, asset (policy, name), high, low, start, length.
validator lot {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { outputs, withdrawals, validity, signatories, .. } = tx
    let seller = un_list_data(first(second(purpose)))
    let policy = tail_list(seller)
    let name = tail_list(policy)
    let high = tail_list(name)
    let low = tail_list(high)
    let start = tail_list(low)
    let paid = fn() {
      let paid = at(outputs, first(redeemer))
      expect first(paid) == head_list(seller)
      expect datum_of(paid) == first(purpose)
      lookup_value(
        un_b_data(head_list(policy)),
        un_b_data(head_list(name)),
        un_value_data(second(paid)),
      )
    }
    let length = un_i_data(head_list(tail_list(start)))
    let start = un_i_data(head_list(start))
    when as_redeemer(redeemer) is {
      Buy -> {
        let high = un_i_data(head_list(high))
        let low = un_i_data(head_list(low))
        let now = latest(validity)
        // Multiplied by the length, so that nothing is rounded.
        expect now <= start + length
        expect earliest(validity) >= start
        length * ( high - paid() ) <= ( high - low ) * ( now - start )
      }
      Late -> {
        expect earliest(validity) >= start + length
        paid() >= un_i_data(head_list(low))
      }
      Cancel ->
        approves(
          withdrawals,
          signatories,
          first(head_list(seller)),
          first(redeemer),
        )
      _ -> fail
    }
  }
}
