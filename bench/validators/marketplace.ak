use aiken/builtin.{
  b_data, constr_data, drop_list, head_list, lookup_value, tail_list, un_b_data,
  un_i_data, un_list_data, un_value_data,
}
use vow.{Context, Tx, approves, at, both, datum_of, first, second}

pub type ListingRedeemer {
  Buy { market: Data, pay: Data }
  Favor { sign: Data, pay: Data }
  Owned { sign: Data }
  UnknownListing
}

fn as_listing(d: Data) -> ListingRedeemer {
  let read: fn(Data) -> ListingRedeemer = fn(x: ListingRedeemer) { x }
  read(d)
}

pub type OfferRedeemer {
  Sell { policy: Data, market: Data, pay: Data, name: Data }
  Retract { sign: Data }
  UnknownOffer
}

fn as_offer(d: Data) -> OfferRedeemer {
  let read: fn(Data) -> OfferRedeemer = fn(x: OfferRedeemer) { x }
  read(d)
}

fn market() -> Data {
  let key = fn(hash) { constr_data(0, [b_data(hash)]) }
  constr_data(
    0,
    [
      key(#"f1ae0e0fd10a30c87cddf40349c77f4fa18182e45737c042b4773062"),
      constr_data(
        0,
        [
          constr_data(
            0,
            [key(#"fd0e712ae1bc922ebdcd4f22b9bf4837102241a8db16c35d62ea277e")],
          ),
        ],
      ),
    ],
  )
}

const desk: ByteArray =
  #"4d450342dde411ac4023dd529839b59172eeb28742dffe03e7e3ba1e"

/// At least this much, when the price is multiplied by a share.
fn covers(paid: Int, price: Int, num: Data, den: Data) -> Bool {
  price * un_i_data(num) <= paid * un_i_data(den)
}

/// Everyone in the list gets their share, in outputs that directly follow a marked one. They have no
/// datum, so the payments of two states never overlap.
fn royalties(
  cuts: List<Data>,
  outputs: List<Data>,
  price: Int,
  tokens: fn(Data) -> Int,
) -> Bool {
  when cuts is {
    [] -> True
    [cut, ..rest] -> {
      let paid = head_list(outputs)
      let cut = un_list_data(cut)
      let share = tail_list(cut)
      ( first(paid) == head_list(cut) )
        |> both(vow.third(paid) == constr_data(0, []))
        |> both(
            covers(
              tokens(second(paid)),
              price,
              head_list(share),
              head_list(tail_list(share)),
            ),
          )
        |> both(royalties(rest, tail_list(outputs), price, tokens))
    }
  }
}

fn amount_of(asset: List<Data>) -> fn(Data) -> Int {
  fn(value) {
    lookup_value(
      un_b_data(head_list(asset)),
      un_b_data(head_list(tail_list(asset))),
      un_value_data(value),
    )
  }
}

/// The fee for the market, right after which come the royalties.
fn shares(outputs: List<Data>, price: List<Data>, ref: Data) -> Bool {
  let policy = price
  let rest = tail_list(tail_list(policy))
  let amount = un_i_data(head_list(rest))
  let tokens = amount_of(policy)
  let paid = head_list(outputs)
  ( first(paid) == market() )
    |> both(datum_of(paid) == ref)
    |> both(amount <= tokens(second(paid)) * 50)
    |> both(
        royalties(
          un_list_data(head_list(tail_list(rest))),
          tail_list(outputs),
          amount,
          tokens,
        ),
      )
}

// Datum: tag, seller, price (policy, name, amount), cuts (address, share).
validator listing {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { outputs, withdrawals, signatories, .. } = tx
    let ref = first(purpose)
    let slots = tail_list(un_list_data(first(second(purpose))))
    let price = tail_list(slots)
    let sold = fn(outputs) {
      let paid = head_list(outputs)
      ( first(paid) == head_list(slots) )
        |> both(datum_of(paid) == ref)
        |> both(
            un_i_data(head_list(tail_list(tail_list(price)))) <= amount_of(
              price,
            )(
              second(paid),
            ),
          )
    }
    when as_listing(redeemer) is {
      Buy { market, pay } -> {
        let after = drop_list(un_i_data(pay), outputs)
        sold(after)
          |> both(
              shares(drop_list(un_i_data(market), tail_list(after)), price, ref),
            )
      }
      Favor { sign, pay } -> {
        let after = drop_list(un_i_data(pay), outputs)
        let rest = tail_list(tail_list(price))
        ( un_b_data(at(signatories, sign)) == desk )
          |> both(sold(after))
          |> both(
              royalties(
                un_list_data(head_list(tail_list(rest))),
                tail_list(after),
                un_i_data(head_list(rest)),
                amount_of(price),
              ),
            )
      }
      Owned { sign } ->
        approves(withdrawals, signatories, first(head_list(slots)), sign)
      _ -> fail
    }
  }
}

// Datum: bidder, collection, price (policy, name, amount), cuts (address, share).
validator offer {
  else(ctx: Context) {
    let Context { tx, redeemer, purpose } = ctx
    let Tx { outputs, withdrawals, signatories, .. } = tx
    let ref = first(purpose)
    let slots = un_list_data(first(second(purpose)))
    when as_offer(redeemer) is {
      Sell { policy, market, pay, name } -> {
        let after = drop_list(un_i_data(pay), outputs)
        let paid = head_list(after)
        let collection = tail_list(slots)
        ( policy == head_list(collection) )
          |> both(first(paid) == head_list(slots))
          |> both(datum_of(paid) == ref)
          |> both(amount_of([policy, name])(second(paid)) >= 1)
          |> both(
              shares(
                drop_list(un_i_data(market), tail_list(after)),
                tail_list(collection),
                ref,
              ),
            )
      }
      Retract { sign } ->
        approves(withdrawals, signatories, first(head_list(slots)), sign)
      _ -> fail
    }
  }
}
