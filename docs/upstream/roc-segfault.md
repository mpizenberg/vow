# Draft for roc-lang/roc: a segfault in dev and `--specialize=no` builds

*Not sent.*

Roc 0.1.0, macOS 15, arm64. A program that only uses pure code, apart from reading files and printing,
stops with a segmentation fault.

```sh
git checkout 562ea63
git apply docs/upstream/roc-segfault.patch   # from the current main
roc build src/main.roc --opt=dev --output=vow
./vow play protocols/regulated.vow protocols/regulated.journey   # exit code 139
```

- It happened on every run here, and on some runs only in a build with `--specialize=no`.
- The patch adds a `fold` whose function has a `for` loop that reassigns two `var`s, one of them the
  accumulator, a record of lists and a recursive tag union.
- The value it computes is right: printing it before it is used shows a correct script. If the result
  is not used, nothing crashes. This looks like memory freed too early.
- Written as one `fold` over a flat list, without `var`, the same computation never crashes.
- Not reproduced yet in a small program. Three attempts with the same shape and made-up data ran fine.
