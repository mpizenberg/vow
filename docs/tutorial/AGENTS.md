# Agent instructions for the tutorial

- Read [STYLE.md](STYLE.md) before you write or change a chapter.
- Don't write command outputs by hand. `tests/replay VOW docs/tutorial`, from the root of the repository, runs every
  command and writes what it prints into the chapters. `VOW` is a compiler built from the current source: the
  `vow` at the root may be older.
- The first line of a block says which file it makes. The [README](README.md#before-you-start) has the rules, and
  `tests/replay` follows them. In a `diff`, the lines without `+` must match the original file exactly.
- All chapters share one folder, in order. A file made in one chapter can be used in a later one, so search for its name
  before you change it.
- Chapters refer to each other by number, and sometimes quote each other. After a change, search for `chapter N`, also in
  the other docs.
- After a replay, read the diff. If an output changed, the text around it may be wrong now.
