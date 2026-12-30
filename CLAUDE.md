# vivace-logic: session notes

Read `docs/status.md` first. It says what this project is, what is built,
what is open and what is next. `docs/requirements.md` holds the
requirements; `docs/decisions.md` the maintainer's rulings.

## Commands

```bash
eval $(opam env --switch=5.3.0)   # if dune is not on the PATH
dune build
dune test                         # the acceptance cases, output pinned, and a few random ones
dune exec test/properties.exe -- --seed 7 --count 1500   # many random ones, about a minute
dune exec vivace-logic -- examples/passport.logic        # run a text; --why, --help
dune fmt                          # format; run before committing
dune promote                      # accept a changed output, after reading the diff
```

## Rules of thumb

- Decisions of goal, scope, semantics or notation are the maintainer's.
  Put the options, their costs and a recommendation; log the ruling in
  `docs/decisions.md` (numbered L1, L2, ...).
- Choices made while building go in the "as built" part of
  `docs/requirements.md`, marked open to correction.
- A requirement and its code change together.
- Expected output of every case is pinned in `test/run.expected`. When it
  changes on purpose, read the diff before promoting.
- After a change to evaluation or search, run the random properties at length,
  over seeds not used before, several at once. The rarest faults so far showed
  once in ten thousand rule sets. Pin what they find in `test/cases.ml`.
- Messages are written for the modeller: they name the element at fault, in
  its own words, and say what would repair it where that is known.
- Vivace (`majodali/vivace`) is the source of test cases and practice, not a
  dependency (L6).
- Mathematics (`majodali/vivace-mathematics`) is a separate project with an
  agreed boundary, words and way of borrowing (L20, `docs/mathematics.md`).
  List copied code in `docs/status.md`, and raise the question of merging when
  §4 of the agreement says so.
