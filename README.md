# vivace-logic

A prototype of a formal logic metamodel for
[Vivace](https://github.com/majodali/vivace): logical expressions that can be
constructed, evaluated, solved and transformed, with the capabilities of
logic programming (unification, depth- and breadth-first search). Standalone,
in OCaml.

| | |
|---|---|
| [docs/status.md](docs/status.md) | Where the work stands and what is next. Read first |
| [docs/requirements.md](docs/requirements.md) | Purpose, requirements, acceptance cases, what was built |
| [docs/decisions.md](docs/decisions.md) | The maintainer's rulings, L1 onward |
| [docs/mathematics.md](docs/mathematics.md) | How this project and `vivace-mathematics` relate |

## Build

Requires OCaml 5.3 and opam.

```bash
opam install . --deps-only --with-test
dune build
dune test
```

## Try it

```bash
dune exec vivace-logic -- examples/passport.logic
```

Checks what must hold and answers what is asked. `--why` shows why for every
answer; `--help` lists the rest. The notation is described in
[docs/requirements.md](docs/requirements.md) §13.
