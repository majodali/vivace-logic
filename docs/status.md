# Status and next steps

Written 2026-12-21, to hand the project over to a new session. Keep it
current: it is the first thing a session reads.

## 1. What this project is

A formal model of first-order logic in which expressions are constructed,
evaluated, solved and transformed, prototyped in OCaml. It is a spinoff of
[Vivace](https://github.com/majodali/vivace), the model-driven tier of
Allegro. The first purpose is a logic core in which Vivace's metamodels can
state their rules. It is to grow into a general-purpose logic language with
logic programming's capabilities: unification, and depth- or breadth-first
search for solutions (L1).

It is standalone: no code passes between it and Vivace (L6). Vivace supplies
the first test cases and its working practice.

### Why Vivace needs it

Vivace has two small logic fragments, `lib/condition.ml` (and/or over
facts, three-valued) and `lib/expr.ml` (expressions over records), with no
variables, quantifiers, rules or inference. Its decision D10 reserved "full
predicate expressions, quantifiers, inference" for a logic domain; D31
paused all reasoning about facts until there are data and logic metamodels.
Cases waiting there, from its `docs/findings.md`: "every bed is dug and
sown" (F62), "the confirmer is not the finisher" (F15), "at most one" as an
ordinary rule (H7), derived facts kept apart from stated ones (F21), one
expression model for every reader (H12).

### Practice carried over from Vivace

- No solver is trusted: an answer carries a derivation that can be checked.
- Every result says what it rests on: what was decided, and what assumed.
- A text or input with two readings is refused, never resolved in silence.
- The model comes before any notation. Host code first; a model of a part
  of it when the need shows.
- The maintainer rules on semantics and notation; options are put with
  costs and a recommendation.

## 2. What has been ruled

The ten rulings are in [decisions.md](decisions.md). In short:

| | Ruling |
|---|---|
| L1 | Core first; general purpose later |
| L2 | First-order logic; Horn clauses are the part solved by running |
| L3 | What cannot be proved is unknown; the application may take it further |
| L4 | Search strategy is an adjunct model, not part of the logic model |
| L5 | Basic transformations here; wider ones wait on `vivace-transformations` |
| L6 | Standalone prototype in OCaml |
| L7 | Completeness is never part of a theory. For now all domains are finite and all knowledge complete |
| L8 | Different constants are different things, unless declared otherwise |
| L9 | A rule may conclude a negative; contradictions are checked for |
| L10 | An interpretation may mark a sort or predicate open |

The maintainer accepted the five design choices of the types (rules apart
from constraints; bound variables as positions; `remember` in the strategy;
"not derivable" not checkable alone; simple sorts) on the understanding
that further work will validate them.

## 3. What is built

| File | Holds |
|---|---|
| `lib/logic.ml` | The logic model: sorts, values, symbols (constructor or function), terms, formulas, rules, constraints, theories, queries. Bound variables are positions (locally nameless). `forall` and `exists` build with named binders; `equal` ignores bound names; `instantiate`, `substitute`, `free_vars` |
| `lib/interpretation.ml` | What an application knows: listed things per sort, stated facts (positive or negative), function values, open sorts and predicates |
| `lib/strategy.ml` | The adjunct strategy model: order (depth-first, breadth-first, iterative deepening), limits, `remember`. **Types only; nothing uses them yet** |
| `lib/outcome.ml` | Results: derivations (stated, by rule, worked out, not derivable, from parts, instance, every instance), answers with bindings and assumptions, lazy answer streams, verdicts (true, false, contradiction, unknown with reasons) |
| `lib/check.ml` | The sort checker (R1) for signatures, theories, interpretations, closed formulas and queries |
| `lib/model.ml` | Evaluation. Facts are worked out bottom-up, by strata, then a closed formula is evaluated to a verdict with its derivation and what it rests on |
| `lib/show.ml` | Printing formulas, derivations and verdicts for people |
| `test/cases.ml` | The six acceptance cases of requirements §5, plus a broken theory |
| `test/run.ml`, `test/run.expected` | Runs them; the output is pinned |

How evaluation works (`lib/model.ml`):

1. Check sorts; load stated facts, functions replaced by their values.
2. Build a dependency graph over signed predicates. Refuse a cycle through
   a condition that reads an absence as false, unless that predicate is
   open.
3. Work out which predicates' absence can be read as false: not open, and
   every rule concluding them can find all its instances.
4. Saturate each component in order, three-valued: a rule instance whose
   conditions are unknown leaves its conclusion unknown.
5. Evaluate the formula, Kleene-style, recording a derivation.
   Quantifiers go through listed things, or through the candidates of a
   guard where the sort is not listed.

Five of the six acceptance cases evaluate correctly. Appending lists needs
search, and comes back unknown.

## 4. Open, awaiting the maintainer's view

The choices made in building, listed in requirements §8 as open to
correction. The maintainer has not yet commented on them:

1. Quantifiers over sorts that are not listed (dates, numbers) are tried
   only on the candidates of a guard. Without a guard the answer is unknown.
2. "Not derivable" rests on the completeness of the predicate and of
   everything its rules read; all are listed.
3. If the limit on derived facts is reached, no absence anywhere is read
   as false.
4. Inside a rule's conditions, a fact that is both true and false counts as
   true. The contradiction shows only when asked about, or in
   `Model.contradictions`.

## 5. Next steps, in order

1. **Unification and search** (R6 to R9). The maintainer was asked whether
   to start on these. They are what queries with variables and the append
   case need.
   - Unification of terms with the occurs check, respecting sorts. A failure
     says why (a clash of constructors, a variable inside itself, sorts).
     Function-role symbols do not unify by structure; they are evaluated,
     or the condition is left unknown.
   - Resolution over rules for a `Logic.query`, driven by a
     `Strategy.t`, giving `Outcome.answers` one at a time.
     Answers may keep variables.
   - `remember`: tabling, so that a goal met again inside itself (the
     ancestor cycle) ends, and a search can cover everything.
   - Only a search that covered everything may give "false" (R9), and then
     only where knowledge is complete (L7). One stopped by a limit says so.
   - A negative condition is tried only once its variables are bound. Stated
     facts and the bottom-up model of `lib/model.ml` should be usable as
     the base the search reads.
   - Acceptance: append run in every direction (`Cases.splits` gives the
     three splits of [ana, ben]); ancestors with depth-first, breadth-first
     and `remember`; search and evaluation agreeing on the other cases
     (Vivace's charter asks for cross-checks where two methods can answer).
2. **The derivation checker** (R10). A small checker, sharing no code with
   the search, that confirms a derivation against the theory and
   interpretation. "Not derivable" is the one step it cannot confirm alone.
3. **A summary view of derivations.** A true "for every" over three sorts
   gives about 30 lines for eight cases.
4. **Transformations** (R12 to R14): simplification, negation normal form,
   prenex form, Skolemization, clause form, recognizing rules. Each states
   what it preserves: evaluation, equivalence or satisfiability. Types for
   a transformation are not drafted.
5. Later: a written notation (with a round-trip property test, R3), a
   general prover for full first-order formulas, arithmetic, external
   solvers.

## 6. Known limitations

- Numbers are whole numbers only; text is not ordered.
- Each list sort is declared separately; there are no parametric sorts.
- A constraint is only checked; nothing is derived from it.
- Rules whose conditions use a function symbol, or that have variables of a
  sort not listed and not bound by a fact, are not worked out bottom-up.
- Contradictions within rule conditions are not raised (§4, point 4).
- No property tests yet; the project has no dependency beyond OCaml and dune.

## 7. Environment

OCaml 5.3 and dune 3.16 or later; no other dependencies. Locally the opam
switch is `5.3.0`. In a fresh environment:

```bash
opam init -y --disable-sandboxing   # if opam has no root yet
opam switch create 5.3.0 -y         # if there is no OCaml 5.3 switch
eval $(opam env --switch=5.3.0)
opam install . --deps-only --with-test -y
dune build && dune test
```

CI (`.github/workflows/ci.yml`) builds and tests on every push.
