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

The rulings are in [decisions.md](decisions.md). In short:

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
| L11 | A variable that cannot be listed is bounded by what the formula means, not how it is written; unknown where nothing bounds it |
| L12 | A "no" names one failing condition for each rule, and rests only on what shows it to fail |
| L13 | Questions are worked back from the goal, breadth first, remembering goals |
| L14 | Recursion may be removed by meta-rules, each built when a case needs it |
| L15 | An answer that cannot be reached without a contradicted fact is a contradiction |
| L16 | Property tests use a small generator of our own, not a library |
| L17 | The notation is names with arguments, joined by words; sentences may be added |
| L18 | Variables are declared above the rules that use them; an unknown name is refused |
| L19 | What is known is written apart from the theory |
| L20 | A defined relationship with `vivace-mathematics`: apart, one table of words, borrowing by copy ([mathematics.md](mathematics.md)) |
| L21 | A rule's condition may be a "for every" or "for some", in brackets |
| L22 | A theory may mark a fact as only worked out: it is never stated |
| L23 | What is known may add to what was known before; nothing is withdrawn |
| L24 | A date may be counted from another in days: `14 days before d` |

The maintainer accepted the five design choices of the types (rules apart
from constraints; bound variables as positions; `remember` in the strategy;
"not derivable" not checkable alone; simple sorts) on the understanding
that further work will validate them.

## 3. What is built

| File | Holds |
|---|---|
| `lib/logic.ml` | The logic model: sorts, values, symbols (constructor or function), terms, formulas, rules, constraints, theories, queries. Dates counted from others, and the calendar (L24). Bound variables are positions (locally nameless). `forall` and `exists` build with named binders; `equal` ignores bound names; `instantiate`, `substitute`, `free_vars` |
| `lib/interpretation.ml` | What an application knows: listed things per sort, stated facts (positive or negative), function values, open sorts and predicates; and adding what is known to what was known before |
| `lib/strategy.ml` | The adjunct strategy model: order (depth-first, breadth-first, iterative deepening), limits, `remember`; the default for yes-or-no questions |
| `lib/outcome.ml` | Results: derivations (stated, by rule, worked out, not derivable, ruled out rule by rule, from parts, instance, every instance), answers with bindings and assumptions, lazy answer streams, verdicts (true, false, contradiction, unknown with reasons) |
| `lib/check.ml` | The sort checker (R1) for signatures, theories, interpretations, closed formulas and queries |
| `lib/model.ml` | Evaluation. Facts are worked out bottom-up, by strata, then a closed formula is evaluated to a verdict with its derivation and what it rests on |
| `lib/ruling_out.ml` | Why something is not so, rule by rule (L12), for evaluation and search alike |
| `lib/unify.ml` | Unification (R6): occurs check, sorts, and why it fails |
| `lib/search.ml` | Search (R7 to R9): answers to a query one at a time, by resolution over stated facts and rules, under a strategy; tables with `remember`; `Search.verdict`; why a "no" is one, worked out after |
| `lib/confirm.ml` | The checker of derivations (R10), sharing no code with search or evaluation |
| `lib/transform.ml` | Transformations (R12 to R14), each stating what it preserves: simplification, negation normal form, prenex form, Skolemization, clause form, recognizing rules |
| `lib/words.ml` | How a name is written, so that it is read back as that name |
| `lib/show.ml` | Printing formulas, derivations, verdicts and answers for people |
| `lib/notation.ml` | The written notation (L17 to L19): theories, what is known and questions, read and written; requirements §13 |
| `bin/main.ml` | The command `vivace-logic FILE...`: checks what must hold and answers what is asked; requirements §14 |
| `test/cases.ml` | The six acceptance cases of requirements §5, a broken theory, and cases found in review |
| `test/run.ml`, `test/run.expected` | Runs them; the output is pinned |
| `test/generate.ml` | Random cases, and making a failing one smaller (L16) |
| `test/properties.ml` | Properties of every theory, tried on them: search, its strategies and evaluation agree; the checker confirms; transformations keep meaning; what is open is not guessed; an answer rests on all it needs; contradictions are contained; dates come out as if gone through, those counted from others too; a rule with "for every" answers as the same rules written out without it; marking what is only worked out changes no answer; what is known in parts comes to the same as at once; unification; the notation is read back the same |
| `test/command.t` | The command, run; its output is pinned |
| `examples/vivace/` | Vivace's waiting cases, over data from its trials; requirements §15 |
| `examples/passport.logic`, `test/texts/` | A theory as text, with what is known and two questions; texts with faults |

Questions are answered by search (`Search.verdict`, `Search.solve`), working
back from the goal (L13). `Model.build` only checks; `Model.evaluate` derives
everything first, and is for whole models and for cross-checking. On a rule
that never finishes (`endless` in `test/cases.ml`) it does not reach its limit
in reasonable time: ask search instead.

How evaluation works (`lib/model.ml`):

1. Check sorts; load stated facts, functions replaced by their values.
2. Build a dependency graph over signed predicates. Refuse a cycle through
   a condition that reads an absence as false, unless that predicate is
   open.
3. Work out which predicates' absence can be read as false: not open, and
   every rule concluding them can find all its instances.
4. Saturate each component in order, three-valued: a rule instance whose
   conditions are unknown leaves its conclusion unknown.
   Every fact comes first, then what is not known, from nothing up.
   A "for every" or "for some" in a condition (L21) reads each predicate in it
   as helping the condition, or as hindering it, and so has its place in the
   graph.
   Where a fact comes out both true and false, everything is derived again
   without leaning on such facts, noting what can only be reached through
   one (L15).
   Where a fact is shown false only after something was left unknown because
   of it, the components are gone over once more.
   A fact is not known where some rule might show its opposite, but on
   conditions that cannot be worked out.
5. Evaluate the formula, recording a derivation. A fact that is not derived is
   ruled out rule by rule (L12). Where that takes too many steps, only whether
   it can be shown is decided, each pattern being looked at once.
   Quantifiers go through listed things or, where the sort is not listed,
   the things that could affect the answer (L11).

Five of the six acceptance cases evaluate correctly. Appending lists needs
search, which answers it in every direction. Every question evaluation
answers is also put to search, and the two agree. How search works and the
choices made in building it: requirements §9.

## 4. Choices ruled

Nothing is waiting for a ruling. The five choices that were:

| Point | Ruling |
|---|---|
| 4.1 "For every" over dates and numbers | L11 |
| 4.2 What "not derivable" rests on | L12 |
| 4.3 The limit on derived facts | replaced by L13 |
| 4.4 A contradicted fact in a rule's conditions | L15 |
| 4.5 A contradiction in a part that does not decide the whole | L15 |

## 5. Next steps, in order

Done on 2026-12-21: the review fixes, unification and search (R6 to R9),
the checker of derivations (R10), a summary view, and the basic
transformations (R12 to R14). Requirements §9 to §12 say how each was built
and what was chosen; all of it is open to correction.

1. **Meta-rules** (L14), the first when a case needs it.
2. **What Vivace's cases asked for** (requirements §15): decimals are what is
   left, and need a ruling. "For every" in a rule's conditions (L21, §16 there),
   facts that are only worked out (L22, §17), what is known on one day added to
   another's (L23, §18) and dates counted in days (L24, §19) are built.
3. **Search order.** Read a goal with few answers before one with many, so that
   an empty one ends a branch at once. Rules that go from day to day would gain
   too (§6).
4. **Sentences** for predicates in the notation (L17). Vivace's cases are
   stated now, and could be read and written without them.
5. Later: a general prover for full first-order formulas, arithmetic,
   external solvers, rewrite rules as models (waits on
   `vivace-transformations`, L5).

## 6. Known limitations

- A bound is not carried from one variable to another through `d = e`, nor
  worked out from comparisons (`d` between two numbers): both are unknown to
  evaluation. Search settles some of the first.
- Each quantifier inside another multiplies the work of evaluation. Five or more
  over dates, which prenex form readily makes, can take minutes; there is no
  limit on it, as there is on search.
- The command lists facts that are both true and false only among the first 200
  worked out, where a rule concludes something of a thing it builds, or the first
  1,000 where it only counts dates: rules like that can go on for ever. It says
  so.
- Search works back from the goal, so `open(1 day after d) if open(d)` takes it
  into the past for ever when asked of one day. Evaluation then settles it, if the
  rule ends somewhere. Asked for *any* day, search alone answers: the steps it takes
  grow with the square of the days, and 245 of them need more than the 50,000 it
  has unless told otherwise. It says so.
- Days are counted, and nothing else calculated: no days between two dates, no
  weeks, months or years, no sums of numbers.
- Numbers are whole numbers only; text is not ordered.
- Each list sort is declared separately; there are no parametric sorts.
- A constraint is only checked; nothing is derived from it.
- Rules whose conditions use a function symbol, or that have variables of a
  sort not listed and not bound by a fact, are not worked out bottom-up;
  search answers them.
- A rule with a "not", "for every" or "for some" condition has no clause it can
  be read back from.
- Prenex form can turn an answer into unknown: a quantifier over dates is taken
  away from what limits it, and an unknown part comes before a contradicted one
  (L15). It never gives an opposite answer.
- Search leaves unsettled a "for every" over things that are not listed (dates)
  where a rule leads from it back to itself. Evaluation settles it, and the
  command asks evaluation then.
- The random properties cover rules over a few people, and rules and formulas over
  dates, some given by a function; not lists, or constraints.
- `dune build` also runs the tests (the pinned output is part of the
  default target). Use `dune test`, then `dune promote` after reading the
  diff.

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
