# The logic metamodel: purpose and requirements

> Status: draft for discussion, 2026-12-20. What has been ruled is in
> [decisions.md](decisions.md). What is marked *proposed* has not.

## 1. Purpose

A formal model of logic in which expressions can be constructed,
evaluated, solved and transformed. It is first a core that other Vivace
metamodels can state their rules in. It is to grow into a
general-purpose logic language, which the core cases will themselves
come to need (L1).

It is a standalone prototype in OCaml. It depends on nothing in Vivace,
and takes its first test cases from there (L6).

## 2. The parts

| Part | Holds | Knows nothing of |
|---|---|---|
| **Logic model** | Sorts, symbols, terms, formulas, rules, theories | How anything is solved |
| **Interpretation** | What an application knows: the things of each sort, and which facts are true or false | Rules, search |
| **Strategy model** | How to look for solutions: order, limits, number of answers | What the symbols mean |
| **Result** | An answer, and what it rests on | Which strategy found it, except where a limit stopped the search |

The strategy model is an adjunct: it refers to a logic model, and a
logic model never refers to a strategy (L4). Changing the strategy may
change which answers are found, and in what order. It never changes
whether an answer is correct.

## 3. Elements of the logic model (proposed)

As OCaml types: `lib/logic.ml`. The other parts of §2 are
`lib/interpretation.ml`, `lib/strategy.ml` and `lib/outcome.ml`.

- **Sort.** A type of thing. Every term has one.
- **Function symbol.** With argument sorts and a result sort. A constant
  has no arguments.
- **Predicate symbol.** With argument sorts. It may be marked as only worked
  out: shown by the rules, never stated (L22).
- **Term.** A variable, a function symbol applied to terms, or the date so many
  days before or after another (L24).
- **Formula.** A predicate applied to terms; equality; not, and, or,
  implies, if and only if; for all and there exists, each over a sort.
- **Rule.** A Horn clause: a conclusion and the conditions it follows
  from. A fact is a rule with no conditions. Every rule is also a
  formula; not every formula is a rule (L2). A condition may have "not"
  before it (L9), and may be a "for every" or "for some" (L21).
- **Constraint.** Any closed formula that must hold. In the first
  increment it is checked, and nothing is derived from it.
- **Theory.** Declared symbols, with rules and constraints over them.
- **Query.** A formula whose free variables are what is asked for.

## 4. Requirements

**Construct**

- R1. Only well-sorted expressions with declared symbols are accepted. A
  refusal names the part at fault.
- R2. Two formulas that differ only in the names of bound variables are
  the same formula. Substitution never captures a variable.
- R3. An expression written out and read back is the same expression,
  tested as a property (Vivace finding F59).

**Evaluate**

- R4. A formula is evaluated against an interpretation to true, false or
  unknown.
- R5. A fact that nothing settles is unknown, unless the interpretation
  is complete for it, when it is false (L3, L7, §6).

**Solve**

- R6. Unification gives a most general unifier or says why there is none.
  It includes the occurs check and respects sorts.
- R7. A query over facts and rules gives a sequence of answers, produced
  as asked for, since there may be infinitely many.
- R8. Depth-first, breadth-first and iterative deepening are provided,
  each as a value of the strategy model.
- R9. A search that ends says whether it covered everything or was
  stopped by a limit. Only the first, with complete knowledge, can give
  "false" (§6).
- R10. Each answer carries its bindings and a derivation. A small checker
  that shares no code with the search confirms the derivation. It confirms
  "not derivable" where the derivation says how each rule fails (L12), and
  otherwise takes it on trust, as resting on a search having covered
  everything.
- R11. A derivation tells stated facts from derived ones (F21).

**Transform**

- R12. Built in: substitution, simplification, negation normal form,
  prenex form, Skolemization, clause form, and recognising which formulas
  are rules.
- R13. Each transformation states what it preserves: the result of every
  evaluation, logical equivalence, or only satisfiability. These differ:
  `p or not p` is logically true, but evaluates to unknown when `p` is
  unknown. Skolemization preserves only satisfiability.
- R14. A transformation is a function from model to model, so that rewrite
  rules can later be models themselves (L5).

## 5. First acceptance cases

| Case | From | What it exercises |
|---|---|---|
| Every bed is dug and sown | F62 | For all, over things the application lists |
| The confirmer of an outcome is not its finisher | F15 | Inequality between named things |
| A fact has at most one value | H7 | Equality in a conclusion, which is not a plain Horn clause |
| A passport is valid for a trip | metamodel.md, increment 3 | A derived fact; comparison of dates |
| Ancestors in a family tree, including a cycle | Standard | Recursion; depth-first fails to end where breadth-first still finds answers. Neither ends on "no" unless goals already met are remembered |
| Appending lists, run in every direction | Standard | Unification over structured terms |

## 6. Completeness, names and negatives

Ruled: completeness is never part of a theory, and for now everything is
assumed finite and complete (L7); constants are distinct by default (L8);
a rule may conclude a negative, and contradictions are checked (L9). An
interpretation may mark a sort or predicate **open** (L10), and a result
that used completeness says so.

What a fact `p` is worth:

| `p` derived | `not p` derived | Result |
|---|---|---|
| yes | no | true |
| no | yes | false |
| yes | yes | contradiction, reported with both derivations |
| no | no | false where knowledge of `p` is complete, otherwise unknown |

An answer that needs a contradicted fact is a contradiction too (L15).

*Proposed*, to make the last row sound:

- "No" in the last row needs a search that covered everything. One
  stopped by a limit gives unknown.
- A predicate that depends on its own negation through rules
  (`p if not p`) is refused when its absence would be read as false.
- Finite applies to sorts whose things are listed. Numbers, dates and
  lists are not listed: "for all" over one of them is unknown unless it
  is bounded or a counterexample is found.

## 7. Not in the first increment

A general theorem prover for full first-order logic, arithmetic solving,
external solvers, rewrite rules as models, and performance. Comparison of
values, which the passport case needs, enters as evaluated predicates over
known values. Days may be counted from a date (L24, §19).

## 8. As built: sort checking and evaluation (2026-12-20)

- `lib/check.ml`: sorts and declared symbols in a signature, theory,
  interpretation, closed formula or query. Also refused: a date that does not
  exist, a value given for a constructor, a stated fact about a thing that is
  not listed, and a value or fact said twice. Each fault names its place.
- `lib/model.ml`: stated facts and the facts that rules derive from them,
  worked out from the facts up, one stratum after another. A closed formula
  is then evaluated to true, false, contradiction or unknown, with its
  derivation and what it rests on. `lib/show.ml` writes both for people.
- `test/run.ml`: the six cases, with output pinned in `test/run.expected`.

**Chosen in building, open to correction.**

1. A rule that cannot be worked out from facts alone (`append`: a
   variable of a sort that is not listed) makes what it concludes unknown.
   Search will settle it.
2. *Ruled, L11.* "For every" or "for some" over a sort that is not listed
   (dates) is tried on the things that could affect the answer, worked out
   from the formula in negation normal form and simplified. Where nothing
   bounds it, the values that known facts mention are tried for an example or
   counterexample, and otherwise it is unknown.
3. *Ruled, L12.* "Not derivable" rests on what shows each rule to fail, and
   the result says how each does. If working that out takes more than 1,000
   steps, the result falls back to the completeness of the predicate and of
   everything its rules read, with no explanation, and the checker takes it
   on trust. Search explains a "no" the same way (§9, point 4), and reads open
   predicates last. Where several conditions fail the two can name different
   ones, and so rest on different things.
4. A predicate concluded where its own absence is read as false, directly
   or around a cycle, is refused, unless that predicate is marked open.
5. If the limit on derived facts is reached, evaluation reads no absence as
   false anywhere. Questions do not depend on it: search works back from the
   goal (L13).
6. *Ruled, L15.* What can be reached only through a contradicted fact is a
   contradiction. Five points of it were chosen in building:
   - A fact is contradicted if it can be shown both ways at all, even where
     one way itself leans on another contradicted fact.
   - Beside an unknown part that could still settle the whole, a
     contradicted part leaves the answer unknown: `asks or may confirm`,
     with `asks` open, might yet be plainly true.
         - What is shown false is false, also where the predicate is open or a
     rule for it waits on something unknown.
   - A fact whose opposite is only *not known* is not contradicted: `may
     confirm`, stated, stays true if what would forbid it is open.
   - An answer names one contradicted fact, the first met.
     `Model.contradictions` gives them all.

**Corrected (2026-12-29).**

- Search called a goal circular when an outer goal was only part way through
  reading it, and could go on for ever over a reason that named a fresh
  variable each time. Both are mended, for every strategy that remembers.
- Where a fact not known led to another round a cycle of rules, the second
  was read as false. Facts not known are now carried round the cycle.

**Corrected in review (2026-12-21).**

- A "for every" or "for some" gone through on a guard's candidates rested only
  on the guard's predicate. It now rests on everything that predicate's rules
  read, as "not derivable" does.
- An open predicate read under "not" had no ordering edge, so the answer
  depended on the order predicates were declared in. The edge is kept; it is
  not counted as reading an absence. Open predicates no longer appear among
  what a result rests on, since their absence is never read as false.
- The limit on derived facts is reported as such (`Facts`), not as a limit on
  steps.

**Seen.** A true "for every" over three sorts gives a 30-line derivation
for eight cases. A summary view will be wanted. The checker of
derivations (R10) is not built.

## 9. As built: unification and search (2026-12-21)

- `lib/unify.ml` (R6): a most general unifier with the occurs check,
  respecting sorts. A failure says why: two different things, a variable
  inside itself, a sort, or a `Function` symbol, which is worked out and not
  taken apart.
- `lib/search.ml` (R7 to R9): answers to a query, one at a time, by
  resolution over stated facts and rules, depth first, breadth first or by
  iterative deepening, with limits on depth, steps and answers, and with or
  without `remember`. `Search.verdict` settles a closed formula the same way.
- `test/run.ml`: append in every direction; ancestors under each strategy,
  with the recursive rule first and last; every question that evaluation
  answers is also answered by search, and the two are compared.

**Chosen in building, open to correction.**

1. Search reads the stated facts and the rules, not the facts that
   `Model` works out, so that the two can be checked against each other. It
   takes a built `Model.t` all the same, for the checks of sorts and strata.
2. *Ruled, L13.* By default search goes in rounds. Each round reads the goal
   from the tables of answers as they stand, gives what is new, and applies
   every rule once to every goal met so far; a round that changes nothing
   ends it. A "not" inside a goal is settled by rounds of its own, within an
   effort that grows a little each round, and doubles when nothing else
   moves. The default stops after 50,000 steps. `remember` with depth first
   fills its tables before giving the first answer, and so runs to its limit
   on a query with infinitely many (`append(a, b, z)`). The depth limit
   applies to neither.
3. "Not" of an atom or of "for some" waits until it is closed, then is
   settled by a search of its own. Any other "not" is first moved inward
   (`not for every` to `for some ... not`, `not (if a then b)` to `a and not
   b`), which holds in three-valued logic too. So a "for every" over dates is
   gone through on what its guard binds, as in evaluation (§8, point 2).
4. *Ruled, L12.* A "no" says how each rule fails, as in evaluation, and rests
   only on that. Search itself finds only that nothing is there; the reasons
   are worked out once the answer is settled, by `lib/ruling_out.ml`, which
   evaluation uses too. They decide nothing, and take at most 10,000 steps an
   answer. Where they cannot be given (a rule with a function in it, or too
   many steps), "not derivable" stays, and rests on all that the search read.

5. A condition whose variables nothing binds is tried for every listed
   thing of their sort. Where the sort is not listed, the branch is
   unsettled, and the search ends `Unsettled` rather than covering
   everything.
6. *Ruled, L15.* For each fact an answer uses, search also looks for its
   opposite, if any rule or stated fact could show it. A query gives only
   answers that lean on no contradicted fact, and its end says if there would
   be more. If the search for an opposite does not end, the answer is
   unknown, and says what was not checked.
7. Without `remember`, each derivation of an answer is an answer, so the same
   bindings can come more than once. Iterative deepening gives each answer at
   the first depth that finds it.
8. Added to the results: the ending `Unsettled`, and the reasons
   `Not_bound` and `Circular`. A yes-or-no question asked of search uses
   `Strategy.default` unless told otherwise (point 2).

## 10. As built: the checker of derivations (2026-12-21)

- `lib/confirm.ml` (R10): confirms a derivation against the theory and the
  interpretation, step by step. It reads only `Logic`, `Interpretation` and
  `Outcome` (and `Show`, for its messages); it shares no code with search or
  evaluation. A refusal names the claim at fault and says what was wanted.
- It confirms: a stated fact is stated, true or false as claimed; a rule
  exists, concludes the claim under the bindings shown, and each of its
  conditions is shown, under the same bindings; an equality or comparison
  works out as claimed; each part of "and", "or", "not", "implies", "if and
  only if" is what that connective needs; an example is an instance of its
  quantifier; going through every case covers every listed thing.
- "Not derivable" is confirmed where each rule is shown to fail (L12): no
  stated fact is left out, no rule that could conclude it is left out, and
  each condition named does fail. Referring back round a cycle is accepted
  only inside the explanation of the same fact, and never through a "not".
- Taken on trust and given back: "not derivable" where it is not explained,
  and "for every" or "for some" gone through on things that are
  not listed (dates).
- `test/run.ml` confirms every derivation that evaluation and search show,
  and refuses nine tampered ones.

**Chosen in building, open to correction.**

1. The checker accepts both shapes the two methods give: evaluation's
   (`if a then b` true because `a` is false) and search's (because `not a` is
   true, or `a and b` is). It also accepts "not" moved one step inward, as
   search does (§9, point 3).
2. Two claims are the same when they are equal once function values are
   worked out and bound names are set aside (R2).

## 11. As built: a summary view of derivations (2026-12-21)

- `Show.summary` and `Show.verdict_summary`: a derivation folded to its
  claim, the number of cases gone through, the example or counterexample
  through nested quantifiers, and its leaves grouped: stated, derived (with
  the rule), not derivable, and how many were worked out. What it rests on
  is kept whole (status §4.2). The full derivation is still there for the
  checker and for a reader who wants each step.
- A true "for every" over three sorts, 30 lines in full, is 4 lines.

## 12. As built: transformations (2026-12-21)

- `lib/transform.ml` (R12 to R14). Each transformation is a value: a name,
  what it preserves, the conditions it needs, and the function itself, so
  that one can be passed, composed (`>>`, which keeps the weaker
  preservation and both sets of conditions) and later stated as a model.
  Substitution (R12) is `Logic.substitute`.

| Transformation | Preserves | Provided |
|---|---|---|
| simplification | evaluation | |
| negation normal form | evaluation | |
| prenex form | equivalence | in negation normal form; no sort it goes through is empty |
| Skolemization | satisfiability | in prenex form |
| clause form | satisfiability | no sort it goes through is empty |
| recognizing a rule | equivalence, of the rule read as a formula | |

- `Transform.rule_formula` gives a rule as a formula (L2); a clause is read
  back as a rule only where that has one reading.
- `test/run.ml` evaluates six formulas before and after simplification,
  negation normal form and prenex form, against every interpretation of
  their case: evaluation is kept in each.

**Chosen in building, open to correction.**

1. *Replaced by L11.* As first built, these two transformations did not keep
   evaluation in general, because evaluation read a guard only in certain
   shapes: `for some d: expires(ben, d) and true` lost its answer when
   simplified. Since L11 they do, on 60,000 random formulas over dates
   (a check made once by hand, not yet part of the tests).
2. Simplification removes only what holds in three-valued logic: "true" in
   an "and", "false" in an "or", repeats, double "not". It does not turn
   `p or not p` into true, which keeps equivalence but not evaluation.
3. A Skolem function is a `Function` with no values given, named for the
   variable it replaces (`some p 2`). Evaluating a formula that uses one
   gives unknown.
4. Recognizing a rule refuses three kinds of clause, each with its reason:
   one concluding an equality (the "at most one" case, H7), one with no
   positive part (a constraint: which part would be the conclusion is not
   chosen in silence), and one with several positive parts, which is what a
   rule with a "not" condition becomes.

## 13. As built: the notation (2026-12-30)

L17 to L19. `lib/notation.ml` reads and writes; `lib/words.ml` says how a name
is written; `lib/show.ml` prints formulas and rules in the same form. A whole
text is in [examples/passport.logic](../examples/passport.logic).

- A text is parts, each with its headings at the margin and what they hold set
  in beneath: `theory NAME` (`sorts`, `constants`, `constructors`,
  `functions`, `facts`, `worked out`, `rules`, `must hold`), `known for THEORY`
  (`called`, `adds to`, `things`, `stated`, `values`, `open`, `open sorts`), and
  `ask: FORMULA` or `ask for any person x: FORMULA`, asked of what is above it.
- Formulas: `not`, `and`, `or`, `if ... then ...`, `if and only if`, `for every
  person p: ...`, `for some person p: ...`, `true`, `false`; `=`, `!=`, `<`,
  `<=`. Values: `12`, `2027-04-20`, `"text"`. A date may be counted from another:
  `14 days before d` (L24).
- A condition of a rule is a fact or comparison, with "not" or without, or a
  "for every" or "for some" in brackets (L21).
- Refused as having two readings: two joining words side by side with no
  brackets, a variable named as a constant or as another variable in reach, a
  heading that stands twice.
- Each fault has its line. All that can be told apart are given at once; those
  of the sort checker come when everything can be read.
- R3 is tested over random theories, knowledge and questions, with names chosen
  to be mistaken for something else, and over texts with a piece lost, doubled
  or moved, which are refused with a reason or read, and never raise.

**Chosen in building, open to correction.**

1. The words of the headings, and `from "..."` for where a fact comes from.
2. A name is one or more words. One with a joining word in it, or that would
   be taken for something else, stands in backquotes: `` `search and rescue` ``.
   The name of a rule or a constraint may have any words, up to its colon.
3. A variable's name is one word, so that in `for every whole number n` it is
   plain where the sort ends. Variables of two sorts are joined by "and":
   `for any person x, y and date d:`.
4. A predicate or function always has brackets, and a constant never.
5. A line set in further than the one above it goes on with it. `#` begins a
   comment. Comments are not kept when a text is written again.
6. An "and" or "or" of one part is written as that part, and read back so.
   Functions and constants are written grouped by kind and sort, so their
   order of declaration is not kept. Neither changes any answer.
7. Where a declaration in a theory cannot be read, its rules, and what is known
   or asked of it, are not read: each use of a missing name would be a fault.
8. Each rule and constraint is written on one line, however long.

## 14. As built: the command (2026-12-30)

`vivace-logic FILE...` (`bin/main.ml`) runs texts in the notation of §13.

- All files are read first. A file may speak of theories in the files before
  it, so that a theory and what is known can be kept apart (L19), and add to what
  is known in them (L23).
- For each `known for`: every `must hold` is checked, then facts that are both
  true and false are listed, then each `ask` is answered. Questions beneath a
  theory with nothing known of it are asked of the theory alone.
- Every answer shown goes through the checker (R10). A refusal is shown as a
  fault of the tool.

**Chosen in building, open to correction.**

1. Why is shown for a question that is asked yes or no, and for what must hold
   and does not, or is not known. For the rest, with `--why`.
2. A question is settled by search. Where search leaves it unknown, evaluation
   is tried, and its reasons are the ones shown.
3. At most 20 answers (`--most`) and 50,000 steps (`--steps`) for a question;
   where either stops it, the output says that there may be more.
4. It ends with 0; with 1 where something that must hold does not, or a fact is
   both true and false; with 2 where a file cannot be read or used. What must
   hold and is not known does not count as failing.

## 15. Vivace's waiting cases (2026-12-30)

Stated in the notation over data from two of Vivace's trials: the community
garden (`usability/pex-5`) and the house move (`usability/data-2`). They are in
[examples/vivace](../examples/vivace), a theory in one file and what is known
on a given day in another, and are run by `test/command.t`.

| Case | Said as | Answer |
|---|---|---|
| F62, every bed is dug and sown | `garden open()`, a rule | false while a bed or the water waits, and which; then true, bed by bed |
| F15, the confirmer is not the finisher | a constraint, and `checked by` as a rule | Ana's own confirmation is reported and is no check; Ben's is one |
| H7, at most one | a constraint like any other | holds when a new day replaces the old; broken by two days recorded at once |
| F21, derived facts | rules | what follows is worked out again when a day changes: the notice still in time, the booking not standing. Explanations tell stated from derived |

The answers for the garden are those of Vivace's own `status` on the same
history: open, checked by Ben, and Ana's confirmation a problem.

The logic also says what Vivace's rule does not: Ben dug a bed and connected
the water, so nobody confirmed who "had a hand in" the work.

**What could not be said, or not well.** For the maintainer:

1. *Ruled, L21.* A rule could not say "for every". "The garden is open if every
   bed is ready" took two rules and an invented fact, `some bed waits()`, and
   the explanation spoke of that fact. It is what the writers of Vivace's trials
   reached for first. The garden now says it outright (§16).
2. *Ruled, L22.* A theory could not say that a fact is only worked out. `garden
   open()` could be stated by hand, and was then true, unless a constraint said
   what open means. It is now marked, and stating it is refused (§17); the
   constraint is gone.
3. *Ruled, L23.* What was known on one day repeated what was known the day
   before. Each later day now adds to an earlier one, and says only what is new
   (§18): the days take 113 lines, where they took 205. The things of each sort
   still repeat the constants, though once and not every day.
4. *Ruled for dates, L24.* "14 days before the opening day" was worked out by hand
   and stated. A rule now says it (§19), and another what the movers wanted to
   say and could not: "notice at least four weeks before the moving day".
   Decimals are still missing: a bed 2.5 metres long is left out.

Explanations of a "no" give the first condition that fails (L12): why the
garden is not open names the water, and not also the bed. Asking which beds are
not ready gives those.

## 16. As built: "for every" in a rule's conditions (2026-12-30)

L21. A condition is a formula: an atom, or a "for every" or "for some" with
anything inside it (`Logic.condition`). It is evaluated, searched, explained and
checked as that formula is anywhere else, so nothing new had to be said of what
it means. What is new is that a rule may now lead back to it:

- *Round again by way of "for every".* `can be done(t) if (for every task u: if
  needs(t, u) then can be done(u))` is worked out from the facts up. A task that
  needs nothing can be done, then what needs only that, and so on. Two that need
  each other never can.
- *Round again by way of its opposite.* `idle(p) if not (for some person q:
  idle(q))` is refused, as `p if not p` is, and so is any "for every" or "for
  some" that would read as false what is still being worked out.
- Over dates it goes through those that could make a difference (L11).
- The checker confirms each step, and follows a reference back to a fact being
  ruled out through "for every" and "for some" too, but not into the conditions
  of another rule, nor into "if and only if".

`test/texts/every.logic` holds the cases, `examples/vivace/garden.logic` the one
that asked for it.

**Chosen in building, open to correction.**

1. Only "for every" and "for some" stand in brackets among the conditions.
   Brackets round "and" or a single fact are refused as not needed, and round
   "or" with the advice to write a rule for each.
2. A variable of the rule cannot be used again as the name in a "for every".
3. Search goes through a "for every" thing by thing only where a rule leads back
   to it, or where it looks for the opposite of a fact (L15). Elsewhere it looks
   for one thing of which it is not so, as before.
4. *A fact is "not known" where it cannot be worked out whether its opposite is
   shown.* Search did so already where it was stopped (L15). It now does so also
   where nothing limits a date, and evaluation does the same, which used to give
   the fact as plainly true or false. A fact whose opposite the application only
   does not know stays as it is (§8, point 6).

**Corrected on the way,** found by the random properties:

- Facts shown false by way of others shown false, round a circle, are kept in
  tables, as facts shown true are. Search went through every way round one by
  one: with six people it could give "unknown" for what is true, and with seven
  run out of memory.
- Evaluation decides that nothing can show a fact apart from saying why. It
  said "unknown" where an open predicate stood in a rule and the reasons took
  too long.
- What evaluation read while an open fact still looked unknown, it reads again
  once that fact is shown false. It could miss a contradiction. This was so
  before L21, with no "for every" in the rules (`test/texts/open_facts.logic`).
- A fault in a formula names a bound variable by its name, not as `?0`.

## 17. As built: facts that are only worked out (2026-12-30)

L22. `Logic.pred` has a mark, `worked_out`; in the notation such facts are listed
under `worked out:` in place of `facts:`.

- A stated fact of the kind is refused, true or false, with what to do instead.
- An answer no longer says that it rests on every true `garden open` being
  known: nobody could have stated one. It still rests on what the rules read.
  Evaluation and search give the same answers as without the mark, for the same
  reasons; the random properties compare the two.
- `examples/vivace` marks what follows in both its theories, and
  `examples/passport.logic` in its own.

**Chosen in building, open to correction.**

1. A fact that is only worked out cannot be marked open either. "Open" says that
   there may be more of them than are known, and here the rules say what there
   is. The message advises marking open what the rules read. This is the choice
   easier to take back: to allow it later would spoil no text written before.
2. One that no rule shows true is refused, as it could never hold. A rule that
   only says when it is false is not enough.
3. A rule with no conditions may still conclude one. That is the theory
   speaking, not what is known on a day.
4. Where one is concluded for want of itself, the advice is to break the cycle,
   and not, as for others, to mark it open.

## 18. As built: what is known, added to (2026-12-31)

L23. `Interpretation.add` puts two together: the things of each sort, facts,
values, and what is open. In the notation, `called:` gives what is known a name,
and `adds to:` says which it is added to: above in the text, or in a file given
before it.

- What is filled out is checked as if it had been written whole, and each fault
  has its line in the text that adds.
- `Notation.Known` keeps what a text says and, beside it, all that is then known,
  so that it is written back as it was read (R3).
- The random properties compare what is known in two parts with the same given at
  once, and read back texts that add to one another, up to four in a row.
- `examples/vivace`: the garden's days, and those of the house move.

**Chosen in building, open to correction.**

1. A text adds to one other, for the same theory.
2. A name is given once for each theory. Two theories may use the same one.
3. What is said again does no harm: a thing or a fact given twice counts once.
4. A fact denied later is both true and false, and is reported so (L9), with where
   each came from. A value given again is refused, even the same one.
5. What was open stays open, as closing it would be taking something back.
6. The command checks and answers every file it is given, the earlier days as
   well as the last, and ends with 1 where something does not hold in any.

## 19. As built: dates counted from others (2026-12-31)

L24. `Days (n, t)` in `lib/logic.ml` is the date `n` days after the date `t`, or
before it where `n` is negative. `Logic.days` counts, by the calendar we use now,
taken to hold for ever both ways.

- It stands wherever a date may: in facts, comparisons, conclusions of rules, what
  is stated, and values of functions.
- So many days can be taken from one side to the other, so unification still has
  one most general answer, and rules are used both ways: `opens on(14 days after
  d)` finds `d`. No date is some days after itself: `d = 1 day after d` is false
  of every date.
- An explanation keeps a comparison as it was written, `2027-04-11 <= 14 days
  before 2027-04-24 (worked out)`, and gives facts with their dates worked out.
- "For every date" goes through the dates that could make a difference (L11),
  counted back to what the variable would have to be.
- The checker (R10) matches and compares by code of its own, but counts days with
  `Logic.days`, as search and evaluation do. That is tested apart: over 3,200
  years, day by day, by the lengths of the months.
- Refused, each with what to write instead: `2.5 days`, `-14 days`, `n days`,
  weeks, months and years, days with no "before" or "after", and days counted from
  what is not a date.
- The random properties count dates in facts, rules, questions and what functions
  give, and have rules that go from one date to another and round again.
- `examples/vivace`: the last day to sow, and the last day for notice, which moves
  from 15 to 22 May when the moving day does.

**Chosen in building, open to correction.**

1. How many days is a number written out, not a variable, so no rule finds how
   many days lie between two dates. That would be solving for a value.
2. Only days. Weeks could be read as seven days; months and years have no one
   length, and "a month after 31 January" has two readings.
3. `1 day` and `1 days` are read alike, and written `1 day`.
4. At most 1,000,000 days at once, and dates up to the year 1,000,000.
5. A rule that goes from day to day may never end. Evaluation stops after 1,000
   facts where only dates are counted, which is nearly three years of days, and
   after 200 where things are built, as before.
6. Where no date could make a difference, a "for every date" is explained by "so
   whatever date it is". It said "there is nothing to go through".

**Corrected (2026-12-31).** The random properties had no functions until now. With
them came a fault from before: a "no" about what a function gives, such as `opens
on(joined(ana))`, was explained with the function in place of its value, and the
checker refused it. Also, a "for any" beneath another was read as the name of a
rule; it is now said that one stands above a rule, with all its variables.
