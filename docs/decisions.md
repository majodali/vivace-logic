# Decisions

Rulings by the maintainer. Numbered L to keep them apart from Vivace's D.

## L1. Core first, general purpose later (2026-12-20)

The first purpose is a logic core for Vivace's metamodels. General-purpose
use will be supported eventually, and the core cases will come to need it.

## L2. First-order logic, including Horn clauses (2026-12-20)

Any first-order formula can be stated and transformed. Horn clauses are
the part that is solved by running.

## L3. What cannot be proved is unknown (2026-12-20)

"Formally it means unknown and the application can take that further."
The logic never turns a failed proof into "false". How an application
states what it knows completely: L7.

## L4. Strategy is an adjunct model (2026-12-20)

How solutions are found is not captured in the logical model. A separate
model describes strategies.

## L5. Basic transformations here (2026-12-20)

The basics are implemented in this project. Anything wider waits to see
how `vivace-transformations` takes shape.

## L6. A standalone prototype (2026-12-20)

No dependency between this project and Vivace. Standardizing is likely
only on a move from OCaml to Allegro, which is not decided.

## L7. Completeness is not the theory's; assumed for now (2026-12-20)

Completeness cannot be attached to a theory. For now all domains are
taken as finite and all knowledge as complete. This is a provisional
assumption of the application's side, so L3 stands. A sort or
predicate can be marked open: L10.

## L8. Constants are distinct by default (2026-12-20)

Two different constants are two different things unless declared otherwise.

## L9. A rule may conclude a negative (2026-12-20)

A rule or fact may conclude `not p`. Deriving both `p` and `not p` is a
contradiction, and is checked for.

## L10. A sort or predicate may be marked open (2026-12-20)

Completeness is the default of an interpretation, which may mark
exceptions from the start. Put as a recommendation, and taken as approved
by "Go ahead with the OCaml types".

## L11. A variable that cannot be listed is bounded by meaning (2026-12-29)

"For every" and "for some" over a sort that is not listed (dates, numbers,
lists) are answered where only finitely many things could affect the
answer. That is worked out from what the formula means, so that wordings
that mean the same are answered the same: an "and" needs one part that
bounds the variable, an "or" needs all of them, and `d = 2029-03-01` is a
bound. Where a predicate is open, or nothing bounds the variable, a known
example or counterexample still settles the answer. Otherwise it is unknown,
not refused, and the reason suggests a condition to add. Chosen over fixed
shapes of guard, a stated range in the notation, and leaving it to search
(status §4.1). A stated range can still come with the notation.

## L12. A "no" rests only on what it needed (2026-12-29)

When a fact is false because nothing derives it, the result names one
failing condition for each rule that could have concluded it, and rests only
on what shows those conditions to fail. Where several fail, the first in the
rule's own order is given. So an open predicate that could not have mattered
no longer makes the answer unknown: a traveller with no passport on record
has no valid one, whatever is not known of return dates. Round a cycle of
rules, the explanation refers back to the fact it is part of. Chosen over
listing everything the rules read, which overstates, and the predicate
alone, which leaves out real assumptions (status §4.2).

## L13. Questions are worked back from the goal, breadth first (2026-12-29)

Proposed by the maintainer. Only the facts that a goal needs are derived, so
rules that have nothing to do with it cost nothing. No rule is applied again
before every other that applies, unless another strategy is asked for: a
proof is then found if there is one, given the time and memory. Added to the
proposal: goals are remembered with their answers, because breadth first
alone goes round a circle of rules for ever and never reaches a "no". Limits
and "unknown" remain, since no strategy settles everything. Well-known
strategies are preferred to new ones. Deriving everything forward stays, for
checking a whole model and as a cross-check. This replaces the choice about
the limit on derived facts (status §4.3).

## L14. Recursion may be removed by meta-rules, case by case (2026-12-29)

Proposed by the maintainer. A meta-rule turns a recursive rule into one that
is not: "open on a day, then open on the next" into "open on every day from
the first". There is no general one, so a library of them grows from actual
cases; none is built until a case needs it. Each states:

- what it applies to, recognized by the shape of the rules;
- the relation the new form is said with ("from the first day on" needs an
  order on days), which must be built in or given;
- what it preserves, and when. It is not equivalence: the two agree only
  where what is not derived is false, so not over an open predicate;
- how the checker confirms what is derived through it.

It is a transformation like the others (R13, R14, L5).

## L15. An answer that needs a contradicted fact is a contradiction (2026-12-30)

A fact is contradicted where something shows it true and something shows it
false. An answer that cannot be reached without one is reported as a
contradiction, naming the fact and what shows it both ways. Where there is
another way to the answer, the answer is given plainly. So a bad fact spoils
only what leans on it. If whether a fact is contradicted cannot be settled
within the limits, the answer is unknown and says so. Known elsewhere as
four-valued logic: true, false, both, unknown. Chosen over saying nothing,
and over a plain answer with a note, which is easily acted on unread (status
§4.4 and §4.5).

## L16. Property tests use a small generator of our own (2026-12-30)

Random theories, facts and formulas are made by `test/generate.ml`, which also
makes a failing case smaller by leaving out rules, conditions, facts and parts
of formulas while it still fails. The project keeps to OCaml and dune. Chosen
over QCheck, a well-known library that would have been the first dependency:
its generators would still have had to be written for rule sets, and how to
make one smaller too.

## L17. The notation is names with arguments, joined by words (2026-12-30)

`ancestor(x, z) if ancestor(x, y) and parent(y, z)`: what results were already
printed in. Later a predicate may be declared as a sentence, `{person} is an
ancestor of {person}`, and is then written so everywhere; texts written before
stay valid. The time for that is when Vivace's own cases are stated here.
Chosen over sentences from the start and over the symbols of logic
programming ([notation.md](notation.md) §3).

## L18. Variables are declared above the rules that use them (2026-12-30)

`for any person x, y:`. Any other name that nothing declares is refused, so
that a misspelt constant never becomes a variable. A name that is both a
variable and a constant is refused; one that would be printed so gets a prime.
Chosen over marking variables where they stand and over capital letters
([notation.md](notation.md) §4).

## L19. What is known is written apart from the theory (2026-12-30)

It is a text of its own, `known for THEORY`, as L7 has it. The two may stand in
one file, one after the other ([notation.md](notation.md) §5).

## L20. A defined relationship with vivace-mathematics (2026-12-30)

The two projects stay apart, and neither depends on the other. Logic is for
rules and recorded facts; mathematics for calculation, equations and figures.
They keep one table of words, borrow by copying, and name what would bring the
question of merging back to the maintainer: [mathematics.md](mathematics.md).
Chosen over merging now, which would rework tested code around a model whose
purpose is not yet ruled, and over going on with nothing agreed, in which the
two drift apart. It is M20 there, in place of the "no defined relationship" of
M15.

## L21. A rule's condition may be a "for every" or "for some" (2026-12-30)

`garden open() if water connected() and (for every bed b: ready(b))`. It stands
in brackets, which show where it ends, and may have "not" before it. Before, a
rule had to say it by way of an invented fact, `some bed waits()`, and the
explanation spoke of that. Rules written before stay as they were. Conditions
are still joined by "and" alone: for "or", a rule for each. Chosen over making
the invented fact out of sight, which the explanation would have had to hide,
and over leaving it to the writer.

## L22. A theory may mark a fact as only worked out (2026-12-30)

Facts listed under `worked out`, beside `facts`, are shown by the rules of the
theory and are never stated: `garden open()` claimed by hand is refused, at its
line. Chosen over refusing it for whatever a rule concludes, since some facts
are rightly both (`sown(South Bed)` stated, `sown(North Bed)` following from its
day), and over leaving it to a constraint, which catches it only where someone
thought to write one (F21).

## L23. What is known may add to what was known before (2026-12-31)

What is known is given a name, `called: 22 March`, and a later text for the same
theory `adds to: 22 March` and says only what is new. It is filled out before
anything is checked, so what facts and rules mean stays as it was. Nothing is
withdrawn or replaced: in Vivace's trials nothing was, from one day to the next,
and it would need a ruling on which day prevails. Chosen over that, and over
writing each day whole, in which 33 of the garden's 34 lines for one day repeat
the day before.

## L24. A date may be counted from another in days (2026-12-31)

`14 days before d` and `3 days after d` stand wherever a date may, in Vivace's
own words. `latest sowing day(14 days before d) if opens on(d)` replaces a date
worked out by hand, and follows when the opening day changes. It is worked out
either way round: where the last day to sow is 10 April, the garden opens on the
24th. Chosen over arithmetic on dates and numbers alike, since calculation
belongs to `vivace-mathematics` (L20) and no case needs it, and over dates kept
by hand. Decimals are left out for now.
