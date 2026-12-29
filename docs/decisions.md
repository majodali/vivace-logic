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
