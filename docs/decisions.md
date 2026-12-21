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
