# Vivace logic and Vivace mathematics

> What L20 agreed on 2026-12-30, in full. The other project is
> [vivace-mathematics](https://github.com/majodali/vivace-mathematics), where it
> is M20. This is the only full text: the other project points here. The words
> in §2 and the list in §3 were chosen in writing it up and are open to
> correction.

Two projects, neither depending on the other: no code, build or call goes from
one to the other. They share words, borrow by copying, and have agreed when to
ask again whether to merge.

## 1. Which project a need belongs to

| | Logic | Mathematics |
|---|---|---|
| About | What follows from rules and from what is recorded | Values, equations, functions, figures |
| Asks | Is it so, given what we know? For which things? | For which values does it hold? Does it always hold? |
| Not known | A normal answer: nobody recorded it | A limit of the tools: every statement is true or false |
| Expressions | First-order. Values are compared, and days counted from a date; nothing else is calculated | Sets and functions are values too. An expression may have no value |
| Who finds the answer | Our own search | SymPy, Z3, a person or an agent proposes |

**The test:** if the answer changes when someone records one more fact, it
belongs to logic. If it takes working out a value, it belongs to mathematics.
Where a case needs both, each project states its own part, and the maintainer is
told: it bears on §4.

Logic counts days from a date, `14 days before d`, and that is all it
calculates ([L24](decisions.md)). The number of days is written out. Finding how
many days lie between two dates would be solving for a value, and bears on §4.

## 2. Words

Nothing is renamed in either project. These are for text that speaks of both,
and for new names.

**One word, two meanings.** Say which is meant, or use the last column.

| Word | In logic | In mathematics | Across both |
|---|---|---|---|
| function | A declared name for one thing, which may turn out to be another: `finisher of(outcome)` | A value, which can be passed and measured: `x gives x^2` | "named thing"; "function" |
| rule | Derives a fact from others | What justifies a step in working | "rule"; "reason" |
| given | The conditions of a rule (in the code) | What a problem states | "conditions"; "givens" |
| unknown | A result | What a `find` looks for | "not known"; "unknown" |
| answer | One set of things that fits, and why | The whole reply, every solution and case | "solution"; "answer" |

**Two words, one meaning.**

| Logic | Mathematics | |
|---|---|---|
| sort | type | A listed sort is a declared type. Logic has dates and text; mathematics has reals, points, sets, lists, functions |
| formula | statement | In mathematics it is an expression of type `Truth` |
| `ask for any x: ...` | `find every x where ...` | |
| `ask: ...` | `decide: ...` | |
| stated fact | given | Taken as so; what follows rests on it |

**Not the same, though alike.** A *derivation* (logic) is made by the tool and
says why one claim is true or false. *Working* (mathematics) goes from
statement to statement, may be written by anyone, and says how each relates to
the one before.

**How far an answer is proved,** in the four levels of mathematics (M11):

| What logic says | Level |
|---|---|
| Confirmed by the checker | Proved, resting on the stated facts it uses and on each "every ... is known" |
| Confirmed, resting in part on a search having covered everything | Attested, by our own search: the checker cannot confirm that part |
| Unknown | Not known. Both projects say what would settle it |
| Contradiction | None. Mathematics asks instead that the givens be possible, and reports when it finds no instance of them |

Logic has nothing that is only *tested* or *proposed*.

**What a change to a formula keeps:**

| Transformation in logic (R13) | Step in mathematics |
|---|---|
| Keeps every evaluation, "unknown" included | `same`, and more: mathematics has no such distinction |
| Logical equivalence | `same` |
| Satisfiability only | None |
| None yet | `may add`, `may lose`, and `=` between values |

## 3. Borrowing

Copied, never shared. A copied file begins with where it came from: the
project, the file and the commit. Each project lists in its own `docs/status.md`
what it has copied, and the faults found in it since. Neither project's sessions
change the other, so a fault that the original may share is raised with the
maintainer.

**Worth taking from logic when mathematics starts to build:**

| | As code or idea |
|---|---|
| A transformation as a value: its name, what it keeps, the conditions it needs, the function (`lib/transform.ml`) | The shape. Its conditions are text here; an operation needs them as statements, to be shown or split on |
| A checker that shares no code with what it checks, and tests that it refuses altered derivations (`lib/confirm.ml`, `test/run.ml`) | The design. The steps it checks are logic's own |
| Random cases, with a failing one made smaller (`test/generate.ml`) | The method |
| A command tested by its printed output (`test/command.t`) | The method |

**Worth taking from mathematics, if logic comes to need it:** what an
expression owes before it has a value (model §4), once there is arithmetic;
`may add` and `may lose`, once a transformation needs them; the levels, if
answers from another solver are ever shown.

Nothing has been copied yet, as of 2026-12-30.

## 4. When to ask again whether to merge

The question goes back to the maintainer, with its costs, when any of these
happens. None of them merges anything by itself.

1. Both projects need the same change in copied code.
2. Mathematics needs rules over recorded facts.
3. Logic needs more than simple arithmetic: solving for a value, real numbers,
   or sets and functions as values.
4. The maintainer has ruled what the model of mathematics is for, and the
   answer moves the line in §1.

If they merge, the likely way is one core of expressions, in which a formula is
an expression of type `Truth` and first-order logic is the part our search
handles. That is wider than logic's core and would mean rewriting most of what
works on formulas here.

## 5. What the comparison rests on

Two problems of mathematics were tried here on 2026-12-30.

- *Sharing out an intersection, and taking away twice* (`sets.math`). With one
  thing listed for each of the eight cases, the true identity holds and the
  false one is refused, by the example the file gives. With the facts left
  open, both are "not known": logic does not reason by cases.
- *The bridges of Königsberg* (`bridges.math`). Given a walk over eight
  bridges, logic confirms it. Asked to find one, it stopped at two million
  steps; asked about the original seven, it stopped at its usual 50,000 without
  showing that there is none. Written another way it might do better.

So logic is not a ready-made solver for mathematics. The likeness is in method:
typed expressions with nameless bound variables, strategy kept apart from
meaning, a separate checker, and answers that say what they rest on.
