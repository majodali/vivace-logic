# A written notation: options

> Status: ruled as recommended, 2026-12-30 (L17 to L19 in
> [decisions.md](decisions.md)), and built. This is the proposal as put; the
> notation as built is in [requirements.md](requirements.md) §13.

## 1. What it is for

Theories are OCaml values today. A notation lets them be written, read and
kept as text, and gives requirement R3 its test: written out and read back, an
expression is the same expression.

The model stays the meaning. The text is read into it once and is never what
is kept: Vivace kept a condition as text, read it twice, and answered 2 where
the answer was 0 (its finding F59).

## 2. What is already settled

From Vivace's rulings and trials, as practice and not as a dependency (L6):

- A notation is chosen for the reader, never to make the implementation
  simpler (D5).
- It grows without breaking: an earlier text stays valid (D10).
- A text with two readings is refused, naming both (D49).
- Facts are sentences there, `{traveller} has a visa for {place}` (D18), and
  words come before "a more precise functional language", which is expected
  "at some point" (D35).
- `and` mixed with `or` needs brackets. So does any part that is itself made
  of parts.

From here: what an application knows is not part of the theory (L7), so the
two are written apart.

## 3. The options

Four cases in each: a rule that calls itself, a constraint with "for every", a
comparison of dates, and terms inside terms.

### A. Names with arguments, joined by words

What results are already printed in.

```
ancestor(x, z) if ancestor(x, y) and parent(y, z)

for every outcome o: for every person p: for every person q:
  if (confirms(p, o) and finishes(q, o)) then p != q

valid for(t, trip) if expires(t, expiry) and returns(trip, return)
  and return < expiry

append(cons(h, t), l, cons(h, r)) if append(t, l, r)
```

- *For:* one plain structure for every fact, so few ways to have two readings;
  terms inside terms are no special case; every pinned output already reads
  this way, and nearly all of it would stay as it is.
- *Against:* the order of arguments has to be remembered: does `parent(a, b)`
  say that a is the parent, or b? It is not how Vivace's authors write facts.

### B. Sentences with slots

Vivace's fact notation, with rules added.

```
{x} is an ancestor of {z} if {x} is an ancestor of {y}
  and {y} is a parent of {z}

for every outcome o: for every person p: for every person q:
  if ({p} confirms {o} and {q} finishes {o}) then {p} != {q}

{t} has a passport valid for {trip} if {t}'s passport expires on {expiry}
  and {trip} returns on {return} and {return} < {expiry}

{cons(h, t)} followed by {l} makes {cons(h, r)} if {t} followed by {l} makes {r}
```

- *For:* reads aloud, and says which argument is which; the same as Vivace;
  explanations would read as sentences too ("c is an ancestor of a").
- *Against:* more texts have two readings, and each kind must be found and
  refused: a sentence that fits two forms, a slot that can end in two places,
  a form with `if`, `and` or `not` in its own words. Vivace's audit of its
  plans and facts found 44 such cases, 33 of them resolved in silence; about a
  dozen came from reading sentences. Terms inside terms still need A.
  Every explanation printed today changes.

### C. The symbols of logic programming

```
ancestor(X, Z) :- ancestor(X, Y), parent(Y, Z).

![O: outcome, P: person, Q: person]:
  ((confirms(P, O) & finishes(Q, O)) => P != Q).

valid_for(T, Trip) :- expires(T, Expiry), returns(Trip, Return),
  Return < Expiry.

append([H|T], L, [H|R]) :- append(T, L, R).
```

- *For:* short; known to those who know Prolog and the TPTP problem library,
  and nearest to exchanging problems with other provers later.
- *Against:* it has to be learnt, against D5; names with spaces need quotes;
  a capital decides what is a variable, so `Ana` in place of `ana` turns a
  rule about one person into a rule about everyone, in silence. Prolog
  readers would also expect Prolog's meaning, and `not` differs here (L9).

### Recommendation: A now, with B to be added a predicate at a time

A predicate's name is only text, so its declaration can later give a sentence
instead, and that predicate is then written so everywhere:

```
facts:
  parent(person, person)                    written parent(a, b)
  {person} is an ancestor of {person}       written a is an ancestor of c
```

The model does not change, and texts written in A stay valid. So A is not a
choice against sentences: it is the part that B needs anyway, and it meets
fewer double readings first. The time for B is when Vivace's own cases are
stated here. If the first readers are to be Vivace's authors, not whoever
works on the logic, B from the start is the better choice.

## 4. Telling a variable from a constant

This has to be ruled whichever form is chosen. Tried on today's printer:

| Text printed | Means either |
|---|---|
| `confirms(ana, o1)` | the constant ana; or a variable named ana, so anyone |
| `for every person ana: confirms(ana, o1)` | everyone confirms o1; or the constant ana does |
| `x = x` | one variable; or two of one name |

And a misspelt constant, `anna` for `ana`, must not become a variable: the
rule would then hold of everyone.

- **V1. Declared above the rules that use them.** `for any person x, y, z:`.
  Any other unknown name is refused. *Cost:* a line to write, and to look up.
- **V2. Marked where they stand.** `ancestor({x}, {z})`. Nothing to look up,
  and it is what B does. *Cost:* noise in every rule; the sort has to be
  worked out from where the variable stands, and sometimes cannot be.
- **V3. By capital letter,** as in C. *Cost:* the silent mistake above.

*Recommended:* V1. It also says the sort, as `for every person p` does. A
name that is both a variable and a constant is refused; when printing, a
variable that clashes gets a prime (`ana'`), as two bound variables of one
name do today.

## 5. A whole text, in A with V1

```
theory family

sorts: person
constants:
  person: a, b, c, d
facts:
  parent(person, person)
  ancestor(person, person)
  unrelated(person, person)

rules:
  for any person x, y, z:
    a parent: ancestor(x, z) if parent(x, z)
    a parent's ancestor: ancestor(x, z) if ancestor(x, y) and parent(y, z)
    unrelated: unrelated(x, y) if not ancestor(x, y) and x != y

must hold:
  no one is their own parent: for every person p: not parent(p, p)
```

What an application knows, as a text of its own:

```
known for family

things:
  person: a, b, c, d
stated:
  parent(a, b)
  parent(b, c)    from "the parish register"
open: parent
```

And what is asked of the two:

```
ask: ancestor(d, a)
ask for any person x: ancestor(x, c)
```

Whether knowledge is written inside the theory's text (**K1**) or apart
(**K2**) is a question too. K1 is one text to read, and is how a small example
is easiest shown. K2 follows L7, and lets one theory be used with many
applications, as the acceptance cases already do. *Recommended:* K2, with
both allowed in one file, one after the other.

## 6. Asked of the maintainer

1. The form: A, B or C? *Recommended:* A, with sentences added later.
2. Variables: V1, V2 or V3? *Recommended:* V1.
3. What is known: K1 or K2? *Recommended:* K2.

## 7. Not asked now

- The words for each heading (`must hold:`, `facts:`, `from`): chosen in
  building, open to correction.
- An "and" of one part is written as that part, and is read back so. R3 would
  hold up to that.
- A stated range for a variable, "for every date d from ... to ..." (L11),
  and a short form for lists: when a case needs one.
