The command: what must hold is checked, and what is asked is answered.

  $ vivace-logic ../examples/passport.logic
  
  == travel ==
  
  must hold:
    one expiry: holds
  
  ask: valid for(ana, tokyo)
    FALSE
      false: valid for(ana, tokyo) (not derivable)
        not by rule "valid for a trip": there is no expires(ana, expiry)
      resting on: every true "expires" is known
  
  ask for any traveller t: valid for(t, tokyo)
    t = ben
    no others
  
  confirmed by the checker: 3 (resting in part on a search having covered everything: 1)

Why, for every answer:

  $ vivace-logic --why ../examples/passport.logic
  
  == travel ==
  
  must hold:
    one expiry: holds
      TRUE
        true: for every traveller t: for every date d: for every date e: if (expires(t, d) and expires(t, e)) then d = e (so for each of ana, ben)
          true: for every date d: for every date e: if (expires(ana, d) and expires(ana, e)) then d = e (so whatever date it is)
          true: for every date d: for every date e: if (expires(ben, d) and expires(ben, e)) then d = e (so for each of 2029-03-01)
            true: for every date e: if (expires(ben, 2029-03-01) and expires(ben, e)) then 2029-03-01 = e (so for each of 2029-03-01)
              true: if (expires(ben, 2029-03-01) and expires(ben, 2029-03-01)) then 2029-03-01 = 2029-03-01
                true: 2029-03-01 = 2029-03-01 (worked out)
        resting on: every true "expires" is known; every traveller is listed
  
  ask: valid for(ana, tokyo)
    FALSE
      false: valid for(ana, tokyo) (not derivable)
        not by rule "valid for a trip": there is no expires(ana, expiry)
      resting on: every true "expires" is known
  
  ask for any traveller t: valid for(t, tokyo)
    t = ben
      true: valid for(ben, tokyo) (by rule "valid for a trip", with t = ben, r = tokyo, expiry = 2029-03-01, return = 2027-04-20)
        true: expires(ben, 2029-03-01) (stated: passport office)
        true: returns(tokyo, 2027-04-20) (stated)
        true: 2027-04-20 < 2029-03-01 (worked out)
    no others
  
  confirmed by the checker: 3 (resting in part on a search having covered everything: 1)

A theory in one file and what is known in another; a fact stated both ways:

  $ vivace-logic texts/family.logic texts/family_known.logic
  
  texts/family.logic:
  
  read: theory family. Nothing is known or asked in it.
  
  texts/family_known.logic:
  
  == family ==
  
  must hold:
    no one is their own ancestor: CONTRADICTION
      CONTRADICTION over parent(b, c)
        for:
          true: parent(b, c) (stated)
        against:
          false: parent(b, c) (stated)
  
  both true and false:
    parent(b, c)
  
  ask: ancestor(d, a)
    FALSE
      false: ancestor(d, a) (not derivable)
        not by rule "a parent": a condition fails
          false: parent(d, a) (not derivable)
        not by rule "a parent's ancestor": there is no ancestor(d, y)
          not by rule "a parent": there is no parent(d, z)
          not by rule "a parent's ancestor": there is no ancestor(d, y), as above
      resting on: every true "ancestor" is known; every true "parent" is known
  
  ask for any person x: ancestor(x, c)
    searched everything; more could be reached only through parent(b, c), which is both true and false
  
  confirmed by the checker: 2
  [1]

Rules that go on for ever:

  $ vivace-logic --most 3 texts/endless.logic
  
  == numbers, with nothing known ==
  
  not every fact could be worked out (the limit is 200): some may be both true and
  false that are not told of here
  
  ask for any num n: num(n)
    n = zero
    n = next(zero)
    n = next(next(zero))
    (stopped after 3; --most N asks for more)
  
  ask: num(next(zero))
    TRUE
      true: num(next(zero)) (by rule "next", with n = zero)
        true: num(zero) (by rule "zero")
  
  confirmed by the checker: 4

  $ vivace-logic --steps 5 texts/endless.logic | head -14
  
  == numbers, with nothing known ==
  
  not every fact could be worked out (the limit is 200): some may be both true and
  false that are not told of here
  
  ask for any num n: num(n)
    there may be some: stopped after 5 steps; --steps N allows more
  
  ask: num(next(zero))
    TRUE
      true: num(next(zero)) (by rule "next", with n = zero)
        true: num(zero) (by rule "zero")
  

A rule that goes from day to day for ever, and one that ends after 245 days:

  $ vivace-logic texts/endless_days.logic
  
  == days ==
  
  ask: open(2027-05-03)
    TRUE
      true: open(2027-05-03) (by rule "next", with d = 2027-05-02)
        true: open(2027-05-02) (by rule "next", with d = 2027-05-01)
          true: open(2027-05-01) (stated)
  
  ask: open(2027-04-30)
    UNKNOWN
      the search reached its limit of derived facts
  
  == days before ==
  
  ask: open(2027-05-02)
    TRUE
      true: open(2027-05-02) (by rule "next", with d = 2027-05-02)
        true: open(2027-05-01) (stated)
  
  ask: open(2027-04-30)
    UNKNOWN
      the search reached its limit of derived facts
  
  confirmed by the checker: 2
  $ vivace-logic texts/season.logic
  
  == season ==
  
  ask: open(2027-11-01)
    FALSE
      false: open(2027-11-01) (not derivable)
        not by rule "first": a condition fails
          false: opens on(2027-11-01) (not derivable)
        not by rule "next", given closes on(2027-10-31): a condition fails
          false: 2027-10-31 < 2027-10-31 (worked out)
      resting on: every true "closes on" is known; every true "open" is known; every true "opens on" is known
  
  ask: open(2027-02-28)
    FALSE
      false: open(2027-02-28) (not derivable)
      resting on: every true "closes on" is known; every true "open" is known; every true "opens on" is known
  
  confirmed by the checker: 2 (resting in part on a search having covered everything: 1)

What cannot be read, or used:

  $ vivace-logic texts/misnamed.logic
  texts/misnamed.logic:2: date is built in, and is not declared or listed. For a sort of your own of that name, write `date`.
  texts/misnamed.logic:4: "(" is wanted where "and" stands. If that is part of a name, the name stands in backquotes: `like this`.
  texts/misnamed.logic:5: 2nd in line begins as a number does: as a name, write `2nd in line`.
  texts/misnamed.logic:6: ")" is wanted at the end.
  [2]

  $ vivace-logic texts/circular.logic
  texts/circular.logic: rule "contrary": "contrary" is concluded where "contrary" itself is not derivable. What is not derived cannot be read as false while it is still being worked out. Mark "contrary" open, or break the cycle.
  [2]

  $ vivace-logic texts/circular_conditions.logic
  texts/circular_conditions.logic: rule "one idles": "idle" is concluded where "idle" itself is not derivable. What is not derived cannot be read as false while it is still being worked out. Mark "idle" open, or break the cycle.
  [2]

  $ vivace-logic texts/circular_worked_out.logic
  texts/circular_worked_out.logic: rule "waits for itself": "waits" is concluded where "waits" itself is not derivable. What is not derived cannot be read as false while it is still being worked out. Break the cycle.
  [2]

  $ vivace-logic texts/family_known.logic
  texts/family_known.logic:1: there is no theory family above, or given.
  [2]

  $ vivace-logic nowhere.logic
  nowhere.logic: No such file or directory
  [2]

  $ vivace-logic --most 0 texts/family.logic
  vivace-logic: --most takes a number from 1.
  vivace-logic [--why] [--most N] [--steps N] FILE...
  
  Reads theories, what is known, and questions; checks what must hold, and
  answers what is asked. A file may speak of theories in the files before it,
  and add to what is known in them.
  
  Ends with 0; with 1 where something that must hold does not, or a fact is
  both true and false; with 2 where a file cannot be read or used.
  
    --why     Show why for every answer
    --most N  Show at most N answers to a question (20)
    --steps N Search at most N steps for a question (50000)
    -help     Display this list of options
    --help    Display this list of options
  [2]

A theory alone:

  $ vivace-logic texts/family.logic
  
  read: theory family. Nothing is known or asked in it.

Vivace's waiting cases. "Every bed is dug and sown" (F62), with two of three
beds sown:

  $ cd ../examples/vivace

  $ vivace-logic garden.logic garden-2027-03-22.logic
  
  garden.logic:
  
  read: theory garden. Nothing is known or asked in it.
  
  garden-2027-03-22.logic:
  
  == garden: 22 March ==
  
  must hold:
    the confirmer is not the finisher: holds
    one sowing day: holds
    one opening day: holds
    one quote: holds
    the quote is at most 1200: holds
    open by May: holds
    North Bed in time: holds
  
  ask: garden open()
    FALSE
      false: garden open() (not derivable)
        not by rule "the garden is open": a condition fails
          false: water connected() (not derivable)
      resting on: every true "water connected" is known
  
  ask for any bed b: ready(b)
    b = South Bed
    b = North Bed
    no others
  
  ask for any bed b: not ready(b)
    b = Herb Spiral
    no others
  
  ask for any date d: latest sowing day(d)
    d = 2027-04-10
    no others
  
  confirmed by the checker: 12 (resting in part on a search having covered everything: 6)

That it is open, stated by hand (F21):

  $ vivace-logic garden.logic garden-2027-03-22.logic garden-claimed.logic
  garden-claimed.logic:8: the stated fact garden open(): "garden open" is only worked out, by the rules of the theory, and is not stated. State what it follows from; or, if it may be stated too, list it in the theory under "facts".
  [2]

Each later day says only what is new, and is given after the days it adds to
(L23). Without them:

  $ vivace-logic garden.logic garden-2027-04-07.logic
  garden-2027-04-07.logic:6: nothing known for garden is called 22 March, above or given.
  [2]

"The confirmer is not the finisher" (F15), broken by Ana, and then met by Ben:

  $ vivace-logic garden.logic garden-2027-03-22.logic garden-2027-04-07.logic > $TMPDIR/out
  [1]
  $ sed -n '/^garden-2027-04-07/,$p' $TMPDIR/out
  garden-2027-04-07.logic:
  
  == garden: 7 April, added to 22 March ==
  
  must hold:
    the confirmer is not the finisher: DOES NOT HOLD
      FALSE
        false: for every person p: for every work w: not (confirmed(p, w) and finished(p, w)) (not so for Ana)
          false: for every work w: not (confirmed(Ana, w) and finished(Ana, w)) (not so for opening the garden)
            false: not (confirmed(Ana, opening the garden) and finished(Ana, opening the garden))
              true: confirmed(Ana, opening the garden) and finished(Ana, opening the garden)
                true: confirmed(Ana, opening the garden) (stated: 2027-04-07)
                true: finished(Ana, opening the garden) (stated: 2027-04-06)
    one sowing day: holds
    one opening day: holds
    one quote: holds
    the quote is at most 1200: holds
    open by May: holds
    North Bed in time: holds
  
  ask: garden open()
    TRUE
      true: garden open() (by rule "the garden is open")
        true: water connected() (stated: Ben, 2027-04-05)
        true: for every bed b: ready(b) (so for each of North Bed, South Bed, Herb Spiral)
          true: ready(North Bed) (by rule "a bed is ready", with b = North Bed)
            true: dug over(North Bed) (stated: Ana, 2027-03-05)
            true: sown(North Bed) (by rule "sown on a day", with b = North Bed, d = 2027-03-20)
              true: sown on(North Bed, 2027-03-20) (stated: Ana, 2027-03-20)
          true: ready(South Bed) (by rule "a bed is ready", with b = South Bed)
            true: dug over(South Bed) (stated: Ana, 2027-03-12)
            true: sown(South Bed) (stated: Ana, 2027-03-22)
          true: ready(Herb Spiral) (by rule "a bed is ready", with b = Herb Spiral)
            true: dug over(Herb Spiral) (stated: Ben, 2027-03-13)
            true: sown(Herb Spiral) (stated: Ana, 2027-03-24)
      resting on: every bed is listed
  
  ask for any person p: checked by(opening the garden, p)
    none
  
  confirmed by the checker: 20 (resting in part on a search having covered everything: 12)

  $ vivace-logic garden.logic garden-2027-03-22.logic garden-2027-04-07.logic garden-2027-04-08.logic | sed -n '/ 8 April/,$p' | sed -n '/^ask for/,$p'
  ask for any person p: checked by(opening the garden, p)
    p = Ben
    no others
  
  ask for any person p: checked by(opening the garden, p) and not had a hand in(p, opening the garden)
    none
  
  confirmed by the checker: 29 (resting in part on a search having covered everything: 18)

"At most one" (H7), where a new day replaces the old, and what follows from it:

  $ vivace-logic moving.logic moving-no-notice-day.logic moving-new-day.logic | sed -n '/^moving-new-day/,$p'
  moving-new-day.logic:
  
  == moving: the new day, added to the letter sent ==
  
  must hold:
    one moving day: holds
    one quote from each: holds
  
  ask for any date d: moving day(d)
    d = 2027-06-19
    no others
  
  ask: notice in time(the flat)
    TRUE
      true: notice in time(the flat) (by rule "notice before the move", with h = the flat, d = 2027-04-20, m = 2027-06-19)
        true: notice recorded(the flat, 2027-04-20) (stated: Tom, 2027-04-20)
        true: 2027-04-20 <= 2027-05-01 (worked out)
        true: moving day(2027-06-19) (by rule "the latest", with d = 2027-06-19, r = 2027-05-10)
          true: day recorded(2027-06-19, 2027-05-10) (stated: Mira, 2027-05-10)
          true: not day replaced(2027-06-19, 2027-05-10)
            false: day replaced(2027-06-19, 2027-05-10) (not derivable)
              not by rule "replaced", given day recorded(2027-06-12, 2027-03-02): a condition fails
                false: 2027-05-10 < 2027-03-02 (worked out)
              not by rule "replaced", given day recorded(2027-06-19, 2027-05-10): a condition fails
                false: 2027-05-10 < 2027-05-10 (worked out)
        true: 2027-04-20 < 2027-06-19 (worked out)
      resting on: every true "day recorded" is known
  
  ask for any date d: last day for notice(d)
    d = 2027-05-22
    no others
  
  ask: booking stands(the removal firm)
    FALSE
      false: booking stands(the removal firm) (not derivable)
        not by rule "booked for the day", given booked(the removal firm, 2027-06-12): a condition fails
          false: moving day(2027-06-12) (not derivable)
            not by rule "the latest", given day recorded(2027-06-12, 2027-03-02): a condition fails
              false: not day replaced(2027-06-12, 2027-03-02)
                true: day replaced(2027-06-12, 2027-03-02) (by rule "replaced", with d = 2027-06-12, r = 2027-03-02, e = 2027-06-19, s = 2027-05-10)
                  true: day recorded(2027-06-12, 2027-03-02) (stated: Mira, 2027-03-02)
                  true: day recorded(2027-06-19, 2027-05-10) (stated: Mira, 2027-05-10)
                  true: 2027-03-02 < 2027-05-10 (worked out)
      resting on: every true "booked" is known; every true "day recorded" is known
  
  confirmed by the checker: 11 (resting in part on a search having covered everything: 4)

Two days recorded at once:

  $ vivace-logic moving.logic moving-no-notice-day.logic moving-new-day.logic moving-two-days.logic > $TMPDIR/out
  [1]
  $ sed -n '/^moving-two-days/,$p' $TMPDIR/out
  moving-two-days.logic:
  
  == moving, added to the new day ==
  
  must hold:
    one moving day: DOES NOT HOLD
      FALSE
        false: for every date d: for every date e: if (moving day(d) and moving day(e)) then d = e (not so for 2027-06-19)
          false: for every date e: if (moving day(2027-06-19) and moving day(e)) then 2027-06-19 = e (not so for 2027-06-26)
            false: if (moving day(2027-06-19) and moving day(2027-06-26)) then 2027-06-19 = 2027-06-26
              true: moving day(2027-06-19) and moving day(2027-06-26)
                true: moving day(2027-06-19) (by rule "the latest", with d = 2027-06-19, r = 2027-05-10)
                  true: day recorded(2027-06-19, 2027-05-10) (stated: Mira, 2027-05-10)
                  true: not day replaced(2027-06-19, 2027-05-10)
                    false: day replaced(2027-06-19, 2027-05-10) (not derivable)
                      not by rule "replaced", given day recorded(2027-06-12, 2027-03-02): a condition fails
                        false: 2027-05-10 < 2027-03-02 (worked out)
                      not by rule "replaced", given day recorded(2027-06-19, 2027-05-10): a condition fails
                        false: 2027-05-10 < 2027-05-10 (worked out)
                      not by rule "replaced", given day recorded(2027-06-26, 2027-05-10): a condition fails
                        false: 2027-05-10 < 2027-05-10 (worked out)
                true: moving day(2027-06-26) (by rule "the latest", with d = 2027-06-26, r = 2027-05-10)
                  true: day recorded(2027-06-26, 2027-05-10) (stated: Tom, 2027-05-10)
                  true: not day replaced(2027-06-26, 2027-05-10)
                    false: day replaced(2027-06-26, 2027-05-10) (not derivable)
                      not by rule "replaced", given day recorded(2027-06-12, 2027-03-02): a condition fails
                        false: 2027-05-10 < 2027-03-02 (worked out)
                      not by rule "replaced", given day recorded(2027-06-19, 2027-05-10): a condition fails
                        false: 2027-05-10 < 2027-05-10 (worked out)
                      not by rule "replaced", given day recorded(2027-06-26, 2027-05-10): a condition fails
                        false: 2027-05-10 < 2027-05-10 (worked out)
              false: 2027-06-19 = 2027-06-26 (worked out)
        resting on: every true "day recorded" is known
    one quote from each: holds
  
  ask for any date d: moving day(d)
    d = 2027-06-19
    d = 2027-06-26
    no others
  
  confirmed by the checker: 15 (resting in part on a search having covered everything: 5)

A letter sent, and no day recorded: that the day is known is worked out, and
does not come with the work (F21):

  $ vivace-logic moving.logic moving-no-notice-day.logic
  
  moving.logic:
  
  read: theory moving. Nothing is known or asked in it.
  
  moving-no-notice-day.logic:
  
  == moving: the letter sent ==
  
  must hold:
    one moving day: holds
    one quote from each: holds
  
  ask: notice day known(the flat)
    FALSE
      false: notice day known(the flat) (not derivable)
        not by rule "notice is known": there is no notice recorded(the flat, d)
      resting on: every true "notice recorded" is known
  
  ask: notice in time(the flat)
    FALSE
      false: notice in time(the flat) (not derivable)
        not by rule "notice before the move": there is no notice recorded(the flat, d)
      resting on: every true "notice recorded" is known
  
  ask for any date d: last day for notice(d)
    d = 2027-05-15
    no others
  
  confirmed by the checker: 5 (resting in part on a search having covered everything: 2)
