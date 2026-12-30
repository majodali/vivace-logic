The command: what must hold is checked, and what is asked is answered.

  $ vivace-logic ../examples/passport.logic
  
  == travel ==
  
  must hold:
    one expiry: holds
  
  ask: valid for(ana, tokyo)
    FALSE
      false: valid for(ana, tokyo) (not derivable)
        not by rule "valid for a trip": there is no expires(ana, expiry)
      resting on: every true "expires" is known; every true "valid for" is known
  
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
          true: for every date d: for every date e: if (expires(ana, d) and expires(ana, e)) then d = e (there is nothing to go through)
          true: for every date d: for every date e: if (expires(ben, d) and expires(ben, e)) then d = e (so for each of 2029-03-01)
            true: for every date e: if (expires(ben, 2029-03-01) and expires(ben, e)) then 2029-03-01 = e (so for each of 2029-03-01)
              true: if (expires(ben, 2029-03-01) and expires(ben, 2029-03-01)) then 2029-03-01 = 2029-03-01
                true: 2029-03-01 = 2029-03-01 (worked out)
        resting on: every true "expires" is known; every traveller is listed
  
  ask: valid for(ana, tokyo)
    FALSE
      false: valid for(ana, tokyo) (not derivable)
        not by rule "valid for a trip": there is no expires(ana, expiry)
      resting on: every true "expires" is known; every true "valid for" is known
  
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
  answers what is asked. A file may speak of theories in the files before it.
  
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
