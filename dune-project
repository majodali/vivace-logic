(lang dune 3.16)

(name vivace_logic)

(generate_opam_files true)

(source
 (github majodali/vivace-logic))

(package
 (name vivace_logic)
 (synopsis "A prototype logic metamodel for Vivace: construct, evaluate, solve, transform")
 (depends
  (ocaml
   (>= 5.3))))
