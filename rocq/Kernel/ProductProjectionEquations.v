(* Def 20 and G.2.10 of the completion criteria.
   The two projection equations for (prod) in spec/kernel-summary.md §6. *)
From CaTTExp.Kernel Require Import Operations.
Import ListNotations.

Definition binary_product_projection (first : bool) A B :=
  if first then proj1 A B else proj2 A B.

Definition binary_product_projection_equation (first : bool) A B c :=
  let X := if first then A else B in
  let P := gen (mix_sg A B) 0 in
  let Q := times A B in
  let m := gen (mix_sg A B) 1 in
  let leg := gen (times_sg A B) (if first then 1 else 2) in
  let p := thenm P Q X (cong_T star P Q c) leg in
  eqT (maps [A; B] X) (term (postc (map_cel [A; B] P m) X p))
    (binary_product_projection first A B).
