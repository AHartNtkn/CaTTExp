From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19RestrictedFullnessClassifier.
From CaTTExp.Facts Require Import TransportFamilyRestriction SharedArgumentSubstitution.

(* The FC width in this synthetic context is one carrier plus one El. *)
Local Definition d_components := entry_size (over_cell (var 0) (var 0) [] None) + 1.

(* Extraction shares the first stream value across checker gates. *)
Local Definition fullness_e_values := tabulate (fun _ =>
  let k := d_components in
  let H := gen (wk_sg k fullness_arrows) in
  let Q := gen (wk_sg k fullness_fillers) in
  let X := var (fib_size + k) in
  let a := thenm (Q 0) (H 0) X (Q 1) (H 1) in
  let b := thenm (Q 0) (H 0) X (Q 1) (H 2) in
  let d := Cel (view (cell To 0 (maps [H 0] X) (H 1) (H 2))) (var 2) in
  let f := term (pre (Q 0) (Q 1) d) in
  fld d_over (cell Eq 0 (cell To 0 (maps [Q 0] X) a b) f (Q 2))) 0.

Local Definition fullness_e := Streams.hd fullness_e_values.

Definition full_tensor_fixture w c :=
  tensor_fixture_at (valued_by w c [] fullness_e).
