From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19RestrictedFullnessClassifier.
From CaTTExp.Facts Require Import TransportFamilyRestriction SharedArgumentSubstitution FullStarFillers.

(* The FC width in this synthetic context is one carrier plus one El. *)
Local Definition d_components := entry_size (over_cell (var 0) (var 0) [] None) + 1.

(* Extraction shares the first stream value across checker gates. *)
Local Definition fullness_e_values := tabulate (fun _ =>
  let A := full_star_filler_type Cart Before (var fib_size) (vs 0 fib_size)
    d_components (var 2) in
  fld d_over A) 0.

Local Definition fullness_e := Streams.hd fullness_e_values.

Local Lemma filler_classifier_exact :
  full_star_fillers Cart Before (var fib_size) (vs 0 fib_size) = fullness_fillers.
Proof. reflexivity. Qed.

Definition full_tensor_fixture w c :=
  tensor_fixture_at (valued_by w c [] fullness_e).
