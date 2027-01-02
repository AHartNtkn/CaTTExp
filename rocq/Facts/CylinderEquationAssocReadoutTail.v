(* Check the normalized directed whisking comparison in each orientation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEquationAssocReadoutModel DirectedArrowEquality ResultTypeFormation Presupposition RunSound.
Local Abbreviation v := var.
Module M := CylinderEquationAssocReadoutModel.
Local Definition model_comparison_judgment s :=
  j_tm (tel_ctx (M.parameters s))
    (M.comparison s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (M.witness_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
Local Definition W := v 10.
Local Definition X := v 6.
Local Definition a s := M.right_a s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2).
Local Definition b s := M.right_b s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1).
Local Definition origin s := M.native_start s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition middle s := M.normalized_start s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition target s := M.arrow_S s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition D s := tel_ctx (M.parameters s).
Local Lemma context_typed s : derivable [] (j_ctx (D s)).
Proof. destruct s; apply (run_sound [] 24 [] _ M.empty_context); vm_compute; reflexivity. Qed.
Local Definition tail_judgment s := j_tm (D s) (M.normalized s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
  (eqT (cellT s W X (a s) (b s)) (middle s) (target s)).
Local Definition head_judgment s := j_tm (D s) (M.adjust s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
  (eqT (cellT s W X (a s) (b s)) (origin s) (middle s)).
Lemma tail_after : derivable [] (tail_judgment After).
Proof. apply (run_at_sound [] 64 64 _ _ (context_typed After)). vm_compute. reflexivity. Qed.
Lemma tail_before : derivable [] (tail_judgment Before).
Proof. apply (run_at_sound [] 64 64 _ _ (context_typed Before)). vm_compute. reflexivity. Qed.
