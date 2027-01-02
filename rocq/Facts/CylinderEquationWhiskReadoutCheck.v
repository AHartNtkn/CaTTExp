(* Check the normalized directed whisking comparison in each orientation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEquationWhiskReadoutModel RunSound.
Local Abbreviation v := var.
Module M := CylinderEquationWhiskReadoutModel.
Local Definition model_comparison_judgment s :=
  j_tm (tel_ctx (M.parameters s))
    (M.comparison s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (M.witness_type s (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
Local Lemma comparison_after : derivable [] (model_comparison_judgment After).
Proof. apply (run_sound [] 52 [] _ M.empty_context). vm_compute. reflexivity. Qed.
Local Lemma comparison_before : derivable [] (model_comparison_judgment Before).
Proof. apply (run_sound [] 52 [] _ M.empty_context). vm_compute. reflexivity. Qed.
Lemma model_comparison s : derivable [] (model_comparison_judgment s).
Proof. destruct s; [exact comparison_after | exact comparison_before]. Qed.
