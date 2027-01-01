(* Postcomposition preserves reflexivity of map identifications. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  DiagonalRetractionPasting Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters := [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2)].
Local Definition conclusion W X B a p :=
  let ap := thenm W X B a p in
  eqq W B ap ap (DiagonalRetractionPasting.post W X B a a p (reflT (mapT W X) a))
    (reflT (mapT W B) ap).

Definition post_path_reflexivity W X B a p :=
  gencoh parameters (conclusion (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;B;a;p].

Theorem post_path_reflexivity_typed Sigma Gamma W X B a p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma (post_path_reflexivity W X B a p) (conclusion W X B a p)).
Proof.
  intros W_type X_type B_type a_type p_type.
  set (D := tel_ctx parameters).
  set (C := conclusion (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p;a;B;X;W]).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 25 [] _ empty). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 20); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
