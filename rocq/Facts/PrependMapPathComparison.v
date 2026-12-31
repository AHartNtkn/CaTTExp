(* Prepending a common map equality preserves a comparison of the remaining path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 3) (v 4); eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 7)].
Local Definition chain W X a b c h k :=
  glue (mH W X) [a; b; c] [(0, 1, h); (1, 2, k)] 0 2.

Definition prepend_map_path_comparison_type W X a b c h k l :=
  eqq W X a c (chain W X a b c h l) (chain W X a b c h k).
Definition prepend_map_path_comparison W X a b c h k l comparison :=
  gencoh parameters (prepend_map_path_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; X; a; b; c; h; k; l; comparison].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem prepend_map_path_comparison_typed Σ Γ W X a b c h k l comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) -> derivable Σ (j_tm Γ k (eqm W X b c)) ->
  derivable Σ (j_tm Γ l (eqm W X b c)) -> derivable Σ (j_tm Γ comparison (eqq W X b c k l)) ->
  derivable Σ (j_tm Γ (prepend_map_path_comparison W X a b c h k l comparison)
    (prepend_map_path_comparison_type W X a b c h k l)).
Proof.
  intros W_type X_type a_type b_type c_type h_type k_type l_type comparison_type.
  set (D := tel_ctx parameters).
  set (C := prepend_map_path_comparison_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [comparison; l; k; h; c; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
