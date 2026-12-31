(* Comparing two pasted endpoint paths through a binary projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Definition cylinder_endpoint_pasting_path W X B C D F l r k :=
  let middle := unary_map_span W X B C D l r in
  unary_map_span W X D C F (reverse_map_equality W X C D middle) k.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 3) (v 5);
   eqq (v 0) (v 1) (v 3) (v 5) (v 9)
     (cylinder_endpoint_pasting_path (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))].

Definition cylinder_endpoint_pasting_type W X B C D F l r k j :=
  eqq W X B F (cylinder_endpoint_chain W X B C F l j) (cylinder_endpoint_chain W X B D F r k).

Definition cylinder_endpoint_pasting W X B C D F l r k j h :=
  gencoh parameters
    (cylinder_endpoint_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W; X; B; C; D; F; l; r; k; j; h].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem cylinder_endpoint_pasting_typed Sigma Gamma W X B C D F l r k j h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma D (mapT W X)) -> derivable Sigma (j_tm Gamma F (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X B C)) -> derivable Sigma (j_tm Gamma r (eqm W X B D)) ->
  derivable Sigma (j_tm Gamma k (eqm W X D F)) -> derivable Sigma (j_tm Gamma j (eqm W X C F)) ->
  derivable Sigma (j_tm Gamma h (eqq W X C F j (cylinder_endpoint_pasting_path W X B C D F l r k))) ->
  derivable Sigma (j_tm Gamma (cylinder_endpoint_pasting W X B C D F l r k j h)
    (cylinder_endpoint_pasting_type W X B C D F l r k j)).
Proof.
  intros W_type X_type B_type C_type D_type F_type l_type r_type k_type j_type h_type.
  set (D0 := tel_ctx parameters).
  set (M := cylinder_endpoint_pasting_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [h; j; k; r; l; F; D; C; B; X; W]).
  assert (formed : derivable Sigma (j_ty D0 M)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D0 M args) (M[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.
