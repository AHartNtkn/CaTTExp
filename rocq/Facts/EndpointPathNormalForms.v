(* Normal forms of the two endpoint paths in the lift transport. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedEndpointTransportLaws
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition path_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 5) (v 4)].
Local Definition nested_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3);
   eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 6) (v 5)].

Definition three_endpoint_paths W X a b c d l m n :=
  glue (mH W X) [d; c; b; a] [(0, 1, n); (1, 2, m); (2, 3, l)] 0 3.
Definition nested_endpoint_paths W X a b c d e l m n p :=
  glue (mH W X) [e; d; a] [(0, 1, p); (1, 2, three_endpoint_paths W X a b c d l m n)] 0 2.

Definition endpoint_path_remove_unit_type W X a b c d l m n :=
  eqq W X d a (four_endpoint_paths W X a b b c d l (reflT (mapT W X) b) m n)
    (three_endpoint_paths W X a b c d l m n).
Definition endpoint_path_remove_unit W X a b c d l m n :=
  gencoh path_parameters
    (endpoint_path_remove_unit_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; c; d; l; m; n].

Definition endpoint_path_nesting_type W X a b c d e l m n p :=
  eqq W X e a (four_endpoint_paths W X a b c d e l m n p)
    (nested_endpoint_paths W X a b c d e l m n p).
Definition endpoint_path_nesting W X a b c d e l m n p :=
  gencoh nested_parameters
    (endpoint_path_nesting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; X; a; b; c; d; e; l; m; n; p].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem endpoint_path_remove_unit_typed Σ Γ W X a b c d l m n :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X b a)) -> derivable Σ (j_tm Γ m (eqm W X c b)) ->
  derivable Σ (j_tm Γ n (eqm W X d c)) ->
  derivable Σ (j_tm Γ (endpoint_path_remove_unit W X a b c d l m n) (endpoint_path_remove_unit_type W X a b c d l m n)).
Proof.
  intros W_type X_type a_type b_type c_type d_type l_type m_type n_type.
  set (D := tel_ctx path_parameters).
  set (C := endpoint_path_remove_unit_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [n; m; l; d; c; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 31 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 23). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem endpoint_path_nesting_typed Σ Γ W X a b c d e l m n p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) -> derivable Σ (j_tm Γ e (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X b a)) -> derivable Σ (j_tm Γ m (eqm W X c b)) ->
  derivable Σ (j_tm Γ n (eqm W X d c)) -> derivable Σ (j_tm Γ p (eqm W X e d)) ->
  derivable Σ (j_tm Γ (endpoint_path_nesting W X a b c d e l m n p) (endpoint_path_nesting_type W X a b c d e l m n p)).
Proof.
  intros W_type X_type a_type b_type c_type d_type e_type l_type m_type n_type p_type.
  set (D := tel_ctx nested_parameters).
  set (C := endpoint_path_nesting_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; n; m; l; e; d; c; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 31 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 23). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
