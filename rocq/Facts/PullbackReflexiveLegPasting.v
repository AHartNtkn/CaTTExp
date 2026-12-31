(* A cone morphism whose leg map comparison is the drop has the inverse associator. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   mapT (v 0) (v 2); eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 4) (v 5))].

Definition pullback_reflexive_leg_pasting_type W U E X k e p c d :=
  let composite := thenm W U E k e in
  let left := thenm W U X k (thenm U E X e p) in
  let right := thenm W E X composite p in
  eqq W X left right
    (Lc W U E X k e p c composite d d)
    (reverse_map_equality W X right left (assoc3 W U E X k e p)).

Definition pullback_reflexive_leg_pasting W U E X k e p c d :=
  gencoh parameters
    (pullback_reflexive_leg_pasting_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; U; E; X; k; e; p; c; d].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem pullback_reflexive_leg_pasting_typed Sigma Gamma W U E X k e p c d :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) -> derivable Sigma (j_tm Gamma e (mapT U E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma c (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (eqm W E c (thenm W U E k e))) ->
  derivable Sigma (j_tm Gamma (pullback_reflexive_leg_pasting W U E X k e p c d)
    (pullback_reflexive_leg_pasting_type W U E X k e p c d)).
Proof.
  intros W_type U_type E_type X_type k_type e_type p_type c_type d_type.
  set (D := tel_ctx parameters).
  set (M := pullback_reflexive_leg_pasting_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [d; c; p; e; k; X; E; U; W]).
  assert (formed : derivable Sigma (j_ty D M)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D M args) (M[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.
