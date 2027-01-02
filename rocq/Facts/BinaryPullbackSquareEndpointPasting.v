(* Unary path algebra for evaluating a binary pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition route_e W X left nested flat outer middle beta posted associate endpoint :=
  chain W X left outer middle
    (chain W X left nested outer beta (chain W X nested flat outer posted associate))
    (reverse W X middle outer endpoint).
Local Definition route_square W X ep a b qt at_ep square at_qt :=
  chain W X a qt b (chain W X a ep qt at_ep square) (reverse W X b qt at_qt).

Definition normalized_square_endpoint_path W X left left_nested left_flat ep qt right_flat right_nested right
  left_beta inner_e associate_e square right_beta inner_s associate_s :=
  let to_E := chain W X left left_nested left_flat left_beta inner_e in
  let to_S := chain W X right right_nested right_flat right_beta inner_s in
  chain W X left right_flat right
    (chain W X left left_flat right_flat to_E
      (three (mH W X) left_flat ep qt right_flat associate_e square associate_s))
    (reverse W X right right_flat to_S).
Local Definition normalized W X left left_nested left_flat ep qt right_flat right_nested right
  left_beta inner_e associate_e square right_beta inner_s associate_s observed :=
  eqq W X left right observed
    (normalized_square_endpoint_path W X left left_nested left_flat ep qt right_flat right_nested right
      left_beta inner_e associate_e square right_beta inner_s associate_s).

Local Definition params :=
  [star;
   star;
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 6) (v 5);
   eqm (v 0) (v 1) (v 5) (v 8);
   eqm (v 0) (v 1) (v 7) (v 8);
   eqm (v 0) (v 1) (v 11) (v 10);
   eqm (v 0) (v 1) (v 10) (v 9);
   eqm (v 0) (v 1) (v 9) (v 8);
   eqm (v 0) (v 1) (v 2) (v 6);
   eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 1) (v 11) (v 7);
   eqm (v 0) (v 1) (v 7) (v 11);
   eqm (v 0) (v 1) (v 2) (v 7);
   eqm (v 0) (v 1) (v 2) (v 11);
   eqq (v 0) (v 1) (v 2) (v 6) (v 21) (route_e (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 12) (v 13) (v 14) (v 15));
   eqq (v 0) (v 1) (v 6) (v 7) (v 22) (route_square (v 0) (v 1) (v 5) (v 6) (v 7) (v 8) (v 15) (v 16) (v 17));
   eqq (v 0) (v 1) (v 11) (v 7) (v 23) (route_e (v 0) (v 1) (v 11) (v 10) (v 9) (v 8) (v 7) (v 18) (v 19) (v 20) (v 17));
   eqq (v 0) (v 1) (v 7) (v 11) (v 24) (reverse (v 0) (v 1) (v 11) (v 7) (v 23));
   eqq (v 0) (v 1) (v 2) (v 7) (v 25) (chain (v 0) (v 1) (v 2) (v 6) (v 7) (v 21) (v 22));
   eqq (v 0) (v 1) (v 2) (v 11) (v 26) (chain (v 0) (v 1) (v 2) (v 7) (v 11) (v 25) (v 24))].
Local Definition template :=
  normalized (v 32) (v 31) (v 30) (v 29) (v 28) (v 27) (v 24) (v 23) (v 22) (v 21) (v 20) (v 19) (v 18) (v 16) (v 14) (v 13) (v 12) (v 6).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma checked_template : side_holds (s_coherent (tel_ctx params) template).
Proof. apply (coherent_b_sound 60). vm_compute. reflexivity. Qed.

Definition binary_pullback_square_endpoint_pasting
  W X left left_nested left_flat ep composite_e composite_s qt right_flat right_nested right left_beta inner_e associate_e at_ep square at_qt right_beta inner_s associate_s observed_e observed_square observed_s observed_reverse observed_first observed normalize_e normalize_mid normalize_s normalize_rev normalize_first normalize_last :=
  coh (tel_ctx params) template [normalize_last; normalize_first; normalize_rev; normalize_s; normalize_mid; normalize_e; observed; observed_first; observed_reverse; observed_s; observed_square; observed_e; associate_s; inner_s; right_beta; at_qt; square; at_ep; associate_e; inner_e; left_beta; right; right_nested; right_flat; qt; composite_s; composite_e; ep; left_flat; left_nested; left; X; W].

Theorem binary_pullback_square_endpoint_pasting_typed Σ Γ
  W X left left_nested left_flat ep composite_e composite_s qt right_flat right_nested right left_beta inner_e associate_e at_ep square at_qt right_beta inner_s associate_s observed_e observed_square observed_s observed_reverse observed_first observed normalize_e normalize_mid normalize_s normalize_rev normalize_first normalize_last :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ left (mapT W X)) ->
  derivable Σ (j_tm Γ left_nested (mapT W X)) ->
  derivable Σ (j_tm Γ left_flat (mapT W X)) ->
  derivable Σ (j_tm Γ ep (mapT W X)) ->
  derivable Σ (j_tm Γ composite_e (mapT W X)) ->
  derivable Σ (j_tm Γ composite_s (mapT W X)) ->
  derivable Σ (j_tm Γ qt (mapT W X)) ->
  derivable Σ (j_tm Γ right_flat (mapT W X)) ->
  derivable Σ (j_tm Γ right_nested (mapT W X)) ->
  derivable Σ (j_tm Γ right (mapT W X)) ->
  derivable Σ (j_tm Γ left_beta (eqm W X left left_nested)) ->
  derivable Σ (j_tm Γ inner_e (eqm W X left_nested left_flat)) ->
  derivable Σ (j_tm Γ associate_e (eqm W X left_flat ep)) ->
  derivable Σ (j_tm Γ at_ep (eqm W X composite_e ep)) ->
  derivable Σ (j_tm Γ square (eqm W X ep qt)) ->
  derivable Σ (j_tm Γ at_qt (eqm W X composite_s qt)) ->
  derivable Σ (j_tm Γ right_beta (eqm W X right right_nested)) ->
  derivable Σ (j_tm Γ inner_s (eqm W X right_nested right_flat)) ->
  derivable Σ (j_tm Γ associate_s (eqm W X right_flat qt)) ->
  derivable Σ (j_tm Γ observed_e (eqm W X left composite_e)) ->
  derivable Σ (j_tm Γ observed_square (eqm W X composite_e composite_s)) ->
  derivable Σ (j_tm Γ observed_s (eqm W X right composite_s)) ->
  derivable Σ (j_tm Γ observed_reverse (eqm W X composite_s right)) ->
  derivable Σ (j_tm Γ observed_first (eqm W X left composite_s)) ->
  derivable Σ (j_tm Γ observed (eqm W X left right)) ->
  derivable Σ (j_tm Γ normalize_e (eqq W X left composite_e observed_e (route_e W X left left_nested left_flat ep composite_e left_beta inner_e associate_e at_ep))) ->
  derivable Σ (j_tm Γ normalize_mid (eqq W X composite_e composite_s observed_square (route_square W X ep composite_e composite_s qt at_ep square at_qt))) ->
  derivable Σ (j_tm Γ normalize_s (eqq W X right composite_s observed_s (route_e W X right right_nested right_flat qt composite_s right_beta inner_s associate_s at_qt))) ->
  derivable Σ (j_tm Γ normalize_rev (eqq W X composite_s right observed_reverse (reverse W X right composite_s observed_s))) ->
  derivable Σ (j_tm Γ normalize_first (eqq W X left composite_s observed_first (chain W X left composite_e composite_s observed_e observed_square))) ->
  derivable Σ (j_tm Γ normalize_last (eqq W X left right observed (chain W X left composite_s right observed_first observed_reverse))) ->
  derivable Σ (j_tm Γ (binary_pullback_square_endpoint_pasting W X left left_nested left_flat ep composite_e composite_s qt right_flat right_nested right left_beta inner_e associate_e at_ep square at_qt right_beta inner_s associate_s observed_e observed_square observed_s observed_reverse observed_first observed normalize_e normalize_mid normalize_s normalize_rev normalize_first normalize_last)
    (normalized W X left left_nested left_flat ep qt right_flat right_nested right left_beta inner_e associate_e square right_beta inner_s associate_s observed)).
Proof.
  intros W_t X_t left_t left_nested_t left_flat_t ep_t composite_e_t composite_s_t qt_t right_flat_t right_nested_t right_t left_beta_t inner_e_t associate_e_t at_ep_t square_t at_qt_t right_beta_t inner_s_t associate_s_t observed_e_t observed_square_t observed_s_t observed_reverse_t observed_first_t observed_t normalize_e_t normalize_mid_t normalize_s_t normalize_rev_t normalize_first_t normalize_last_t.
  set (D := tel_ctx params).
  set (args := [normalize_last; normalize_first; normalize_rev; normalize_s; normalize_mid; normalize_e; observed; observed_first; observed_reverse; observed_s; observed_square; observed_e; associate_s; inner_s; right_beta; at_qt; square; at_ep; associate_e; inner_e; left_beta; right; right_nested; right_flat; qt; composite_s; composite_e; ep; left_flat; left_nested; left; X; W]).
  assert (formed : derivable Σ (j_ty D template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 55 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D template args) (template[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply checked_template|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_t).
Qed.
