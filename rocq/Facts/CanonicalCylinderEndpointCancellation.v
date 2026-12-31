(* Cancelling intermediate endpoint paths in the canonical cylinder comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderAgreement CanonicalCylinderContractionEndpoints CanonicalCylinderEndpointMove CanonicalCylinderEndpointNormalization
  CanonicalCylinderPostcomposition CylinderEndpointProjection CylinderPostcomposition DirectedPullbackCylinder
  CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryCanonicalCylinder UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition span := unary_map_span.
Local Definition word_d W X V U P Q betaU betaV m :=
  chain W X V Q U betaV (reverse W X U Q (chain W X U P Q betaU (reverse W X Q P m))).
Local Definition word_e W X U L P betaU hE := chain W X U P L betaU (reverse W X L P hE).
Local Definition word_f W X V R Q betaV hS := chain W X V Q R betaV (reverse W X R Q hS).
Local Definition canonical_word W X L R P Q hE hS move :=
  chain W X L Q R (chain W X L P Q hE (reverse W X Q P move)) (reverse W X R Q hS).
Local Definition cancelled_type W X L R P Q hE hS move actual :=
  eqq W X L R actual (canonical_word W X L R P Q hE hS move).
Local Definition parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 5) (v 7); eqm (v 0) (v 1) (v 2) (v 6);
  eqm (v 0) (v 1) (v 3) (v 7); eqm (v 0) (v 1) (v 7) (v 6);
  eqm (v 0) (v 1) (v 5) (v 4); eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
  eqm (v 0) (v 1) (v 2) (v 3);
  eqq (v 0) (v 1) (v 5) (v 4) (v 13) (word_d (v 0) (v 1) (v 5) (v 4) (v 6) (v 7) (v 8) (v 9) (v 12));
  eqq (v 0) (v 1) (v 4) (v 2) (v 14) (word_e (v 0) (v 1) (v 4) (v 2) (v 6) (v 8) (v 10));
  eqq (v 0) (v 1) (v 5) (v 3) (v 15) (word_f (v 0) (v 1) (v 5) (v 3) (v 7) (v 9) (v 11));
  eqq (v 0) (v 1) (v 2) (v 3) (v 16) (span (v 0) (v 1) (v 4) (v 2) (v 3) (v 14)
    (span (v 0) (v 1) (v 5) (v 4) (v 3) (v 13) (v 15)))].
Local Definition cancel W X L R U V P Q betaU betaV hE hS move d e f actual d_eq e_eq f_eq actual_eq :=
  gencoh parameters (cancelled_type (v 0) (v 1) (v 2) (v 3) (v 6) (v 7) (v 10) (v 11) (v 12) (v 16))
    [W; X; L; R; U; V; P; Q; betaU; betaV; hE; hS; move; d; e; f; actual; d_eq; e_eq; f_eq; actual_eq].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma cancel_typed Sigma Gamma W X L R U V P Q betaU betaV hE hS move d e f actual d_eq e_eq f_eq actual_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma L (mapT W X)) -> derivable Sigma (j_tm Gamma R (mapT W X)) ->
  derivable Sigma (j_tm Gamma U (mapT W X)) -> derivable Sigma (j_tm Gamma V (mapT W X)) ->
  derivable Sigma (j_tm Gamma P (mapT W X)) -> derivable Sigma (j_tm Gamma Q (mapT W X)) ->
  derivable Sigma (j_tm Gamma betaU (eqm W X U P)) -> derivable Sigma (j_tm Gamma betaV (eqm W X V Q)) ->
  derivable Sigma (j_tm Gamma hE (eqm W X L P)) -> derivable Sigma (j_tm Gamma hS (eqm W X R Q)) ->
  derivable Sigma (j_tm Gamma move (eqm W X Q P)) ->
  derivable Sigma (j_tm Gamma d (eqm W X V U)) -> derivable Sigma (j_tm Gamma e (eqm W X U L)) ->
  derivable Sigma (j_tm Gamma f (eqm W X V R)) -> derivable Sigma (j_tm Gamma actual (eqm W X L R)) ->
  derivable Sigma (j_tm Gamma d_eq (eqq W X V U d (word_d W X V U P Q betaU betaV move))) ->
  derivable Sigma (j_tm Gamma e_eq (eqq W X U L e (word_e W X U L P betaU hE))) ->
  derivable Sigma (j_tm Gamma f_eq (eqq W X V R f (word_f W X V R Q betaV hS))) ->
  derivable Sigma (j_tm Gamma actual_eq (eqq W X L R actual (span W X U L R e (span W X V U R d f)))) ->
  derivable Sigma (j_tm Gamma (cancel W X L R U V P Q betaU betaV hE hS move d e f actual d_eq e_eq f_eq actual_eq)
    (cancelled_type W X L R P Q hE hS move actual)).
Proof.
  intros W_type X_type L_type R_type U_type V_type P_type Q_type betaU_type betaV_type hE_type hS_type move_type
    d_type e_type f_type actual_type d_eq_type e_eq_type f_eq_type actual_eq_type.
  set (D := tel_ctx parameters).
  set (C := cancelled_type (v 20) (v 19) (v 18) (v 17) (v 14) (v 13) (v 10) (v 9) (v 8) (v 4)).
  set (args := [actual_eq; f_eq; e_eq; d_eq; actual; f; e; d; move; hS; hE; betaV; betaU; Q; P; V; U; R; L; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 67 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 50). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma chain_inputs_typed Sigma Gamma W X a b c l r :
  derivable Sigma (j_tm Gamma (chain W X a b c l r) (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma l (eqm W X a b)) /\ derivable Sigma (j_tm Gamma r (eqm W X b c)).
Proof.
  intro H. apply term_derivation_iff in H as (ps & row & checked).
  set (D := [eqm (v 5) (v 4) (v 2) (v 1); eqm (v 4) (v 3) (v 2) (v 1);
    mapT (v 3) (v 2); mapT (v 2) (v 1); mapT (v 1) (v 0); star; star]).
  change (Some ([j_ty D (eqm (v 6) (v 5) (v 4) (v 2)); j_side (s_coherent D (eqm (v 6) (v 5) (v 4) (v 2)));
    j_sub Gamma [r;l;c;b;a;X;W] D], eqm W X a c) = Some (ps, eqm W X a c)) in row.
  injection row as <-.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as substitution.
  apply substitution_iff in substitution as [_ args].
  apply arguments_ext_iff in args as [rest right].
  apply arguments_ext_iff in rest as [_ left].
  split; assumption.
Qed.

Local Lemma reverse_input_typed Sigma Gamma W X a b p :
  derivable Sigma (j_tm Gamma (reverse W X a b p) (eqm W X b a)) ->
  derivable Sigma (j_tm Gamma p (eqm W X a b)).
Proof.
  intro typed. apply term_derivation_iff in typed as (ps & row & checked).
  set (D := [eqm (v 3) (v 2) (v 1) (v 0); mapT (v 2) (v 1); mapT (v 1) (v 0); star; star]).
  change (Some ([j_ty D (eqm (v 4) (v 3) (v 1) (v 2)); j_side (s_coherent D (eqm (v 4) (v 3) (v 1) (v 2)));
    j_sub Gamma [p;b;a;X;W] D], eqm W X b a) = Some (ps, eqm W X b a)) in row.
  injection row as <-.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as substitution.
  apply substitution_iff in substitution as [_ args].
  apply arguments_ext_iff in args as [_ input].
  exact input.
Qed.

Section Canonical.
Context (side : side) (W E S X a b A B z w p t l r h : tm).
Local Definition left := CanonicalCylinderAgreement.left side W E X a b z p.
Local Definition right := CanonicalCylinderAgreement.right side W S X A B w t.
Local Definition zp := CanonicalCylinderAgreement.zp side W E X a b z p.
Local Definition wt := CanonicalCylinderAgreement.wt side W S X A B w t.
Local Definition pa := CanonicalCylinderAgreement.pa W E X a p.
Local Definition pb := CanonicalCylinderAgreement.pb W E X b p.
Local Definition tA := CanonicalCylinderAgreement.tA W S X A t.
Local Definition tB := CanonicalCylinderAgreement.tB W S X B t.
Local Definition pz := CanonicalCylinderAgreement.pz side W E X a b z p.
Local Definition tw := CanonicalCylinderAgreement.tw side W S X A B w t.
Local Definition select := CanonicalCylinderContractionEndpoints.select.
Local Definition evaluated k which := CylinderEndpointProjection.evaluate side W I_ X k (Iend which).
Local Definition L which := evaluated left which.
Local Definition R which := evaluated right which.
Local Definition U which := evaluated zp which.
Local Definition V which := evaluated wt which.
Local Definition P which := select which pa pb.
Local Definition Q which := select which tA tB.
Local Definition betaU (which : bool) := unary_cylinder_part side W X pa pb pz (if which then 2 else 1).
Local Definition betaV (which : bool) := unary_cylinder_part side W X tA tB tw (if which then 2 else 1).
Local Definition hE which := CanonicalCylinderContractionEndpoints.supplied side W E X a b z p which.
Local Definition hS which := CanonicalCylinderContractionEndpoints.supplied side W S X A B w t which.
Local Definition move which := select which l r.
Local Definition d which := CanonicalCylinderEndpointNormalization.d side W E S X a b A B z w p t l r h which.
Local Definition e which := CanonicalCylinderEndpointNormalization.e side W E X a b z p which.
Local Definition f which := CanonicalCylinderEndpointNormalization.f side W S X A B w t which.
Local Definition q2 which := CanonicalCylinderEndpointNormalization.q2 side W E S X a b A B z w p t l r h which.
Local Definition d_eq which := base_change_endpoint_computation side W E S X a b A B z w p t l r h which.
Local Definition e_eq which := left_endpoint_computation side W E X a b z p which.
Local Definition f_eq which := right_endpoint_computation side W S X A B w t which.
Local Definition q2_eq which := canonical_cylinder_endpoint_normalization side W E S X a b A B z w p t l r h which.

Definition canonical_cylinder_endpoint_path which :=
  canonical_word W X (L which) (R which) (P which) (Q which) (hE which) (hS which) (move which).
Definition canonical_cylinder_endpoint_path_computation which :=
  cancel W X (L which) (R which) (U which) (V which) (P which) (Q which) (betaU which) (betaV which)
    (hE which) (hS which) (move which) (d which) (e which) (f which) (q2 which) (d_eq which) (e_eq which) (f_eq which) (q2_eq which).

Local Lemma endpoint_change_word_shape which :
  base_change_endpoint_word side W E S X a b A B z w p t l r which =
  word_d W X (V which) (U which) (P which) (Q which) (betaU which) (betaV which) (move which).
Proof.
  unfold base_change_endpoint_word, word_d.
  cbv [CanonicalCylinderContractionEndpoints.V CanonicalCylinderContractionEndpoints.U
    CanonicalCylinderContractionEndpoints.canonical_at_end CanonicalCylinderContractionEndpoints.select
    CanonicalCylinderContractionEndpoints.tA CanonicalCylinderContractionEndpoints.tB CanonicalCylinderContractionEndpoints.tw
    CanonicalCylinderContractionEndpoints.wt CanonicalCylinderContractionEndpoints.zp CanonicalCylinderContractionEndpoints.start
    CanonicalCylinderContractionEndpoints.finish CanonicalCylinderContractionEndpoints.pa CanonicalCylinderContractionEndpoints.pb
    CanonicalCylinderContractionEndpoints.pz CanonicalCylinderEndpointMove.start CanonicalCylinderEndpointMove.finish
    CanonicalCylinderEndpointMove.u CanonicalCylinderEndpointMove.v CanonicalCylinderEndpointMove.m CanonicalCylinderEndpointMove.left_beta
    CanonicalCylinderEndpointMove.right_beta CanonicalCylinderEndpointMove.inverse_l CanonicalCylinderEndpointMove.inverse_r
    CanonicalCylinderAgreement.zp CanonicalCylinderAgreement.wt U V P Q betaU betaV pa pb tA tB zp wt tw pz move select].
  destruct which; cbv beta iota zeta; unfold evaluated;
    change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval;
    now rewrite !CanonicalCylinderPostcomposition.interval_eval_shape.
Qed.

Local Opaque cylinder_endpoint_chain reverse_map_equality
  CylinderEndpointProjection.evaluate CylinderEndpointProjection.evaluated_equation.

Theorem canonical_cylinder_endpoint_path_computation_typed Sigma Gamma which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma (canonical_cylinder_agreement side W E S X a b A B z w p t l r h)
    (canonical_cylinder_agreement_type side W E S X a b A B z w p t)) ->
  derivable Sigma (j_tm Gamma (canonical_cylinder_endpoint_path_computation which)
    (eqq W X (L which) (R which) (q2 which) (canonical_cylinder_endpoint_path which))).
Proof.
  intros registry W_type X_type checked.
  destruct (canonical_cylinder_contraction_endpoints_typed side W E S X a b A B z w p t l r h which Sigma Gamma
    registry W_type X_type checked) as (d_checked & e_checked & f_checked).
  pose proof (canonical_cylinder_endpoint_normalization_typed side W E S X a b A B z w p t l r h which Sigma Gamma
    registry W_type X_type checked) as q2_checked.
  rewrite endpoint_change_word_shape in d_checked.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_checked)))
    as [d_type d_word_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry e_checked)))
    as [e_type e_word_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry f_checked)))
    as [f_type f_word_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry q2_checked)))
    as [q2_type _].
  destruct (chain_inputs_typed Sigma Gamma W X (V which) (Q which) (U which) (betaV which) _ d_word_type)
    as [betaV_type inverse_change_type].
  pose proof (reverse_input_typed Sigma Gamma W X (U which) (Q which) _ inverse_change_type) as change_type.
  destruct (chain_inputs_typed Sigma Gamma W X (U which) (P which) (Q which) (betaU which) _ change_type)
    as [betaU_type inverse_move_type].
  pose proof (reverse_input_typed Sigma Gamma W X (Q which) (P which) (move which) inverse_move_type) as move_type.
  destruct (chain_inputs_typed Sigma Gamma W X (U which) (P which) (L which) (betaU which) _ e_word_type)
    as [_ inverse_hE_type].
  destruct (chain_inputs_typed Sigma Gamma W X (V which) (Q which) (R which) (betaV which) _ f_word_type)
    as [_ inverse_hS_type].
  pose proof (reverse_input_typed Sigma Gamma W X (L which) (P which) (hE which) inverse_hE_type) as hE_type.
  pose proof (reverse_input_typed Sigma Gamma W X (R which) (Q which) (hS which) inverse_hS_type) as hS_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_type)))
    as [V_type U_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hE_type)))
    as [L_type P_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hS_type)))
    as [R_type Q_type].
  exact (cancel_typed Sigma Gamma W X (L which) (R which) (U which) (V which) (P which) (Q which)
    (betaU which) (betaV which) (hE which) (hS which) (move which) (d which) (e which) (f which) (q2 which)
    (d_eq which) (e_eq which) (f_eq which) (q2_eq which) W_type X_type L_type R_type U_type V_type P_type Q_type
    betaU_type betaV_type hE_type hS_type move_type d_type e_type f_type q2_type d_checked e_checked f_checked q2_checked).
Qed.
End Canonical.
