(* Reflexive cases for the explicit transports of raw commuting squares. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CommonStartCancellation ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DiagonalPathComparison DiagonalRetractionPasting
  CommonStartReflexiveComparison ConeSubstitution DiagonalPathSubstitution DiagonalRawSquareTransport NamedTermSubstitution PasteSubstitution
  RelativeZeroReverseSquare PostUnaryEqComparison Presupposition ProductProjectionTyping PullbackConeComparison ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Opaque postc thenm glue.
Local Abbreviation v := var.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition sent := RelativeZeroReverseSquare.sent.
Local Definition compose := PullbackConeComparison.square_chain.
Local Definition chain := cylinder_endpoint_chain.
Local Definition prefix := CommonStartCancellation.prefix_comparison.
Local Definition unit := path_chain_right_unit.
Local Definition reverse := reverse_path_comparison.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Ltac check_template Sigma Gamma D C args W_type :=
  let typed := fresh "typed" in
  assert (typed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 34 [] _ empty_context); vm_compute; reflexivity);
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply reflexivity_apply_coherence; [exact typed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ typed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Definition left_path W X B p u b l :=
  chain W B (thenm W X B u p) (thenm W X B b p) (thenm W X B b p)
    (post W X B u b p l) (reflT (mapT W B) (thenm W X B b p)).
Local Definition left_parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 3));
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (thenm (v 0) (v 1) (v 2) (v 5) (v 3))
     (left_path (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7)].
Local Definition left_type W X B p u b l R h :=
  let U := thenm W X B u p in let C := thenm W X B b p in
  let L := left_path W X B p u b l in let P := post W X B u b p l in
  eqT (eqq W B U C L R)
    (compose W B U C L P R (reverse W B U C P L (unit W B U C P))
      (compose W B U C P P R (reverse W B U C P P
        (sent W X B p u b l l (reflT (eqm W X u b) l)))
        (compose W B U C P L R (unit W B U C P) h))) h.
Definition diagonal_raw_square_left_point W X B p u b l R h :=
  coh (tel_ctx left_parameters)
    (left_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [h;R;l;b;u;p;B;X;W].
Local Lemma subst_left_type rho W X B p u b l R h :
  sub_ty rho (left_type W X B p u b l R h) =
  left_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho u) (sub rho b) (sub rho l) (sub rho R) (sub rho h).
Proof.
  unfold left_type, left_path, compose; cbv zeta.
  rewrite subst_eqT, subst_eqq, !CommonStartReflexiveComparison.sub_square_chain.
  unfold reverse, prefix, unit, chain.
  rewrite ?CommonStartReflexiveComparison.sub_reverse_comparison,
    ?DiagonalRawSquareTransport.subst_prefix, ?DiagonalRawSquareTransport.subst_unit,
    !DiagonalPathSubstitution.sub_chain, ?subst_reflT.
  unfold sent.
  rewrite !RelativeZeroReverseSquare.sub_sent, ?subst_eqm, ?subst_reflT.
  unfold post, DiagonalRetractionPasting.post.
  rewrite ?DiagonalPathSubstitution.post_equation_substitution, !subst_thenm. reflexivity.
Qed.
Local Definition left_annotation :=
  left_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Lemma left_annotation_checked :
  derivable [] (j_ty (tel_ctx left_parameters) left_annotation).
Proof. apply (run_sound [] 34 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma left_annotation_coherent :
  coherent (tel_ctx left_parameters) left_annotation.
Proof. apply (coherent_b_sound 27). vm_compute. reflexivity. Qed.

Theorem diagonal_raw_square_left_point_typed Sigma Gamma W X B p u b l R h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma R (eqm W B (thenm W X B u p) (thenm W X B b p))) ->
  derivable Sigma (j_tm Gamma h (eqq W B (thenm W X B u p) (thenm W X B b p) (left_path W X B p u b l) R)) ->
  derivable Sigma (j_tm Gamma (diagonal_raw_square_left_point W X B p u b l R h) (left_type W X B p u b l R h)).
Proof.
  intros W_type X_type B_type p_type u_type b_type l_type R_type h_type.
  set (D := tel_ctx left_parameters).
  set (C := left_annotation).
  set (args := [h;R;l;b;u;p;B;X;W]).
  replace (left_type W X B p u b l R h) with (C[^ args]).
  2: unfold C,left_annotation; rewrite subst_left_type; reflexivity.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  assert (typed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). exact (derivable_registry_extension _ _ _ left_annotation_checked). }
  apply reflexivity_apply_coherence; [exact typed|exact left_annotation_coherent|].
  apply substitution_iff; split; [exact (@type_context _ _ _ typed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Local Definition post_refl_type W X B p w b r :=
  let A := thenm W X B w p in let C := thenm W X B b p in
  let R := post W X B w b p r in
  eqT (eqq W B A C R R)
    (sent W X B p w b r r (reflT (eqm W X w b) r)) (reflT (eqm W B A C) R).
Local Definition post_refl_parameters := firstn 7 left_parameters.
Local Lemma subst_post_refl_type rho W X B p w b r :
  sub_ty rho (post_refl_type W X B p w b r) =
  post_refl_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho w) (sub rho b) (sub rho r).
Proof.
  unfold post_refl_type, sent; cbv zeta.
  rewrite subst_eqT, subst_eqq, RelativeZeroReverseSquare.sub_sent, !subst_reflT, !subst_eqm.
  unfold post, DiagonalRetractionPasting.post.
  now rewrite !DiagonalPathSubstitution.post_equation_substitution, !subst_thenm.
Qed.
Local Definition post_refl_cube W X B p w b r :=
  coh (tel_ctx post_refl_parameters)
    (post_refl_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)) [r;b;w;p;B;X;W].
Local Lemma post_refl_cube_typed Sigma Gamma W X B p w b r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma w (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma r (eqm W X w b)) ->
  derivable Sigma (j_tm Gamma (post_refl_cube W X B p w b r) (post_refl_type W X B p w b r)).
Proof.
  intros W_type X_type B_type p_type w_type b_type r_type.
  set (D := tel_ctx post_refl_parameters).
  set (C := post_refl_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;b;w;p;B;X;W]).
  replace (post_refl_type W X B p w b r) with (C[^ args]).
  2: unfold C; rewrite subst_post_refl_type; reflexivity.
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition right_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 7) (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6));
   eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 6);
   eqT (eqq (v 0) (v 1) (v 3) (v 4) (v 6) (v 6)) (v 9) (reflT (eqm (v 0) (v 1) (v 3) (v 4)) (v 6))].
Local Definition right_type W B U V C S Q L h e :=
  let R := chain W B U V C S Q in
  eqT (eqq W B U C L R)
    (compose W B U C L R R h (prefix W B U V C S Q Q e)) h.
Local Definition right_point W B U V C S Q L h e d :=
  coh (tel_ctx right_parameters)
    (right_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1))
    [d;e;h;L;Q;S;C;V;U;B;W].
Local Lemma right_point_typed Sigma Gamma W B U V C S Q L h e d :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma U (mapT W B)) -> derivable Sigma (j_tm Gamma V (mapT W B)) ->
  derivable Sigma (j_tm Gamma C (mapT W B)) ->
  derivable Sigma (j_tm Gamma S (eqm W B U V)) -> derivable Sigma (j_tm Gamma Q (eqm W B V C)) ->
  derivable Sigma (j_tm Gamma L (eqm W B U C)) ->
  derivable Sigma (j_tm Gamma h (eqq W B U C L (chain W B U V C S Q))) ->
  derivable Sigma (j_tm Gamma e (eqq W B V C Q Q)) ->
  derivable Sigma (j_tm Gamma d (eqT (eqq W B V C Q Q) e (reflT (eqm W B V C) Q))) ->
  derivable Sigma (j_tm Gamma (right_point W B U V C S Q L h e d) (right_type W B U V C S Q L h e)).
Proof.
  intros W_type B_type U_type V_type C_type S_type Q_type L_type h_type e_type d_type.
  set (D := tel_ctx right_parameters).
  set (T := right_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [d;e;h;L;Q;S;C;V;U;B;W]).
  check_template Sigma Gamma D T args W_type.
Qed.

Theorem diagonal_raw_square_right_point_typed Sigma Gamma W X B p u w b S r L h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma w (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let U := thenm W X B u p in let V := thenm W X B w p in let C := thenm W X B b p in
  let Q := post W X B w b p r in
  derivable Sigma (j_tm Gamma S (eqm W B U V)) ->
  derivable Sigma (j_tm Gamma r (eqm W X w b)) ->
  derivable Sigma (j_tm Gamma L (eqm W B U C)) ->
  derivable Sigma (j_tm Gamma h (eqq W B U C L (chain W B U V C S Q))) ->
  exists agreement, derivable Sigma (j_tm Gamma agreement
    (right_type W B U V C S Q L h (sent W X B p w b r r (reflT (eqm W X w b) r)))).
Proof.
  intros checked W_type X_type B_type p_type u_type w_type b_type U V C Q S_type r_type L_type h_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type u_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type w_type p_type) as V_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as C_type.
  pose proof (post_refl_cube_typed _ _ _ _ _ _ _ _ _ W_type X_type B_type p_type w_type b_type r_type) as cube.
  unfold post_refl_type in cube. cbv zeta in cube.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked cube))) as [e_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked e_type))) as [Q_type _].
  eexists. exact (right_point_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type
    U_type V_type C_type S_type Q_type L_type h_type e_type cube).
Qed.
