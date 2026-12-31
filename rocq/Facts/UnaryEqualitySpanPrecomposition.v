(* Precomposition preserves the equality span defined by equality contraction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivity OrderedTensorDirectBeta
  OrderedTensorEtaEndpoint PasteSubstitution Presupposition PullbackConeComparison RunSound SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition B U X := mapT U X.
Local Definition span := equality_span_map.
Local Definition along W U X g h := thenm W U X g h.
Local Definition image W U X g a b eq := wh W U X g a b eq.

Local Definition image_type W U X g a b c p q :=
  let a' := along W U X g a in let b' := along W U X g b in let c' := along W U X g c in
  eqq W X b' c' (image W U X g b c (span [U] X a b c p q))
    (unary_map_span W X a' b' c' (image W U X g a b p) (image W U X g a c q)).
Local Definition rho U X a := reflT (B U X) a.
Local Definition at_refl U X a c q := span [U] X a a c (rho U X a) q.
Local Definition at_refl_beta U X a c q :=
  conb (ordinary_motive (path_from (B U X) a)) (eqT (wk_ty 2 (B U X)) (v 1) (wk 2 c)) q.

Local Definition point_parameters := [star; star; star; mapT (v 0) (v 1);
  B (v 1) (v 2); B (v 1) (v 2); eqm (v 1) (v 2) (v 4) (v 5)].
Local Definition point_unit_type W U X g a c q :=
  let a' := along W U X g a in let c' := along W U X g c in let q' := image W U X g a c q in
  eqq W X a' c' q' (unary_map_span W X a' a' c' (image W U X g a a (rho U X a)) q').
Local Definition point_unit W U X g a c q :=
  gencoh point_parameters (point_unit_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; U; X; g; a; c; q].

Local Definition contraction_point W U X g a c q :=
  let a' := along W U X g a in let c' := along W U X g c in
  let q' := image W U X g a c q in
  let path := at_refl U X a c q in
  PullbackConeComparison.square_chain W X a' c' (image W U X g a c path) q'
    (unary_map_span W X a' a' c' (image W U X g a a (rho U X a)) q')
    (OrderedTensorEtaEndpoint.wh_equation W U X g a c path q (at_refl_beta U X a c q))
    (point_unit W U X g a c q).

Local Definition motive W U X g a c q :=
  image_type (wk 2 W) (wk 2 U) (wk 2 X) (wk 2 g) (wk 2 a) (v 1) (wk 2 c) (v 0) (wk 2 q).
Local Definition comparison W U X g a b c p q :=
  con (ordinary_motive (path_from (B U X) a)) (motive W U X g a c q) (contraction_point W U X g a c q) [p; b].
Local Definition frame := [eqT (wk_ty 1 (B (v 5) (v 4))) (wk 1 (v 2)) (v 0); B (v 5) (v 4)] ++ tel_ctx point_parameters.
Local Definition template := comparison (v 8) (v 7) (v 6) (v 5) (v 4) (v 1) (v 3) (v 0) (v 2).
Local Definition template_type := image_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 1) (v 3) (v 0) (v 2).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma template_typed : derivable [] (j_tm frame template template_type).
Proof. apply (run_sound [] 110 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma image_type_substitution f W U X g a b c p q :
  sub_ty f (image_type W U X g a b c p q) =
  image_type (sub f W) (sub f U) (sub f X) (sub f g) (sub f a) (sub f b) (sub f c) (sub f p) (sub f q).
Proof.
  unfold image_type, along, image, span. cbv zeta.
  rewrite subst_eqq, !subst_wh, !subst_thenm.
  rewrite OrderedTensorEtaEndpoint.equality_span_substitution.
  reflexivity.
Qed.

Definition precomposed_equality_span W U X g a b c p q := template[! [p; b; q; c; a; g; X; U; W]].
Theorem precomposed_equality_span_typed Sigma Gamma W U X g a b c p q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma g (mapT W U)) -> derivable Sigma (j_tm Gamma a (B U X)) ->
  derivable Sigma (j_tm Gamma b (B U X)) -> derivable Sigma (j_tm Gamma c (B U X)) ->
  derivable Sigma (j_tm Gamma p (eqm U X a b)) -> derivable Sigma (j_tm Gamma q (eqm U X a c)) ->
  derivable Sigma (j_tm Gamma (precomposed_equality_span W U X g a b c p q) (image_type W U X g a b c p q)).
Proof.
  intros registry W_type U_type X_type g_type a_type b_type c_type p_type q_type.
  pose proof (derivable_registry_extension [] Sigma _ template_typed) as checked.
  assert (actual : derivable Sigma (j_sub Gamma [p; b; q; c; a; g; X; U; W] frame)).
  { apply substitution_iff. split; [exact (@term_context _ _ _ _ checked)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ actual checked) as result.
  unfold template_type in result. rewrite image_type_substitution in result. exact result.
Qed.
