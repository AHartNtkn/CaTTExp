(* A pullback cone identifies the two coordinates preserved by its maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution PasteSubstitution PullbackConeBaseNaturality Presupposition RunSound
  SelfPullPasteFormation SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiRightKNormalization.
Import ListNotations.
Local Abbreviation v := var.

Section Comparison.
Context (W Q L R V T g chi q t h projection e d : tm).
Local Definition left_leg := thenm W Q R e g.
Local Definition right_leg := thenm W L R d chi.
Local Definition left_point := thenm Q R T g projection.
Local Definition right_point := thenm L R T chi projection.
Local Definition restricted_coordinate := thenm Q V T q h.
Local Definition l0 := thenm W R T left_leg projection.
Local Definition l1 := thenm W Q T e left_point.
Local Definition l2 := thenm W Q T e restricted_coordinate.
Local Definition l3 := thenm W V T (thenm W Q V e q) h.
Local Definition r0 := thenm W R T right_leg projection.
Local Definition r1 := thenm W L T d right_point.
Local Definition r2 := thenm W L T d t.

Local Definition coordinate_comparison beta_q beta_l square :=
  let forward := three (mH W T) l0 l1 l2 l3 (assoc3 W Q R T e g projection)
    (wh W Q T e left_point restricted_coordinate beta_q) (assoc3 W Q V T e q h) in
  let posted := term (postc (sphere_map_equation W R left_leg right_leg square) T projection) in
  let backward := ChiRightKNormalization.pair_map_comparison W T r0 r1 r2
    (assoc3 W L R T d chi projection) (wh W L T d right_point t beta_l) in
  chain_three_maps W T l3 l0 r0 r2 (reverse_map_equality W T l0 l3 forward) posted backward.
End Comparison.

Local Definition frame := tel_ctx
  [star; star; star; star; star; star;
   mapT (v 1) (v 3); mapT (v 2) (v 3); mapT (v 1) (v 4); mapT (v 2) (v 5);
   mapT (v 4) (v 5); mapT (v 3) (v 5); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 1) (v 5) (thenm (v 1) (v 3) (v 5) (v 6) (v 11)) (thenm (v 1) (v 4) (v 5) (v 8) (v 10));
   eqm (v 2) (v 5) (thenm (v 2) (v 3) (v 5) (v 7) (v 11)) (v 9);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 12) (v 6)) (thenm (v 0) (v 2) (v 3) (v 13) (v 7))].
Local Definition template := coordinate_comparison (v 16) (v 15) (v 14) (v 13) (v 12) (v 11)
  (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma frame_typed : derivable [] (j_ctx frame).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 64 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma template_typed : derivable [] (j_tm frame template
  (eqm (v 16) (v 11) (thenm (v 16) (v 12) (v 11)
    (thenm (v 16) (v 15) (v 12) (v 4) (v 8)) (v 6))
    (thenm (v 16) (v 14) (v 11) (v 3) (v 7)))).
Proof. apply (run_sound [] 80 _ _ frame_typed). vm_compute. reflexivity. Qed.

Definition pullback_coordinate_comparison W Q L R V T g chi q t h projection e d beta_q beta_l square :=
  template[! [square; beta_l; beta_q; d; e; projection; h; t; q; chi; g; T; V; R; L; Q; W]].

Local Lemma coordinate_comparison_substitution f W Q L R V T g chi q t h projection e d beta_q beta_l square :
  sub f (coordinate_comparison W Q L R V T g chi q t h projection e d beta_q beta_l square) =
  coordinate_comparison (sub f W) (sub f Q) (sub f L) (sub f R) (sub f V) (sub f T) (sub f g) (sub f chi) (sub f q) (sub f t) (sub f h) (sub f projection) (sub f e) (sub f d) (sub f beta_q) (sub f beta_l) (sub f square).
Proof.
  unfold coordinate_comparison, left_leg, right_leg, left_point, right_point, restricted_coordinate,
    l0, l1, l2, l3, r0, r1, r2, chain_three_maps, ChiRightKNormalization.pair_map_comparison, three.
  cbv beta iota zeta.
  repeat first [rewrite subst_glue | rewrite subst_mH | rewrite subst_thenm | rewrite subst_wh | rewrite subst_assoc3
    | rewrite reverse_map_equality_substitution | rewrite PullbackConeBaseNaturality.unary_post_path_substitution
    | progress cbn [sub_args map]].
  reflexivity.
Qed.

Lemma pullback_coordinate_comparison_shape W Q L R V T g chi q t h projection e d beta_q beta_l square :
  pullback_coordinate_comparison W Q L R V T g chi q t h projection e d beta_q beta_l square =
  coordinate_comparison W Q L R V T g chi q t h projection e d beta_q beta_l square.
Proof. unfold pullback_coordinate_comparison, template. now rewrite coordinate_comparison_substitution. Qed.

Theorem pullback_coordinate_comparison_typed Sigma Gamma W Q L R V T g chi q t h projection e d beta_q beta_l square :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma Q star) ->
  derivable Sigma (j_tm Gamma L star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma g (mapT Q R)) -> derivable Sigma (j_tm Gamma chi (mapT L R)) ->
  derivable Sigma (j_tm Gamma q (mapT Q V)) -> derivable Sigma (j_tm Gamma t (mapT L T)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma projection (mapT R T)) ->
  derivable Sigma (j_tm Gamma e (mapT W Q)) -> derivable Sigma (j_tm Gamma d (mapT W L)) ->
  derivable Sigma (j_tm Gamma beta_q (eqm Q T (thenm Q R T g projection) (thenm Q V T q h))) ->
  derivable Sigma (j_tm Gamma beta_l (eqm L T (thenm L R T chi projection) t)) ->
  derivable Sigma (j_tm Gamma square (eqm W R (thenm W Q R e g) (thenm W L R d chi))) ->
  derivable Sigma (j_tm Gamma (pullback_coordinate_comparison W Q L R V T g chi q t h projection e d beta_q beta_l square)
    (eqm W T (thenm W V T (thenm W Q V e q) h) (thenm W L T d t))).
Proof.
  intros registry W_type Q_type L_type R_type V_type T_type g_type chi_type q_type t_type h_type projection_type
    e_type d_type beta_q_type beta_l_type square_type.
  pose proof (derivable_registry_extension [] Sigma _ template_typed) as generic.
  set (args := [square; beta_l; beta_q; d; e; projection; h; t; q; chi; g; T; V; R; L; Q; W]).
  assert (input : derivable Sigma (j_sub Gamma args frame)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as result.
  rewrite subst_eqm, !subst_thenm in result. exact result.
Qed.
