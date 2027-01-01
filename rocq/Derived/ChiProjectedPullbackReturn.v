(* Whiskering the ordinary pullback's coordinate comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution CylinderEvaluationPostcomposition
  PasteSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  Presupposition RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiPostMapTriple ChiRightKNormalization PullbackCoordinateComparison.
Import ListNotations.
Local Abbreviation v := var.

Local Definition chi_return_projection_interchange_type W A R T F a b p square :=
  let q m := thenm W A R F m in
  let post m := thenm A R T m p in
  let outer m := thenm W R T (q m) p in
  let inner m := thenm W A T F (post m) in
  let projected := PullbackEndpointProjectionPasting.post_path W R T p (q a) (q b) (wh W A R F a b square) in
  let restricted := wh W A T F (post a) (post b) (PullbackEndpointProjectionPasting.post_path A R T p a b square) in
  eqq W T (outer a) (outer b) projected
    (three (mH W T) (outer a) (inner a) (inner b) (outer b)
      (assoc3 W A R T F a p) restricted (assoc3 W A R T F b p)).
Local Definition projection_interchange_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 2) (v 3);
   eqm (v 1) (v 2) (v 5) (v 6)].

Local Definition chi_return_projection_interchange W A R T F a b p square :=
  gencoh projection_interchange_parameters (chi_return_projection_interchange_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) [W; A; R; T; F; a; b; p; square].

Local Definition chi_return_whiskering_type W A T F a b c d u square v' :=
  let image f := thenm W A T F f in
  let comparison := chain_three_maps A T b a c d (reverse_map_equality A T a b u) square v' in
  eqq W T (image a) (image c) (wh W A T F a c square)
    (three (mH W T) (image a) (image b) (image d) (image c)
      (wh W A T F a b u) (wh W A T F b d comparison) (wh W A T F c d v')).
Local Definition whiskering_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
   eqm (v 1) (v 2) (v 4) (v 5); eqm (v 1) (v 2) (v 4) (v 6); eqm (v 1) (v 2) (v 6) (v 7)].

Local Definition chi_return_whiskering W A T F a b c d u square v0 :=
  gencoh whiskering_parameters (chi_return_whiskering_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) [W; A; T; F; a; b; c; d; u; square; v0].

Local Definition chi_return_path_composition_type W T a b c d e f g h ab bc cd ef fg gh m0 m2 :=
  eqq W T a e (three (mH W T) a b f e ab m0 ef)
    (three (mH W T) a d h e (chain_three_maps W T a b c d ab bc cd) m2 (chain_three_maps W T e f g h ef fg gh)).
Local Definition path_pasting_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 6) (v 7); eqm (v 0) (v 1) (v 7) (v 8); eqm (v 0) (v 1) (v 8) (v 9);
   eqm (v 0) (v 1) (v 3) (v 7); eqm (v 0) (v 1) (v 4) (v 8); eqm (v 0) (v 1) (v 5) (v 9);
   eqq (v 0) (v 1) (v 3) (v 7) (v 16) (three (mH (v 0) (v 1)) (v 3) (v 4) (v 8) (v 7) (v 11) (v 17) (v 14));
   eqq (v 0) (v 1) (v 4) (v 8) (v 17) (three (mH (v 0) (v 1)) (v 4) (v 5) (v 9) (v 8) (v 12) (v 18) (v 15))].

Local Definition chi_return_path_composition W T a b c d e f g h ab bc cd ef fg gh m0 m1 m2 p0 p1 :=
  gencoh path_pasting_parameters (chi_return_path_composition_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 18)) [W; T; a; b; c; d; e; f; g; h; ab; bc; cd; ef; fg; gh; m0; m1; m2; p0; p1].


Section Return.
Context (W A Q L R V T F e d g chi q t h p beta_q beta_l square : tm).

Local Definition e_F := thenm W A Q F e.
Local Definition d_F := thenm W A L F d.
Local Definition left_leg := thenm A Q R e g.
Local Definition right_leg := thenm A L R d chi.
Local Definition projected_left := thenm W R T (thenm W Q R e_F g) p.
Local Definition projected_right := thenm W R T (thenm W L R d_F chi) p.
Local Definition right_coordinate := thenm A V T (thenm A Q V e q) h.
Local Definition left_coordinate := thenm A L T d t.
Local Definition at_right_coordinate := thenm W A T F right_coordinate.
Local Definition at_left_coordinate := thenm W A T F left_coordinate.

Local Definition posted_assoc_right :=
  PullbackEndpointProjectionPasting.post_path W R T p (thenm W Q R e_F g) (thenm W A R F left_leg)
    (assoc3 W A Q R F e g).
Local Definition posted_assoc_left :=
  PullbackEndpointProjectionPasting.post_path W R T p (thenm W L R d_F chi) (thenm W A R F right_leg)
    (assoc3 W A L R F d chi).
Local Definition original :=
  chi_post_map_triple_path true W R T p (thenm W Q R e_F g) (thenm W A R F left_leg)
    (thenm W A R F right_leg) (thenm W L R d_F chi)
    (assoc3 W A Q R F e g) (wh W A R F left_leg right_leg square) (assoc3 W A L R F d chi).

Local Definition projected_left_at := thenm A R T left_leg p.
Local Definition projected_right_at := thenm A R T right_leg p.
Local Definition compare_left_at :=
  three (mH A T) projected_left_at (thenm A Q T e (thenm Q R T g p))
    (thenm A Q T e (thenm Q V T q h)) right_coordinate
    (assoc3 A Q R T e g p) (wh A Q T e (thenm Q R T g p) (thenm Q V T q h) beta_q)
    (assoc3 A Q V T e q h).
Local Definition compare_right_at :=
  cylinder_endpoint_chain A T projected_right_at (thenm A L T d (thenm L R T chi p)) left_coordinate
    (assoc3 A L R T d chi p) (wh A L T d (thenm L R T chi p) t beta_l).

Definition chi_projected_right_return :=
  chain_three_maps W T projected_left (thenm W R T (thenm W A R F left_leg) p)
    (thenm W A T F projected_left_at) at_right_coordinate posted_assoc_right (assoc3 W A R T F left_leg p)
    (wh W A T F projected_left_at right_coordinate compare_left_at).
Definition chi_projected_left_return :=
  chain_three_maps W T projected_right (thenm W R T (thenm W A R F right_leg) p)
    (thenm W A T F projected_right_at) at_left_coordinate posted_assoc_left (assoc3 W A R T F right_leg p)
    (wh W A T F projected_right_at left_coordinate compare_right_at).

Local Definition coordinate_comparison :=
  PullbackCoordinateComparison.coordinate_comparison A Q L R V T g chi q t h p e d beta_q beta_l square.
Local Definition return_raw :=
  three (mH W T) projected_left at_right_coordinate at_left_coordinate projected_right
    chi_projected_right_return (wh W A T F right_coordinate left_coordinate coordinate_comparison) chi_projected_left_return.
Definition chi_projected_pullback_return :=
  three (mH W T) projected_left at_right_coordinate at_left_coordinate projected_right
    chi_projected_right_return
    (wh W A T F right_coordinate left_coordinate
      (pullback_coordinate_comparison A Q L R V T g chi q t h p e d beta_q beta_l square))
    chi_projected_left_return.
Local Lemma return_shape : chi_projected_pullback_return = return_raw.
Proof. unfold chi_projected_pullback_return, return_raw, coordinate_comparison.
  now rewrite pullback_coordinate_comparison_shape.
Qed.
Local Definition raw_type := eqq W T projected_left projected_right original return_raw.
Definition chi_projected_pullback_return_type :=
  eqq W T projected_left projected_right original chi_projected_pullback_return.

Local Definition projected_square := PullbackEndpointProjectionPasting.post_path A R T p left_leg right_leg square.
Local Definition middle := PullbackEndpointProjectionPasting.post_path W R T p
  (thenm W A R F left_leg) (thenm W A R F right_leg) (wh W A R F left_leg right_leg square).
Local Definition canonical_middle := wh W A T F projected_left_at projected_right_at projected_square.
Local Definition returned_middle := wh W A T F right_coordinate left_coordinate coordinate_comparison.
Local Definition after_assoc_right := thenm W R T (thenm W A R F left_leg) p.
Local Definition after_assoc_left := thenm W R T (thenm W A R F right_leg) p.
Local Definition before_right_coordinate := thenm W A T F projected_left_at.
Local Definition before_left_coordinate := thenm W A T F projected_right_at.

Local Definition path_witness :=
  chi_return_path_composition W T projected_left after_assoc_right before_right_coordinate at_right_coordinate
    projected_right after_assoc_left before_left_coordinate at_left_coordinate
    posted_assoc_right (assoc3 W A R T F left_leg p) (wh W A T F projected_left_at right_coordinate compare_left_at)
    posted_assoc_left (assoc3 W A R T F right_leg p) (wh W A T F projected_right_at left_coordinate compare_right_at)
    middle canonical_middle returned_middle (chi_return_projection_interchange W A R T F left_leg right_leg p square)
    (chi_return_whiskering W A T F projected_left_at right_coordinate projected_right_at left_coordinate
      compare_left_at projected_square compare_right_at).
End Return.

Local Definition parameters :=
  [star; star; star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 3); mapT (v 2) (v 4); mapT (v 3) (v 4);
   mapT (v 2) (v 5); mapT (v 3) (v 6); mapT (v 5) (v 6); mapT (v 4) (v 6);
   eqm (v 2) (v 6) (thenm (v 2) (v 4) (v 6) (v 10) (v 15)) (thenm (v 2) (v 5) (v 6) (v 12) (v 14));
   eqm (v 3) (v 6) (thenm (v 3) (v 4) (v 6) (v 11) (v 15)) (v 13);
   eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 8) (v 10)) (thenm (v 1) (v 3) (v 4) (v 9) (v 11))].
Local Definition template_type :=
  raw_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12)
    (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition template :=
  path_witness (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12)
    (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 49 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma template_typed : derivable [] (j_tm (tel_ctx parameters) template template_type).
Proof. apply (run_at_sound [] 55 71 _ _ context_typed). vm_compute. reflexivity. Qed.

Definition chi_projected_pullback_return_comparison W A Q L R V T F e d g chi q t h p beta_q beta_l square :=
  template[! [square; beta_l; beta_q; p; h; t; q; chi; g; d; e; F; T; V; R; L; Q; A; W]].

Local Lemma comparison_substitution f A Q L R V T e d g chi q t h p beta_q beta_l square :
  sub f (coordinate_comparison A Q L R V T e d g chi q t h p beta_q beta_l square) =
  coordinate_comparison (sub f A) (sub f Q) (sub f L) (sub f R) (sub f V) (sub f T) (sub f e) (sub f d) (sub f g) (sub f chi) (sub f q) (sub f t) (sub f h) (sub f p) (sub f beta_q) (sub f beta_l) (sub f square).
Proof. apply PullbackCoordinateComparison.coordinate_comparison_substitution. Qed.

Local Lemma chain_three_substitution f W T a b c d l m r :
  sub f (chain_three_maps W T a b c d l m r) =
  chain_three_maps (sub f W) (sub f T) (sub f a) (sub f b) (sub f c) (sub f d)
    (sub f l) (sub f m) (sub f r).
Proof. unfold chain_three_maps. now rewrite subst_glue, subst_mH. Qed.

Local Lemma chain_substitution f W T a b c l r :
  sub f (cylinder_endpoint_chain W T a b c l r) =
  cylinder_endpoint_chain (sub f W) (sub f T) (sub f a) (sub f b) (sub f c)
    (sub f l) (sub f r).
Proof. unfold cylinder_endpoint_chain. now rewrite subst_glue, subst_mH. Qed.

Local Lemma original_substitution f W A Q L R T F e d g chi p square :
  sub f (original W A Q L R T F e d g chi p square) =
  original (sub f W) (sub f A) (sub f Q) (sub f L) (sub f R) (sub f T) (sub f F) (sub f e) (sub f d) (sub f g) (sub f chi) (sub f p) (sub f square).
Proof.
  unfold original, e_F, d_F, left_leg, right_leg, chi_post_map_triple_path, chi_map_triple.
  cbv beta iota zeta.
  rewrite subst_three, subst_mH.
  unfold PullbackEndpointProjectionPasting.post_path.
  now rewrite !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_assoc3, !subst_wh, !subst_thenm.
Qed.

Local Lemma returned_substitution f W A Q L R V T F e d g chi q t h p beta_q beta_l square :
  sub f (return_raw W A Q L R V T F e d g chi q t h p beta_q beta_l square) =
  return_raw (sub f W) (sub f A) (sub f Q) (sub f L) (sub f R) (sub f V) (sub f T) (sub f F) (sub f e) (sub f d) (sub f g) (sub f chi) (sub f q) (sub f t) (sub f h) (sub f p) (sub f beta_q) (sub f beta_l) (sub f square).
Proof.
  unfold return_raw, chi_projected_right_return, chi_projected_left_return.
  rewrite subst_three, subst_mH, !chain_three_substitution.
  unfold posted_assoc_right, posted_assoc_left, projected_left, projected_right, e_F, d_F, left_leg, right_leg,
    projected_left_at, projected_right_at, at_right_coordinate, at_left_coordinate, right_coordinate,
    left_coordinate, compare_left_at, compare_right_at, PullbackEndpointProjectionPasting.post_path.
  rewrite !subst_wh, subst_three, subst_mH, chain_substitution.
  now rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_assoc3, !subst_wh,
    !comparison_substitution, !subst_thenm.
Qed.

Local Lemma template_instance W A Q L R V T F e d g chi q t h p beta_q beta_l square :
  template_type[^ [square; beta_l; beta_q; p; h; t; q; chi; g; d; e; F; T; V; R; L; Q; A; W]] =
  chi_projected_pullback_return_type W A Q L R V T F e d g chi q t h p beta_q beta_l square.
Proof.
  unfold template_type, raw_type, chi_projected_pullback_return_type.
  rewrite subst_eqq, original_substitution, returned_substitution.
  unfold projected_left, projected_right, e_F, d_F. rewrite !subst_thenm.
  apply f_equal. symmetry. apply return_shape.
Qed.

Theorem chi_projected_pullback_return_comparison_typed Sigma Gamma W A Q L R V T F e d g chi q t h p beta_q beta_l square :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma Q star) -> derivable Sigma (j_tm Gamma L star) ->
  derivable Sigma (j_tm Gamma R star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma F (mapT W A)) ->
  derivable Sigma (j_tm Gamma e (mapT A Q)) -> derivable Sigma (j_tm Gamma d (mapT A L)) ->
  derivable Sigma (j_tm Gamma g (mapT Q R)) -> derivable Sigma (j_tm Gamma chi (mapT L R)) ->
  derivable Sigma (j_tm Gamma q (mapT Q V)) -> derivable Sigma (j_tm Gamma t (mapT L T)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma beta_q (eqm Q T (thenm Q R T g p) (thenm Q V T q h))) ->
  derivable Sigma (j_tm Gamma beta_l (eqm L T (thenm L R T chi p) t)) ->
  derivable Sigma (j_tm Gamma square (eqm A R (thenm A Q R e g) (thenm A L R d chi))) ->
  derivable Sigma (j_tm Gamma (chi_projected_pullback_return_comparison W A Q L R V T F e d g chi q t h p beta_q beta_l square)
    (chi_projected_pullback_return_type W A Q L R V T F e d g chi q t h p beta_q beta_l square)).
Proof.
  intros registry W_type A_type Q_type L_type R_type V_type T_type F_type e_type d_type
    g_type chi_type q_type t_type h_type p_type beta_q_type beta_l_type square_type.
  set (args := [square; beta_l; beta_q; p; h; t; q; chi; g; d; e; F; T; V; R; L; Q; A; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ context_typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ template_typed)) as checked.
  unfold args in checked. now rewrite template_instance in checked.
Qed.
