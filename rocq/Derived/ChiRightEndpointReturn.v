(* Match the right coordinate return with its postcomposed projection path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CoherenceSound Presupposition RunSound SubstitutionJudgment TermFormation CylinderEvaluationPostcomposition PasteSubstitution ConeSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiForwardCoordinateReturn ChiLeftInverse ChiProjectedPullbackReturn ChiRightCoordinatePostcomposition.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Right.
Context (W A Q V T F e q h expected point projection_beta point_beta : tm).
Local Definition raw_right := thenm W A Q F e.
Local Definition coordinate := thenm Q V T q h.
Local Definition before := thenm W A T F (thenm A Q T e coordinate).
Local Definition prestart := thenm W A T F (thenm A V T (thenm A Q V e q) h).
Local Definition fold_h := thenm W V T expected h.
Local Definition first := thenm W A V F (thenm A Q V e q).
Local Definition second := thenm W Q V raw_right q.
Local Definition third := thenm W Q V point q.
Local Definition lifted k := thenm W V T k h.
Definition chi_right_forward_coordinate_return :=
  glue (mH W T) [prestart; lifted first; lifted second; lifted third; fold_h]
    [(1, 0, assoc3 W A V T F (thenm A Q V e q) h);
     (2, 1, post W V T h second first (assoc3 W A Q V F e q));
     (2, 3, post W V T h second third (post W Q V q raw_right point projection_beta));
     (3, 4, post W V T h third expected point_beta)] 0 4.
Local Definition right_as_left :=
  chi_left_forward_coordinate_return W A Q T F e coordinate fold_h point projection_beta
    (post_chi_coordinate W Q V T point q h expected point_beta).
Local Definition reassociate :=
  wh W A T F (thenm A V T (thenm A Q V e q) h) (thenm A Q T e coordinate)
    (assoc3 A Q V T e q h).
Local Definition type_of :=
  eqq W T prestart fold_h chi_right_forward_coordinate_return
    (cylinder_endpoint_chain W T prestart before fold_h reassociate right_as_left).
End Right.

Local Definition parameters :=
  [star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 3) (v 4);
   mapT (v 0) (v 3); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 10);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 10) (v 7)) (v 9)].
Local Definition endpoint_return W A Q V T F e q h expected point projection_beta point_beta :=
  gencoh parameters (type_of (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; A; Q; V; T; F; e; q; h; expected; point; projection_beta; point_beta].

Section Association.
Context (W A T F outer nested a b c d e0 e1 f0 f1 f2 : tm).
Local Definition restrict f := thenm W A T F f.
Local Definition previous := chain_three_maps W T outer nested (restrict a) (restrict c) e0 e1
  (wh W A T F a c (cylinder_endpoint_chain A T a b c f0 f1)).
Local Definition current := chain_three_maps W T outer nested (restrict a) (restrict d) e0 e1
  (wh W A T F a d (three (mH A T) a b c d f0 f1 f2)).
Local Definition association_type :=
  eqq W T outer (restrict c) previous
    (cylinder_endpoint_chain W T outer (restrict d) (restrict c) current (wh W A T F d c f2)).
End Association.
Local Definition association_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 2); mapT (v 0) (v 2);
   mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
   eqm (v 0) (v 2) (v 4) (v 5); eqm (v 0) (v 2) (v 5) (thenm (v 0) (v 1) (v 2) (v 3) (v 6));
   eqm (v 1) (v 2) (v 6) (v 7); eqm (v 1) (v 2) (v 7) (v 8); eqm (v 1) (v 2) (v 9) (v 8)].
Local Definition association W A T F outer nested a b c d e0 e1 f0 f1 f2 :=
  gencoh association_parameters
    (association_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W; A; T; F; outer; nested; a; b; c; d; e0; e1; f0; f1; f2].

Local Definition replace_type W T a b (c : tm) d f g (h k : tm) l :=
  eqq W T a d f (cylinder_endpoint_chain W T a b d g l).
Local Definition replace_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 5); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 3) (v 5);
   eqq (v 0) (v 1) (v 2) (v 5) (v 6) (cylinder_endpoint_chain (v 0) (v 1) (v 2) (v 4) (v 5) (v 8) (v 10));
   eqq (v 0) (v 1) (v 2) (v 4) (v 8) (cylinder_endpoint_chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9));
   eqq (v 0) (v 1) (v 3) (v 5) (v 11) (cylinder_endpoint_chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 9) (v 10))].
Local Definition replace_paths W T a b c d f g h k l m H0 H1 H2 :=
  gencoh replace_parameters (replace_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 11))
    [W; T; a; b; c; d; f; g; h; k; l; m; H0; H1; H2].

Section Forward.
Context (W A Q R V T F e g q h p expected point eta projection_beta point_beta : tm).
Local Definition raw := thenm W A Q F e.
Local Definition route_Q := thenm A Q R e g.
Local Definition outer := thenm W R T (thenm W Q R raw g) p.
Local Definition nested := thenm W R T (thenm W A R F route_Q) p.
Local Definition left_at := thenm A R T route_Q p.
Local Definition after_assoc := thenm A Q T e (thenm Q R T g p).
Local Definition before_return := thenm A Q T e (thenm Q V T q h).
Local Definition coordinate_return := thenm A V T (thenm A Q V e q) h.
Local Definition forward_prestart := thenm W A T F coordinate_return.
Local Definition previous_start := thenm W A T F before_return.
Local Definition endpoint := thenm W V T expected h.
Local Definition beta_transition :=
  post W R T p (thenm W Q R raw g) (thenm W Q R point g) (post W Q R g raw point projection_beta).
Local Definition after_beta := thenm W R T (thenm W Q R point g) p.
Local Definition coordinate_at_goal :=
  post_chi_coordinate W Q V T point q h expected point_beta.
Local Definition implied_route :=
  chain_three_maps W T after_beta (thenm W Q T point (thenm Q R T g p)) (thenm W Q T point (thenm Q V T q h)) endpoint
    (assoc3 W Q R T point g p) (wh W Q T point (thenm Q R T g p) (thenm Q V T q h) eta) coordinate_at_goal.
Local Definition supplied_return :=
  cylinder_endpoint_chain W T outer after_beta endpoint beta_transition implied_route.
Local Definition actual_bound :=
  chi_projected_right_return W A Q R V T F e g q h p eta.
Local Definition previous_bound :=
  chi_projected_left_return W A Q R T F e g (thenm Q V T q h) p eta.
Local Definition posted_coordinate_return :=
  chi_right_forward_coordinate_return W A Q V T F e q h expected point projection_beta point_beta.
Local Definition previous_coordinate_return :=
  chi_left_forward_coordinate_return W A Q T F e (thenm Q V T q h) endpoint point projection_beta coordinate_at_goal.
Local Definition association_path := reassociate W A Q V T F e q h.
Local Definition association_comparison :=
  association W A T F outer nested left_at after_assoc before_return coordinate_return
    (post W R T p (thenm W Q R raw g) (thenm W A R F route_Q) (assoc3 W A Q R F e g))
    (assoc3 W A R T F route_Q p) (assoc3 A Q R T e g p)
    (wh A Q T e (thenm Q R T g p) (thenm Q V T q h) eta) (assoc3 A Q V T e q h).

Local Definition right_forward_term :=
  replace_paths W T outer forward_prestart previous_start endpoint supplied_return actual_bound previous_bound association_path
    previous_coordinate_return posted_coordinate_return
    (chi_left_forward_coordinate_return_comparison W A Q R T F e g (thenm Q V T q h) p
      endpoint point eta projection_beta coordinate_at_goal)
    association_comparison (endpoint_return W A Q V T F e q h expected point projection_beta point_beta).
Definition chi_right_forward_coordinate_return_type :=
  eqq W T outer endpoint supplied_return (cylinder_endpoint_chain W T outer forward_prestart endpoint actual_bound posted_coordinate_return).
End Forward.

Local Definition forward_parameters :=
  [star; star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 4); mapT (v 4) (v 5); mapT (v 3) (v 5);
   mapT (v 0) (v 4); mapT (v 0) (v 2); eqm (v 2) (v 5) (thenm (v 2) (v 3) (v 5) (v 8) (v 11)) (thenm (v 2) (v 4) (v 5) (v 9) (v 10));
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 6) (v 7)) (v 13); eqm (v 0) (v 4) (thenm (v 0) (v 2) (v 4) (v 13) (v 9)) (v 12)].
Local Definition forward_template_type :=
  chi_right_forward_coordinate_return_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition forward_template :=
  right_forward_term (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma forward_context : derivable [] (j_ctx (tel_ctx forward_parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 36 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma forward_checked : derivable [] (j_tm (tel_ctx forward_parameters) forward_template forward_template_type).
Proof. apply (run_at_sound [] 56 65 _ _ forward_context). vm_compute. reflexivity. Qed.

Definition chi_right_forward_coordinate_return_comparison W A Q R V T F e g q h p expected point eta projection_beta point_beta :=
  forward_template[! [point_beta; projection_beta; eta; point; expected; p; h; q; g; e; F; T; V; R; Q; A; W]].

Local Lemma supplied_return_substitution f W A Q R V T F e g q h p expected point eta projection_beta point_beta :
  sub f (supplied_return W A Q R V T F e g q h p expected point eta projection_beta point_beta) =
  supplied_return (sub f W) (sub f A) (sub f Q) (sub f R) (sub f V) (sub f T) (sub f F) (sub f e) (sub f g) (sub f q) (sub f h) (sub f p) (sub f expected) (sub f point) (sub f eta) (sub f projection_beta) (sub f point_beta).
Proof.
  unfold supplied_return, outer, after_beta, endpoint, beta_transition, implied_route, raw, coordinate_at_goal,
    post_chi_coordinate, ChiRightCoordinatePostcomposition.reassociate, cylinder_endpoint_chain, chain_three_maps,
    PullbackEndpointProjectionPasting.post_path.
  cbv beta iota zeta.
  repeat first [rewrite subst_glue | rewrite subst_mH | rewrite subst_thenm | rewrite subst_wh | rewrite subst_assoc3
    | rewrite reverse_map_equality_substitution | rewrite PullbackConeBaseNaturality.unary_post_path_substitution
    | progress cbn [sub_args map]].
  reflexivity.
Qed.

Local Lemma posted_return_substitution f W A Q V T F e q h expected point projection_beta point_beta :
  sub f (posted_coordinate_return W A Q V T F e q h expected point projection_beta point_beta) =
  posted_coordinate_return (sub f W) (sub f A) (sub f Q) (sub f V) (sub f T) (sub f F) (sub f e) (sub f q) (sub f h) (sub f expected) (sub f point) (sub f projection_beta) (sub f point_beta).
Proof.
  unfold posted_coordinate_return, chi_right_forward_coordinate_return, prestart, first, second, third, lifted, fold_h, raw_right,
    PullbackEndpointProjectionPasting.post_path.
  cbv beta iota zeta.
  repeat first [rewrite subst_glue | rewrite subst_mH | rewrite subst_thenm | rewrite subst_wh | rewrite subst_assoc3
    | rewrite reverse_map_equality_substitution | rewrite PullbackConeBaseNaturality.unary_post_path_substitution
    | progress cbn [sub_args map]].
  reflexivity.
Qed.

Local Lemma right_bound_substitution f W A Q R V T F e g q h p eta :
  sub f (actual_bound W A Q R V T F e g q h p eta) =
  actual_bound (sub f W) (sub f A) (sub f Q) (sub f R) (sub f V) (sub f T) (sub f F) (sub f e) (sub f g) (sub f q) (sub f h) (sub f p) (sub f eta).
Proof.
  unfold actual_bound, chi_projected_right_return, ChiProjectedPullbackReturn.projected_left,
    ChiProjectedPullbackReturn.at_right_coordinate, ChiProjectedPullbackReturn.posted_assoc_right,
    ChiProjectedPullbackReturn.e_F, ChiProjectedPullbackReturn.left_leg, ChiProjectedPullbackReturn.projected_left_at,
    ChiProjectedPullbackReturn.compare_left_at, ChiProjectedPullbackReturn.right_coordinate, chain_three_maps, three,
    PullbackEndpointProjectionPasting.post_path.
  cbv beta iota zeta.
  repeat first [rewrite subst_glue | rewrite subst_mH | rewrite subst_thenm | rewrite subst_wh | rewrite subst_assoc3
    | rewrite reverse_map_equality_substitution | rewrite PullbackConeBaseNaturality.unary_post_path_substitution
    | progress cbn [sub_args map]].
  reflexivity.
Qed.

Local Lemma forward_instance W A Q R V T F e g q h p expected point eta projection_beta point_beta :
  forward_template_type[^ [point_beta; projection_beta; eta; point; expected; p; h; q; g; e; F; T; V; R; Q; A; W]] =
  chi_right_forward_coordinate_return_type W A Q R V T F e g q h p expected point eta projection_beta point_beta.
Proof.
  unfold forward_template_type, chi_right_forward_coordinate_return_type, cylinder_endpoint_chain, outer, raw, endpoint,
    forward_prestart, coordinate_return.
  rewrite subst_eqq, supplied_return_substitution, subst_glue, subst_mH.
  cbn [sub_args map].
  rewrite right_bound_substitution, posted_return_substitution, !subst_thenm.
  reflexivity.
Qed.

Theorem chi_right_forward_coordinate_return_comparison_typed Sigma Gamma W A Q R V T F e g q h p expected point eta projection_beta point_beta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) ->
  derivable Sigma (j_tm Gamma Q star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma F (mapT W A)) -> derivable Sigma (j_tm Gamma e (mapT A Q)) ->
  derivable Sigma (j_tm Gamma g (mapT Q R)) -> derivable Sigma (j_tm Gamma q (mapT Q V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma p (mapT R T)) ->
  derivable Sigma (j_tm Gamma expected (mapT W V)) -> derivable Sigma (j_tm Gamma point (mapT W Q)) ->
  derivable Sigma (j_tm Gamma eta (eqm Q T (thenm Q R T g p) (thenm Q V T q h))) ->
  derivable Sigma (j_tm Gamma projection_beta (eqm W Q (thenm W A Q F e) point)) ->
  derivable Sigma (j_tm Gamma point_beta (eqm W V (thenm W Q V point q) expected)) ->
  derivable Sigma (j_tm Gamma
    (chi_right_forward_coordinate_return_comparison W A Q R V T F e g q h p expected point eta projection_beta point_beta)
    (chi_right_forward_coordinate_return_type W A Q R V T F e g q h p expected point eta projection_beta point_beta)).
Proof.
  intros registry W_type A_type Q_type R_type V_type T_type F_type e_type g_type q_type h_type p_type
    expected_type point_type eta_type projection_type point_beta_type.
  set (args := [point_beta; projection_beta; eta; point; expected; p; h; q; g; e; F; T; V; R; Q; A; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx forward_parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ forward_context)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ forward_checked)) as checked.
  unfold args in checked. now rewrite forward_instance in checked.
Qed.
