(* The canonical pulled-back lift cylinder satisfies the endpoint cone commutations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BundledCylinderProjectionEndpoint BundledCylinderProjections BundledCylinderPullback
  BundledLiftSquareEndpointCancellation BundledProjectionEndpointCancellation BundledProjectionEndpointPostcomposition
  CanonicalCylinderPostcomposition CylinderEndpointProjection CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition CylinderPostcomposition DirectedPullbackCylinder
  BundledPullbackEndpointEta BundledPullbackSquareEndpoint FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation LiftCylinderCompatibilityEndpoint OrderedTensorBeta OrderedTensorEta OrderedTensorEtaEndpoint OrderedTensorSources
  Presupposition ProductProjectionTyping PullbackConeSquareEndpointRebase PullbackEndpointCommutationPasting PullbackFormation
  PullbackSquarePastingLaws PullbackConeProjectionAgreement PullbackLiftBaseNormalization PullbackLiftCylinderAgreement PullbackLiftCylinderEndpointPaths PullbackLiftCylinderEndpointProjections
  PullbackLiftCylinderExtraction PullbackLiftCylinderLegs PullbackLiftProjectedArrowAgreement
  PullbackSquareProjectionRestriction TermFormation TensorUnit UnaryArrowTransport.
Import ListNotations.

Module C := PullbackLiftCylinderEndpointPaths.
Module R := PullbackSquareProjectionRestriction.
Module EPR := BundledProjectionEndpointPostcomposition.Bundled.
Module B := BundledCylinderProjectionEndpoint.
Module N := BundledLiftSquareEndpointCancellation.Actual.
Module Q := PullbackLiftEndpointCompatibilityReadout.Readout.
Module LC := BundledProjectionEndpointCancellation.Projection.
Module PB := BundledPostBetaEndpointCancellation.BundledBeta.
Module G := LiftCylinderCompatibilityEndpoint.

Section Lift.
Context (variance : sign) (side : side) (E S X p t a o old_lift old_equation : tm) (which : bool).
Local Definition W := C.W variance side E S X p t.
Local Definition U := C.B E S X p t.
Local Definition e := C.e E S X p t.
Local Definition q := C.q E S X p t.
Local Definition m := pullback_lift_total_cylinder_part variance side E S X p t a o old_lift 0.
Local Definition n := pullback_lift_base_cylinder_part variance side E S X p t a o 0.
Local Definition compat := pullback_lift_cylinder_agreement variance side E S X p t a o old_lift old_equation.
Local Definition A0 := B.A W side.
Local Definition B0 := B.B W side.
Local Definition V := B.V W side.
Local Definition generator := B.g W side.
Local Definition Wg := BundledProjectionEndpointCancellation.Projection.g_end W side which.
Local Definition eV := BundledCylinderProjections.left_leg A0 B0 E m.
Local Definition qV := BundledCylinderProjections.right_leg A0 B0 S n.
Local Definition zV := BundledCylinderProjections.square A0 B0 E S X p t m n compat.
Local Definition kV := B.k W E S X p t m n compat side.
Local Definition kW := C.at_end variance side E S X p t a o old_lift old_equation which.
Local Definition stop := C.stop variance side E S X p t a o which.
Local Definition etaE := thenm W U E stop e.
Local Definition etaS := thenm W U S stop q.
Local Definition betaE := PullbackLiftCylinderEndpointProjections.m_eval variance side E S X p t a o old_lift which.
Local Definition betaS := PullbackLiftCylinderEndpointProjections.n_eval variance side E S X p t a o which.
Local Definition toE := C.to_total variance side E S X p t a o old_lift old_equation which.
Local Definition toS := C.to_base variance side E S X p t a o old_lift old_equation which.
Local Definition chosen_square := C.square variance side E S X p t a o which.
Local Definition cone_square := PullbackLiftBaseNormalization.square_path variance side E S X p t kW.
Local Definition square_at_U := gen (pull_sg E S X p t) 3.
Local Definition delta := BundledProjectionEndpointCancellation.Projection.delta W E S X p t m n compat side which.

Local Definition e0 := thenm W U E kW e.
Local Definition s0 := thenm W U S kW q.
Local Definition left0 := thenm W E X e0 p.
Local Definition right0 := thenm W S X s0 t.
Local Definition left1 := R.A E S X p t V eV qV zV W Wg.
Local Definition right1 := R.C E S X p t V eV qV zV W Wg.
Local Definition left2 := R.B E X p V eV W Wg.
Local Definition right2 := R.D S X t V qV W Wg.
Local Definition left_chosen := thenm W E X etaE p.
Local Definition right_chosen := thenm W S X etaS t.

Local Definition transportE := projected_cone_map_change W V U E X Wg kV kW e p delta.
Local Definition transportS := projected_cone_map_change W V U S X Wg kV kW q t delta.
Local Definition ordinaryE := R.left_restricted E S X p t V eV qV zV W Wg.
Local Definition ordinaryS := R.right_restricted E S X p t V eV qV zV W Wg.
Local Definition left_tail := cylinder_endpoint_chain W X left2 (N.left_post variance side E S X p t a o old_lift which)
  left_chosen (N.left_rho variance side E S X p t a o old_lift which) (N.left_eval_beta variance side E S X p t a o old_lift which).
Local Definition right_tail := cylinder_endpoint_chain W X right2 (N.right_post variance side E S X p t a o which)
  right_chosen (N.right_rho variance side E S X p t a o which) (N.right_eval_beta variance side E S X p t a o which).
Local Definition postE := CylinderEndpointPostcompositionCoherences.post_eq W E X e0 etaE toE p.
Local Definition postS := CylinderEndpointPostcompositionCoherences.post_eq W S X s0 etaS toS t.
Local Definition given := R.given_restricted E S X p t V eV qV zV W Wg.
Local Definition restricted := restricted_cone_square E S X p t V eV qV zV W Wg.
Local Definition given_eq := N.bundled_lift_square_endpoint_cancellation variance side E S X p t a o old_lift old_equation which.
Local Definition ordinary_eq := pullback_square_projection_restriction E S X p t V eV qV zV W Wg.
Local Definition rebase_eq := cone_square_endpoint_rebase W V U E S X Wg kV kW e q p t delta square_at_U.
Local Definition postE_eq := EPR.bundled_projection_endpoint_postcomposition W E S X p t m n compat side true which etaE betaE.
Local Definition postS_eq := EPR.bundled_projection_endpoint_postcomposition W E S X p t m n compat side false which etaS betaS.

Definition pullback_lift_endpoint_commutation :=
  pullback_endpoint_commutation_paste W X left0 left1 left2 left_chosen right_chosen right2 right1 right0
    transportE ordinaryE left_tail chosen_square right_tail ordinaryS transportS given restricted cone_square postE postS
    given_eq ordinary_eq rebase_eq postE_eq postS_eq.

Local Lemma choice_shape v b u k :
  LiftCylinderCompatibilityEndpoint.at_endpoint v b u k = C.chosen v b u k.
Proof. destruct v, b; reflexivity. Qed.

Local Lemma chosen_total_map_shape :
  LiftCylinderCompatibilityEndpoint.m_stop variance
    (PullbackLiftCylinderAgreement.g_E variance side E S X p t)
    (PullbackLiftCylinderAgreement.t_E variance side E S X p t a o) which = etaE.
Proof.
  unfold LiftCylinderCompatibilityEndpoint.m_stop, etaE, stop, C.stop, C.chosen.
  rewrite choice_shape.
  change C.chosen with PullbackLiftCylinderExtraction.chosen.
  unfold PullbackLiftCylinderAgreement.g_E, PullbackLiftCylinderAgreement.t_E, PullbackLiftCylinderAgreement.g_S, PullbackLiftCylinderAgreement.t_S.
  rewrite PullbackLiftCylinderExtraction.chosen_map_shape.
  reflexivity.
Qed.

Local Lemma chosen_base_map_shape :
  LiftCylinderCompatibilityEndpoint.n_stop variance
    (PullbackLiftCylinderAgreement.g_S variance side E S X p t)
    (PullbackLiftCylinderAgreement.t_S variance side E S X p t a o) which = etaS.
Proof.
  unfold LiftCylinderCompatibilityEndpoint.n_stop, etaS, stop, C.stop, C.chosen.
  rewrite choice_shape.
  change C.chosen with PullbackLiftCylinderExtraction.chosen.
  unfold PullbackLiftCylinderAgreement.g_E, PullbackLiftCylinderAgreement.t_E, PullbackLiftCylinderAgreement.g_S, PullbackLiftCylinderAgreement.t_S.
  rewrite PullbackLiftCylinderExtraction.chosen_map_shape.
  reflexivity.
Qed.

Local Lemma chosen_total_shape :
  N.left_eval variance side E S X p t a o which = left_chosen.
Proof.
  unfold N.left_eval, Q.left_stop, LiftCylinderCompatibilityEndpoint.l_stop, Q.g_E, Q.t_E.
  now rewrite chosen_total_map_shape.
Qed.

Local Lemma chosen_base_shape :
  N.right_eval variance side E S X p t a o which = right_chosen.
Proof.
  unfold N.right_eval, Q.right_stop, LiftCylinderCompatibilityEndpoint.r_stop, Q.g_S, Q.t_S.
  now rewrite chosen_base_map_shape.
Qed.

Local Lemma binary_post_shape T Y f h :
  CylinderEndpointProjection.binary_post side W T Y f h = binary_comp A0 B0 T Y f h.
Proof.
  unfold A0, B0, B.A, B.B, PullbackLiftCylinderLegs.side_inputs. generalize W. now destruct side.
Qed.

Local Lemma cylinder_shape :
  B.cylinder W E S X p t m n compat side = C.m variance side E S X p t a o old_lift old_equation.
Proof.
  change (CylinderPostcomposition.post side W I_ V U generator kV = C.m variance side E S X p t a o old_lift old_equation).
  rewrite CanonicalCylinderPostcomposition.interval_post_shape, binary_post_shape.
  unfold C.m, pullback_lift_extraction_cylinder, pullback_lift_cylinder, bundled_binary_pullback_cylinder, C.agreement.
  reflexivity.
Qed.

Local Lemma evaluated_post_shape :
  CylinderPostcomposition.eval side W I_ U (CylinderPostcomposition.post side W I_ V U generator kV) (Iend which) = kW.
Proof.
  pose proof cylinder_shape as cylinder.
  unfold B.cylinder, B.U in cylinder.
  fold V generator kV in cylinder.
  change (pull E S X p t) with U in cylinder.
  rewrite cylinder, CanonicalCylinderPostcomposition.interval_eval_shape.
  reflexivity.
Qed.

Local Lemma cylinder_eval_shape :
  LC.cyl_end W E S X p t m n compat side which = kW.
Proof.
  unfold LC.cyl_end, LC.ev, LC.point, LC.cylinder.
  rewrite CanonicalCylinderPostcomposition.interval_eval_shape, cylinder_shape.
  reflexivity.
Qed.

Local Lemma raw_total_projection_shape :
  cylinder_endpoint_projection side W U E (B.cylinder W E S X p t m n compat side) e m
    (bundled_cylinder_projection A0 B0 E S X p t m n compat true) which etaE betaE = toE.
Proof.
  unfold toE, C.to_total, pullback_lift_total_endpoint_projection.
  change PullbackLiftCylinderEndpointProjections.chosen with PullbackLiftCylinderExtraction.chosen.
  rewrite PullbackLiftCylinderExtraction.chosen_map_shape, cylinder_shape.
  unfold C.m, pullback_lift_extraction_cylinder, PullbackLiftCylinderEndpointProjections.lift, C.agreement.
  reflexivity.
Qed.

Local Lemma raw_base_projection_shape :
  cylinder_endpoint_projection side W U S (B.cylinder W E S X p t m n compat side) q n
    (bundled_cylinder_projection A0 B0 E S X p t m n compat false) which etaS betaS = toS.
Proof.
  unfold toS, C.to_base, pullback_lift_base_endpoint_projection.
  change PullbackLiftCylinderEndpointProjections.chosen with PullbackLiftCylinderExtraction.chosen.
  rewrite PullbackLiftCylinderExtraction.chosen_map_shape, cylinder_shape.
  unfold C.m, pullback_lift_extraction_cylinder, PullbackLiftCylinderEndpointProjections.lift, C.agreement.
  reflexivity.
Qed.

Local Lemma total_post_beta_shape :
  N.left_eval_beta variance side E S X p t a o old_lift which =
    CylinderEndpointPostcompositionCoherences.post_eq W E X (PB.M side W E m which) etaE betaE p.
Proof.
  unfold N.left_eval_beta, G.l_beta, G.ev, PB.M, PB.ev, PB.I, PB.at_end.
  rewrite chosen_total_map_shape, CanonicalCylinderPostcomposition.interval_eval_shape.
  reflexivity.
Qed.

Local Lemma base_post_beta_shape :
  N.right_eval_beta variance side E S X p t a o which =
    CylinderEndpointPostcompositionCoherences.post_eq W S X (PB.M side W S n which) etaS betaS t.
Proof.
  unfold N.right_eval_beta, G.r_beta, G.ev, PB.M, PB.ev, PB.I, PB.at_end.
  rewrite chosen_base_map_shape, CanonicalCylinderPostcomposition.interval_eval_shape.
  reflexivity.
Qed.

Local Opaque thenm wh eqq cylinder_endpoint_chain reverse_map_equality.

Local Ltac expose_projection :=
  cbv beta iota zeta delta
    [BundledProjectionEndpointPostcomposition.chain
     BundledProjectionEndpointPostcomposition.reverse BundledPostBetaEndpointCancellation.chain BundledPostBetaEndpointCancellation.reverse
     BundledProjectionEndpointPostcomposition.post BundledProjectionEndpointPostcomposition.post_eq EPR.postmap
     EPR.A EPR.B EPR.C EPR.D EPR.F EPR.repair EPR.assoc EPR.ordinary EPR.rho
     LC.A LC.G LC.H LC.L LC.k_end LC.value LC.repair LC.assoc LC.whisk LC.beta LC.d LC.d_c
     LC.Z LC.U LC.V LC.k LC.r LC.kr LC.leg LC.g_end LC.point LC.generator LC.w LC.z LC.ev LC.ap
     B.Z B.U B.k B.k_r B.r B.leg B.g B.projection_beta B.beta B.w B.z B.V
     BundledCylinderProjections.target BundledCylinderProjections.projected BundledCylinderProjections.project
     BundledCylinderProjections.index BundledCylinderProjections.leg BundledCylinderProjections.projection_beta
     BundledCylinderProjections.V BundledCylinderProjections.generator BundledCylinderProjections.U BundledCylinderProjections.cone
     BundledCylinderProjections.left_leg BundledCylinderProjections.right_leg BundledCylinderProjections.inputs
     BundledCylinderProjections.square
     R.left_restricted R.right_restricted R.post
     R.a R.b R.k R.u R.v' R.P R.args R.U R.eta_E R.eta_S R.A R.B R.C R.D
     U C.B C.e C.q pull into_pull e q V kV generator Wg delta
     eV qV zV N.left_post N.left_rho N.right_post N.right_rho PB.C PB.M PB.postevaluated PB.leg_beta PB.F PB.s PB.readout PB.d_f PB.direct PB.ap PB.ev
     PB.V PB.f PB.g PB.shown PB.at_end PB.I PB.A0 PB.B0
     BundledPostBetaEndpoint.V BundledPostBetaEndpoint.beta BundledPostBetaEndpoint.f BundledPostBetaEndpoint.generator
     BundledPostBetaEndpoint.shown BundledPostBetaEndpoint.A BundledPostBetaEndpoint.B BundledPostBetaEndpoint.post
     A0 B0 B.A B.B].

Local Lemma bundled_leg_shapes W0 E0 S0 m0 n0 orientation first endpoint :
  let Z := B.Z E0 S0 first in
  let w := B.w m0 n0 first in
  EPR.D W0 E0 S0 m0 n0 orientation first endpoint = PB.F orientation W0 Z w endpoint /\
  EPR.F W0 E0 S0 m0 n0 orientation first endpoint = PB.M orientation W0 Z w endpoint /\
  EPR.rho W0 E0 S0 m0 n0 orientation first endpoint = PB.leg_beta orientation W0 Z w endpoint.
Proof.
  destruct first; cbv zeta; (split; [|split]); expose_projection;
    cbv beta iota zeta delta
      [CylinderPostcomposition.eval CylinderPostcomposition.cyl CylinderPostcomposition.shape
       CylinderEndpointProjection.evaluate CylinderEndpointProjection.shape];
    reflexivity.
Qed.

Local Lemma total_source_shape : (EPR.A W E S X p t m n compat side true which) = e0.
Proof.
  expose_projection.
  rewrite cylinder_eval_shape.
  unfold e0, U, e, C.B, C.e, pull, into_pull.
  reflexivity.
Qed.

Local Lemma total_middle_shape : thenm W E X (EPR.C W E S X p t m n compat side true which) p = left1.
Proof. unfold left1, R.A, R.C. expose_projection. reflexivity. Qed.

Local Lemma total_transport_shape :
  CylinderEndpointPostcompositionCoherences.post_eq W E X (EPR.A W E S X p t m n compat side true which) (EPR.C W E S X p t m n compat side true which)
    (cylinder_endpoint_chain W E (EPR.A W E S X p t m n compat side true which) (EPR.B W E S X p t m n compat side true which) (EPR.C W E S X p t m n compat side true which)
      (EPR.repair W E S X p t m n compat side true which) (EPR.assoc W E S X p t m n compat side true which)) p = transportE.
Proof.
  unfold transportE, projected_cone_map_change, PullbackConeSquareEndpointRebase.post,
    PullbackConeSquareEndpointRebase.chain.
  expose_projection.
  now rewrite !cylinder_eval_shape.
Qed.

Local Lemma total_ordinary_shape :
  CylinderEndpointPostcompositionCoherences.post_eq W E X (EPR.C W E S X p t m n compat side true which) (EPR.D W E S m n side true which)
    (EPR.ordinary W E S X p t m n compat side true which) p = ordinaryE.
Proof. unfold ordinaryE. expose_projection. reflexivity. Qed.

Local Lemma total_tail_shape :
  cylinder_endpoint_chain W X (thenm W E X (EPR.D W E S m n side true which) p)
    (thenm W E X (EPR.F W E S m n side true which) p) (thenm W E X etaE p)
    (CylinderEndpointPostcompositionCoherences.post_eq W E X (EPR.D W E S m n side true which) (EPR.F W E S m n side true which) (EPR.rho W E S m n side true which) p)
    (CylinderEndpointPostcompositionCoherences.post_eq W E X (EPR.F W E S m n side true which) etaE betaE p) = left_tail.
Proof.
  destruct (bundled_leg_shapes W E S m n side true which) as (leg_shape & value_shape & rho_shape).
  cbv beta iota zeta delta [B.Z B.w BundledCylinderProjections.target BundledCylinderProjections.projected] in
    leg_shape, value_shape, rho_shape.
  rewrite leg_shape, value_shape, rho_shape.
  unfold left_tail, N.left_post, N.left_rho.
  change (N.W variance side E S X p t) with W.
  change (N.m variance side E S X p t a o old_lift) with m.
  rewrite total_post_beta_shape.
  assert (source_shape : thenm W E X (PB.F side W E m which) p = left2).
  { unfold left2, R.B, R.D. expose_projection. reflexivity. }
  now rewrite source_shape.
Qed.

Local Lemma total_postcomposition_type_shape :
  EPR.bundled_projection_endpoint_postcomposition_type W E S X p t m n compat side true which etaE betaE =
    eqq W X left0 left_chosen postE
      (PullbackEndpointCommutationPasting.leg_word W X left0
        left1 left2 left_chosen transportE ordinaryE left_tail).
Proof.
  unfold EPR.bundled_projection_endpoint_postcomposition_type,
    EPR.P0, EPR.Z, EPR.m0, EPR.project, EPR.n0, EPR.path, EPR.A0, EPR.B0.
  change (B.U E S X p t) with U.
  change (B.Z E S true) with E.
  change (B.r E S X p t true) with e.
  change (B.w m n true) with m.
  change (B.A W side) with A0. change (B.B W side) with B0.
  rewrite raw_total_projection_shape.
  cbv beta iota zeta delta
    [BundledProjectionEndpointPostcomposition.post_projection_word BundledProjectionEndpointPostcomposition.chain
     BundledProjectionEndpointPostcomposition.post BundledProjectionEndpointPostcomposition.post_eq
     EPR.postmap PullbackEndpointCommutationPasting.leg_word PullbackEndpointCommutationPasting.chain].
  rewrite total_transport_shape, total_ordinary_shape, total_tail_shape.
  rewrite total_source_shape, total_middle_shape.
  reflexivity.
Qed.

Local Lemma base_source_shape : (EPR.A W E S X p t m n compat side false which) = s0.
Proof.
  expose_projection.
  rewrite cylinder_eval_shape.
  unfold s0, U, q, C.B, C.q, pull, into_pull.
  reflexivity.
Qed.

Local Lemma base_middle_shape : thenm W S X (EPR.C W E S X p t m n compat side false which) t = right1.
Proof. unfold right1, R.A, R.C. expose_projection. reflexivity. Qed.

Local Lemma base_transport_shape :
  CylinderEndpointPostcompositionCoherences.post_eq W S X (EPR.A W E S X p t m n compat side false which) (EPR.C W E S X p t m n compat side false which)
    (cylinder_endpoint_chain W S (EPR.A W E S X p t m n compat side false which) (EPR.B W E S X p t m n compat side false which) (EPR.C W E S X p t m n compat side false which)
      (EPR.repair W E S X p t m n compat side false which) (EPR.assoc W E S X p t m n compat side false which)) t = transportS.
Proof.
  unfold transportS, projected_cone_map_change, PullbackConeSquareEndpointRebase.post,
    PullbackConeSquareEndpointRebase.chain.
  expose_projection.
  now rewrite !cylinder_eval_shape.
Qed.

Local Lemma base_ordinary_shape :
  CylinderEndpointPostcompositionCoherences.post_eq W S X (EPR.C W E S X p t m n compat side false which) (EPR.D W E S m n side false which)
    (EPR.ordinary W E S X p t m n compat side false which) t = ordinaryS.
Proof. unfold ordinaryS. expose_projection. reflexivity. Qed.

Local Lemma base_tail_shape :
  cylinder_endpoint_chain W X (thenm W S X (EPR.D W E S m n side false which) t)
    (thenm W S X (EPR.F W E S m n side false which) t) (thenm W S X etaS t)
    (CylinderEndpointPostcompositionCoherences.post_eq W S X (EPR.D W E S m n side false which) (EPR.F W E S m n side false which) (EPR.rho W E S m n side false which) t)
    (CylinderEndpointPostcompositionCoherences.post_eq W S X (EPR.F W E S m n side false which) etaS betaS t) = right_tail.
Proof.
  destruct (bundled_leg_shapes W E S m n side false which) as (leg_shape & value_shape & rho_shape).
  cbv beta iota zeta delta [B.Z B.w BundledCylinderProjections.target BundledCylinderProjections.projected] in
    leg_shape, value_shape, rho_shape.
  rewrite leg_shape, value_shape, rho_shape.
  unfold right_tail, N.right_post, N.right_rho.
  change (N.W variance side E S X p t) with W.
  change (N.n variance side E S X p t a o) with n.
  rewrite base_post_beta_shape.
  assert (source_shape : thenm W S X (PB.F side W S n which) t = right2).
  { unfold right2, R.B, R.D. expose_projection. reflexivity. }
  now rewrite source_shape.
Qed.

Local Lemma base_postcomposition_type_shape :
  EPR.bundled_projection_endpoint_postcomposition_type W E S X p t m n compat side false which etaS betaS =
    eqq W X right0 right_chosen postS
      (PullbackEndpointCommutationPasting.leg_word W X right0
        right1 right2 right_chosen transportS ordinaryS right_tail).
Proof.
  unfold EPR.bundled_projection_endpoint_postcomposition_type,
    EPR.P0, EPR.Z, EPR.m0, EPR.project, EPR.n0, EPR.path, EPR.A0, EPR.B0.
  change (B.U E S X p t) with U.
  change (B.Z E S false) with S.
  change (B.r E S X p t false) with q.
  change (B.w m n false) with n.
  change (B.A W side) with A0. change (B.B W side) with B0.
  rewrite raw_base_projection_shape.
  cbv beta iota zeta delta
    [BundledProjectionEndpointPostcomposition.post_projection_word BundledProjectionEndpointPostcomposition.chain
     BundledProjectionEndpointPostcomposition.post BundledProjectionEndpointPostcomposition.post_eq
     EPR.postmap PullbackEndpointCommutationPasting.leg_word PullbackEndpointCommutationPasting.chain].
  rewrite base_transport_shape, base_ordinary_shape, base_tail_shape.
  rewrite base_source_shape, base_middle_shape.
  reflexivity.
Qed.

Local Transparent cylinder_endpoint_chain.

Local Lemma commutation_shape :
  pullback_endpoint_commutation_paste_type W X left0 right0 left_chosen right_chosen postE postS cone_square chosen_square =
    pullback_lift_endpoint_commutation_type variance side E S X p t a o old_lift old_equation which.
Proof.
  unfold pullback_endpoint_commutation_paste_type, pullback_lift_endpoint_commutation_type,
    pullback_cone_projection_commutes, pasted_square_cancellation_type, PullbackSquarePastingLaws.chain,
    PullbackEndpointCommutationPasting.chain, cylinder_endpoint_chain, cone_square, PullbackLiftBaseNormalization.square_path,
    PullbackLiftBaseNormalization.point_E, PullbackLiftBaseNormalization.point_S, PullbackLiftBaseNormalization.pref_E,
    PullbackLiftBaseNormalization.pref_S, PullbackLiftBaseNormalization.leg_E, PullbackLiftBaseNormalization.leg_S,
    PullbackLiftBaseNormalization.e_X, PullbackLiftBaseNormalization.q_X, three,
    left0, right0, left_chosen, right_chosen, postE, postS, e0, s0, etaE, etaS,
    CylinderEndpointPostcompositionCoherences.post_eq, C.total, C.base, chosen_square.
  cbv beta iota zeta delta
    [e0 s0 W U e q kW stop toE toS C.W C.B C.e C.q C.Q C.P
     PullbackLiftBaseNormalization.W PullbackLiftBaseNormalization.B PullbackLiftBaseNormalization.e PullbackLiftBaseNormalization.q
     PullbackLiftBaseNormalization.Q PullbackLiftBaseNormalization.P
     PullbackConeProjectionAgreement.a0 PullbackConeProjectionAgreement.b0 PullbackConeProjectionAgreement.a1
     PullbackConeProjectionAgreement.b1 PullbackConeProjectionAgreement.A PullbackConeProjectionAgreement.B
     PullbackConeProjectionAgreement.w PullbackConeProjectionAgreement.assoc_E PullbackConeProjectionAgreement.assoc_S
     PullbackConeProjectionAgreement.post_left PullbackConeProjectionAgreement.post_right PullbackConeProjectionAgreement.P
     PullbackConeProjectionAgreement.U PullbackConeProjectionAgreement.e PullbackConeProjectionAgreement.q
     PullbackConeProjectionAgreement.e_X PullbackConeProjectionAgreement.q_X PullbackConeProjectionAgreement.map_E
     PullbackConeProjectionAgreement.map_S three].
  reflexivity.
Qed.

Local Opaque pullback_endpoint_commutation_paste thenm eqq.
Theorem pullback_lift_endpoint_commutation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  let R0 := comma_sg variance side E X p in
  derivable Sigma (j_tm Gamma a (mapT (gen R0 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R0 0) X (thenm (gen R0 0) E X a p) (gen R0 2))) ->
  derivable Sigma (j_tm Gamma old_lift (arrv variance side (gen R0 0) E (gen R0 1) a)) ->
  derivable Sigma (j_tm Gamma old_equation
    (lift_ty variance side E X p (gen R0 0) (gen R0 1) (gen R0 2) (gen R0 3) 3 a o old_lift (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma pullback_lift_endpoint_commutation
    (pullback_lift_endpoint_commutation_type variance side E S X p t a o old_lift old_equation which)).
Proof.
  intros registry E_type S_type X_type p_type t_type R0 a_type o_type old_lift_type old_eq_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type U_square_type].
  destruct (fibration_comma_typed Sigma Gamma variance side U S q registry U_type S_type q_type) as (W_type & source_type & _).
  destruct (family_pullback_lift_targets_typed Sigma Gamma variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type _].
  assert (stop_type : derivable Sigma (j_tm Gamma stop (mapT W U))).
  { unfold stop, C.stop.
    assert (choose : forall v b, derivable Sigma (j_tm Gamma
      (C.chosen v b (C.g variance side E S X p t) (C.target variance side E S X p t a o)) (mapT W U))).
    { intros [] []; assumption. }
    exact (choose variance which). }
  pose proof (pullback_lift_cylinder_legs_typed variance side E S X p t a o old_lift Sigma Gamma registry
    E_type S_type X_type p_type t_type a_type o_type old_lift_type) as [m_parts n_parts].
  pose proof (pullback_lift_cylinder_agreement_typed variance side E S X p t a o old_lift old_equation Sigma Gamma registry
    E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type) as compat_type.
  pose proof (PullbackLiftCylinderEndpointProjections.oriented_endpoint Sigma Gamma variance side W E _ _ _ which m_parts) as betaE_type.
  pose proof (PullbackLiftCylinderEndpointProjections.oriented_endpoint Sigma Gamma variance side W S _ _ _ which n_parts) as betaS_type.
  destruct m_parts as (m_type & _). destruct n_parts as (n_type & _).
  pose proof (term_context _ _ _ _ W_type) as context.
  destruct (free_arrow_typed Sigma Gamma context) as (I_type & ends & _).
  assert (A0_type : derivable Sigma (j_tm Gamma A0 star)).
  { unfold A0, B.A.
    assert (head_type : forall s, derivable Sigma (j_tm Gamma (fst (PullbackLiftCylinderLegs.side_inputs s W)) star)).
    { intros []; assumption. }
    exact (head_type side). }
  assert (B0_type : derivable Sigma (j_tm Gamma B0 star)).
  { unfold B0, B.B.
    assert (tail_type : forall s, derivable Sigma (j_tm Gamma (snd (PullbackLiftCylinderLegs.side_inputs s W)) star)).
    { intros []; assumption. }
    exact (tail_type side). }
  assert (input_types : Forall (fun T => derivable Sigma (j_tm Gamma T star)) [A0; B0]) by now repeat constructor.
  assert (inputs_shape : cylinder_inputs side W = [A0; B0]).
  { unfold A0, B0, B.A, B.B, PullbackLiftCylinderLegs.side_inputs. generalize W. now destruct side. }
  assert (endpoint_inputs_shape : B.inputs W side = [A0; B0]).
  { unfold B.inputs. now rewrite <- CanonicalCylinderPostcomposition.cylinder_input_shape. }
  change (derivable Sigma (j_tm Gamma m (maps (cylinder_inputs side W) E))) in m_type.
  change (derivable Sigma (j_tm Gamma n (maps (cylinder_inputs side W) S))) in n_type.
  rewrite inputs_shape in m_type, n_type.
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Sigma Gamma [A0; B0] registry context input_types) as V_type.
  pose proof (ordered_tensor_generator_typed Sigma Gamma [A0; B0] registry context input_types) as gen_type.
  pose proof (bundle_multimap_typed Sigma Gamma [A0; B0] E m registry input_types E_type m_type) as eV_type.
  pose proof (bundle_multimap_typed Sigma Gamma [A0; B0] S n registry input_types S_type n_type) as qV_type.
  pose proof (bundled_binary_pullback_square_typed Sigma Gamma A0 B0 E S X p t m n compat registry
    A0_type B0_type E_type S_type X_type p_type t_type m_type n_type compat_type) as zV_type.
  pose proof (into_pull_typed Sigma Gamma E S X p t V eV qV zV registry E_type S_type X_type p_type t_type V_type eV_type qV_type
    zV_type) as kV_type.
  assert (gen_checked : derivable Sigma (j_tm Gamma generator (maps (cylinder_inputs side W) V))) by now rewrite inputs_shape.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W V generator which registry gen_checked) as Wg_typed.
  change (derivable Sigma (j_tm Gamma (pullback_cylinder_end side W V generator which) (mapT W V))) in Wg_typed.
  rewrite <- CanonicalCylinderPostcomposition.interval_eval_shape in Wg_typed.
  assert (Wg_type : derivable Sigma (j_tm Gamma Wg (mapT W V))) by exact Wg_typed.
  pose proof (pullback_lift_extraction_cylinder_typed variance side E S X p t a o old_lift old_equation Sigma Gamma registry
    E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type) as cylinder_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W U _ which registry cylinder_type) as kW_type.
  assert (gen_endpoint_input : derivable Sigma (j_tm Gamma generator (maps (B.inputs W side) V))) by now rewrite endpoint_inputs_shape.
  pose proof (cylinder_post_endpoint_typed Sigma Gamma side W I_ V U generator kV (Iend which)
    W_type I_type V_type U_type gen_endpoint_input kV_type (ends which)) as delta_checked.
  assert (delta_type : derivable Sigma (j_tm Gamma delta (eqm W U kW (thenm W V U Wg kV)))).
  { unfold cylinder_post_endpoint_type in delta_checked.
    rewrite evaluated_post_shape in delta_checked.
    exact delta_checked. }
  pose proof (PullbackLiftBaseNormalization.square_path_typed variance side E S X p t Sigma Gamma stop registry
    W_type U_type E_type S_type X_type stop_type e_type q_type p_type t_type U_square_type) as chosen_square_type.
  unfold stop in chosen_square_type.
  rewrite C.readout_square_shape in chosen_square_type.
  pose proof (pullback_square_projection_restriction_typed E S X p t V eV qV zV W Wg Sigma Gamma registry
    E_type S_type X_type p_type t_type V_type eV_type qV_type zV_type W_type Wg_type) as ordinary_type.
  pose proof (cone_square_endpoint_rebase_typed W V U E S X Wg kV kW e q p t delta square_at_U Sigma Gamma registry
    W_type V_type U_type E_type S_type X_type Wg_type kV_type kW_type e_type q_type p_type t_type delta_type U_square_type) as rebase_type.
  assert (norm_square_type : derivable Sigma (j_tm Gamma (N.N.R.square W E S X p t m n compat side)
    (eqm (N.N.R.tensor W side) X (N.N.R.left W E X p m side) (N.N.R.right W S X t n side)))).
  { unfold N.N.R.tensor, N.N.R.inputs, N.N.R.left, N.N.R.right,
      BundledPullbackEndpointEta.left, BundledPullbackEndpointEta.right, BundledPullbackEndpointEta.V, BundledPullbackEndpointEta.ss.
    rewrite inputs_shape. exact zV_type. }
  assert (m_binary_type : derivable Sigma (j_tm Gamma m (maps (B.inputs W side) E))) by now rewrite endpoint_inputs_shape.
  assert (n_binary_type : derivable Sigma (j_tm Gamma n (maps (B.inputs W side) S))) by now rewrite endpoint_inputs_shape.
  pose proof (N.bundled_lift_square_endpoint_cancellation_typed variance side E S X p t a o old_lift old_equation which Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type m_binary_type n_binary_type compat_type norm_square_type) as given_type.
  assert (betaE_checked : derivable Sigma (j_tm Gamma betaE (eqm W E (EPR.F W E S m n side true which) etaE))).
  { change (derivable Sigma (j_tm Gamma betaE (eqm W E (CylinderPostcomposition.eval side W I_ E m (Iend which)) etaE))).
    rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
    unfold etaE, stop, C.stop, C.chosen.
    rewrite <- PullbackLiftCylinderExtraction.chosen_map_shape.
    exact betaE_type. }
  assert (betaS_checked : derivable Sigma (j_tm Gamma betaS (eqm W S (EPR.F W E S m n side false which) etaS))).
  { change (derivable Sigma (j_tm Gamma betaS (eqm W S (CylinderPostcomposition.eval side W I_ S n (Iend which)) etaS))).
    rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
    unfold etaS, stop, C.stop, C.chosen.
    rewrite <- PullbackLiftCylinderExtraction.chosen_map_shape.
    exact betaS_type. }
  pose proof (EPR.bundled_projection_endpoint_postcomposition_typed W E S X p t m n compat side true which etaE betaE Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type m_binary_type n_binary_type zV_type betaE_checked) as postE_type.
  pose proof (EPR.bundled_projection_endpoint_postcomposition_typed W E S X p t m n compat side false which etaS betaS Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type m_binary_type n_binary_type zV_type betaS_checked) as postS_type.
  change (derivable Sigma (j_tm Gamma chosen_square (eqm W X left_chosen right_chosen))) in chosen_square_type.
  assert (evaluated_square_shape : BundledPullbackSquareEndpoint.square_end W E S X p t m n compat side which =
    wh W V X Wg (thenm V E X eV p) (thenm V S X qV t) zV).
  { cbv beta iota zeta delta
      [BundledPullbackSquareEndpoint.square_end BundledPullbackSquareEndpoint.tensor BundledPullbackSquareEndpoint.gen_end
       BundledPullbackSquareEndpoint.left BundledPullbackSquareEndpoint.right BundledPullbackSquareEndpoint.inputs
       BundledPullbackSquareEndpoint.square OrderedTensorEtaEndpoint.gen_end OrderedTensorEtaEndpoint.tensor
       OrderedTensorEtaEndpoint.generator OrderedTensorEtaEndpoint.sources
       BundledPullbackEndpointEta.left BundledPullbackEndpointEta.right BundledPullbackEndpointEta.V BundledPullbackEndpointEta.ss
       BundledPullbackEndpointEta.square].
    rewrite inputs_shape.
    reflexivity. }
  assert (given_shape : N.bundled_lift_square_endpoint_cancellation_type variance side E S X p t a o old_lift old_equation which =
    eqq W X left2 right2 given (PullbackEndpointCommutationPasting.given_word W X left2 left_chosen right_chosen right2 left_tail chosen_square right_tail)).
  { unfold N.bundled_lift_square_endpoint_cancellation_type, BundledLiftSquareEndpointCancellation.normalized_restriction_type,
      N.square, N.N.square_end, N.W, N.m, N.n, N.agreement.
    change (PullbackLiftCylinderAgreement.W variance side E S X p t) with W.
    change (pullback_lift_total_cylinder_part variance side E S X p t a o old_lift 0) with m.
    change (pullback_lift_base_cylinder_part variance side E S X p t a o 0) with n.
    change (pullback_lift_cylinder_agreement variance side E S X p t a o old_lift old_equation) with compat.
    rewrite evaluated_square_shape, chosen_total_shape, chosen_base_shape.
    cbv beta iota zeta delta
      [given R.given_restricted restricted_given_square R.rebase PullbackEndpointCommutationPasting.given_word
       N.left N.left_assoc N.left_post N.left_rho N.left_eval_beta N.right N.right_assoc N.right_post N.right_rho N.right_eval_beta
       N.chosen Q.readout left2 right2 R.B R.D eV qV chosen_square left_tail right_tail
       N.left_assoc_path N.right_assoc_path N.B.G N.B.H N.B.g N.B.f N.B.V N.B.ev N.B.I N.B.at_end
       N.B.associa N.B.P.f N.B.P.generator N.B.P.V
       BundledCylinderProjections.left_leg BundledCylinderProjections.right_leg BundledCylinderProjections.inputs
       Wg BundledProjectionEndpointCancellation.Projection.g_end BundledProjectionEndpointCancellation.Projection.ev
       BundledProjectionEndpointCancellation.Projection.generator BundledProjectionEndpointCancellation.Projection.V
       BundledProjectionEndpointCancellation.Projection.point
       B.g B.V A0 B0 B.A B.B zV
       PullbackEndpointCommutationPasting.chain BundledLiftSquareEndpointCancellation.chain].
    reflexivity. }
  rewrite given_shape in given_type.
  change (derivable Sigma (j_tm Gamma ordinary_eq (eqq W X left1 right2
    (cylinder_endpoint_chain W X left1 left2 right2 ordinaryE given)
    (cylinder_endpoint_chain W X left1 right1 right2 restricted ordinaryS)))) in ordinary_type.
  change (derivable Sigma (j_tm Gamma rebase_eq (eqq W X left0 right1
    (cylinder_endpoint_chain W X left0 right0 right1 cone_square transportS)
    (cylinder_endpoint_chain W X left0 left1 right1 transportE restricted)))) in rebase_type.
  rewrite total_postcomposition_type_shape in postE_type.
  rewrite base_postcomposition_type_shape in postS_type.
  rewrite <- commutation_shape.
  exact (pullback_endpoint_commutation_paste_typed Sigma Gamma W X left0 left1 left2 left_chosen right_chosen right2 right1 right0
    transportE ordinaryE left_tail chosen_square right_tail ordinaryS transportS given restricted cone_square postE postS
    given_eq ordinary_eq rebase_eq postE_eq postS_eq registry W_type X_type chosen_square_type given_type ordinary_type
    rebase_type postE_type postS_type).
Qed.
End Lift.
