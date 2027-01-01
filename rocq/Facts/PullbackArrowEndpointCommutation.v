(* Compatible arrows in a pullback yield its canonical endpoint cone commutations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BundledCylinderProjectionEndpoint BundledCylinderProjections BundledCylinderPullback
  BundledLiftSquareEndpointCancellation BundledProjectionEndpointCancellation BundledProjectionEndpointPostcomposition
  CanonicalCylinderPostcomposition CylinderEndpointProjection CylinderEndpointPostcompositionCoherences CylinderEvaluationPostcomposition CylinderPostcomposition DirectedPullbackCylinder
  BundledPullbackEndpointEta BundledPullbackSquareEndpoint FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation LiftCylinderCompatibilityEndpoint OrderedTensorBeta OrderedTensorEta OrderedTensorEtaEndpoint OrderedTensorSources
  Presupposition ProductProjectionTyping PullbackConeSquareEndpointRebase PullbackEndpointCommutationPasting PullbackFormation
  PullbackSquarePastingLaws PullbackConeProjectionAgreement PullbackConeComparison PullbackConeReadout PullbackLiftBaseNormalization PullbackLiftCylinderAgreement PullbackLiftCylinderEndpointPaths PullbackLiftCylinderEndpointProjections
  PullbackLiftCylinderExtraction PullbackLiftCylinderLegs PullbackLiftProjectedArrowAgreement
  PullbackSquareProjectionRestriction TermFormation TensorUnit UnaryArrowTransport UnaryMapEquations ResultTypeFormation.
From CaTTExp.Facts Require Import PullbackArrowCylinder PullbackLiftEndpointCompatibilityReadout PullbackSquareAt.
Import ListNotations.

Module C := PullbackArrowCylinder.
Module R := PullbackSquareProjectionRestriction.
Module EPR := BundledProjectionEndpointPostcomposition.Bundled.
Module B := BundledCylinderProjectionEndpoint.
Module N := BundledLiftSquareEndpointCancellation.ArrowSquare.
Module Q := PullbackLiftEndpointCompatibilityReadout.ArrowReadout.
Module LC := BundledProjectionEndpointCancellation.Projection.
Module PB := BundledPostBetaEndpointCancellation.BundledBeta.
Module G := LiftCylinderCompatibilityEndpoint.

Section Lift.
Context (variance : sign) (side : side) (W E S X p t a b z w h : tm) (which : bool).
Local Definition U := C.U E S X p t.
Local Definition e := C.e E S X p t.
Local Definition q := C.q E S X p t.
Local Definition l := Q.l W E S X p t a.
Local Definition r := Q.r W E S X p t b.
Local Definition m := C.m variance side W E S X p t a b z.
Local Definition n := C.n variance side W E S X p t a b w.
Local Definition compat := C.compat variance side W E S X p t a b z w l r h.
Local Definition lifted := pullback_arrow_cylinder variance side W E S X p t a b z w l r h.
Local Definition A0 := B.A W side.
Local Definition B0 := B.B W side.
Local Definition V := B.V W side.
Local Definition generator := B.g W side.
Local Definition Wg := BundledProjectionEndpointCancellation.Projection.g_end W side which.
Local Definition eV := BundledCylinderProjections.left_leg A0 B0 E m.
Local Definition qV := BundledCylinderProjections.right_leg A0 B0 S n.
Local Definition zV := BundledCylinderProjections.square A0 B0 E S X p t m n compat.
Local Definition kV := B.k W E S X p t m n compat side.
Local Definition kW := pullback_cylinder_end side W U lifted which.
Local Definition stop := C.selected variance a b which.
Local Definition etaE := thenm W U E stop e.
Local Definition etaS := thenm W U S stop q.
Local Definition betaE := C.E_eval variance side W E S X p t a b z which.
Local Definition betaS := C.S_eval variance side W E S X p t a b w which.
Local Definition toE := pullback_arrow_cylinder_total_endpoint variance side W E S X p t a b z w l r h which.
Local Definition toS := pullback_arrow_cylinder_base_endpoint variance side W E S X p t a b z w l r h which.
Local Definition chosen_square := pullback_square_at W U E S X stop e q p t (gen (pull_sg E S X p t) 3).
Local Definition cone_square := pullback_square_at W U E S X kW e q p t (gen (pull_sg E S X p t) 3).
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
Local Definition left_tail := cylinder_endpoint_chain W X left2 (N.left_post variance side W E S X p t a b z which)
  left_chosen (N.left_rho variance side W E S X p t a b z which) (N.left_eval_beta variance side W E S X p t a b z which).
Local Definition right_tail := cylinder_endpoint_chain W X right2 (N.right_post variance side W E S X p t a b w which)
  right_chosen (N.right_rho variance side W E S X p t a b w which) (N.right_eval_beta variance side W E S X p t a b w which).
Local Definition postE := CylinderEndpointPostcompositionCoherences.post_eq W E X e0 etaE toE p.
Local Definition postS := CylinderEndpointPostcompositionCoherences.post_eq W S X s0 etaS toS t.
Local Definition given := R.given_restricted E S X p t V eV qV zV W Wg.
Local Definition restricted := restricted_cone_square E S X p t V eV qV zV W Wg.
Local Definition given_eq := N.bundled_arrow_square_endpoint_cancellation variance side W E S X p t a b z w h which.
Local Definition ordinary_eq := pullback_square_projection_restriction E S X p t V eV qV zV W Wg.
Local Definition rebase_eq := cone_square_endpoint_rebase W V U E S X Wg kV kW e q p t delta square_at_U.
Local Definition postE_eq := EPR.bundled_projection_endpoint_postcomposition W E S X p t m n compat side true which etaE betaE.
Local Definition postS_eq := EPR.bundled_projection_endpoint_postcomposition W E S X p t m n compat side false which etaS betaS.

Definition pullback_arrow_endpoint_commutation :=
  pullback_endpoint_commutation_paste W X left0 left1 left2 left_chosen right_chosen right2 right1 right0
    transportE ordinaryE left_tail chosen_square right_tail ordinaryS transportS given restricted cone_square postE postS
    given_eq ordinary_eq rebase_eq postE_eq postS_eq.

Local Lemma choice_shape v i x y :
  G.at_endpoint v i x y = PullbackLiftCylinderEndpointProjections.chosen v i x y.
Proof. destruct v, i; reflexivity. Qed.

Local Lemma chosen_total_map_shape :
  G.m_stop variance (Q.g_E W E S X p t a) (Q.t_E W E S X p t b) which = etaE.
Proof. unfold etaE, G.m_stop, Q.g_E, Q.t_E, stop, C.selected, Q.total. destruct variance, which; reflexivity. Qed.

Local Lemma chosen_base_map_shape :
  G.n_stop variance (Q.g_S W E S X p t a) (Q.t_S W E S X p t b) which = etaS.
Proof. unfold etaS, G.n_stop, Q.g_S, Q.t_S, stop, C.selected, Q.base. destruct variance, which; reflexivity. Qed.

Local Lemma chosen_square_shape :
  N.chosen variance W E S X p t a b which = chosen_square.
Proof.
  unfold N.chosen, Q.readout, Q.stop, Q.square, chosen_square, stop, C.selected.
  now rewrite choice_shape.
Qed.

Local Lemma chosen_total_shape : N.left_eval variance W E S X p t a b which = left_chosen.
Proof. unfold N.left_eval, Q.left_stop, G.l_stop. now rewrite chosen_total_map_shape. Qed.

Local Lemma chosen_base_shape : N.right_eval variance W E S X p t a b which = right_chosen.
Proof. unfold N.right_eval, Q.right_stop, G.r_stop. now rewrite chosen_base_map_shape. Qed.

Local Lemma binary_post_shape T Y f p0 :
  CylinderEndpointProjection.binary_post side W T Y f p0 = binary_comp A0 B0 T Y f p0.
Proof.
  unfold A0, B0, B.A, B.B, PullbackLiftCylinderLegs.side_inputs. generalize W. now destruct side.
Qed.

Local Lemma cylinder_shape :
  B.cylinder W E S X p t m n compat side = lifted.
Proof.
  change (CylinderPostcomposition.post side W I_ V U generator kV = lifted).
  rewrite CanonicalCylinderPostcomposition.interval_post_shape, binary_post_shape.
  unfold lifted, pullback_arrow_cylinder, bundled_binary_pullback_cylinder.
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
  unfold toE, pullback_arrow_cylinder_total_endpoint, C.selected, C.onE.
  rewrite cylinder_shape.
  reflexivity.
Qed.

Local Lemma raw_base_projection_shape :
  cylinder_endpoint_projection side W U S (B.cylinder W E S X p t m n compat side) q n
    (bundled_cylinder_projection A0 B0 E S X p t m n compat false) which etaS betaS = toS.
Proof.
  unfold toS, pullback_arrow_cylinder_base_endpoint, C.selected, C.onS.
  rewrite cylinder_shape.
  reflexivity.
Qed.

Local Lemma total_post_beta_shape :
  N.left_eval_beta variance side W E S X p t a b z which =
    CylinderEndpointPostcompositionCoherences.post_eq W E X (PB.M side W E m which) etaE betaE p.
Proof.
  unfold N.left_eval_beta, N.g_E, N.t_E, G.l_beta, G.ev, PB.M, PB.ev, PB.I, PB.at_end.
  rewrite chosen_total_map_shape, CanonicalCylinderPostcomposition.interval_eval_shape.
  unfold betaE, C.E_eval, C.onE, C.row, Q.g_E, Q.t_E, Q.total, G.m_beta, G.endpoint_row.
  change (G.m variance side W E (Q.total W E S X p t a) (Q.total W E S X p t b) z) with m.
  reflexivity.
Qed.

Local Lemma base_post_beta_shape :
  N.right_eval_beta variance side W E S X p t a b w which =
    CylinderEndpointPostcompositionCoherences.post_eq W S X (PB.M side W S n which) etaS betaS t.
Proof.
  unfold N.right_eval_beta, N.g_S, N.t_S, G.r_beta, G.ev, PB.M, PB.ev, PB.I, PB.at_end.
  rewrite chosen_base_map_shape, CanonicalCylinderPostcomposition.interval_eval_shape.
  unfold betaS, C.S_eval, C.onS, C.row, Q.g_S, Q.t_S, Q.base, G.n_beta, G.endpoint_row.
  change (G.n variance side W S (Q.base W E S X p t a) (Q.base W E S X p t b) w) with n.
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
     U C.U C.e C.q pull into_pull e q V kV generator Wg delta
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
  unfold e0, U, e, C.U, C.e, pull, into_pull.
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
  change (N.m variance side W E S X p t a b z) with m.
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
  unfold s0, U, q, C.U, C.q, pull, into_pull.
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
  change (N.n variance side W E S X p t a b w) with n.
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

Definition pullback_arrow_endpoint_commutation_type :=
  pullback_cone_projection_commutes E S X p t W etaE etaS chosen_square kW toE toS.
Local Definition endpoint_cone := pullback_cone_readout E S X p t W stop.
Local Definition from_stop := pullback_cone_readout_comparison E S X p t W stop.
Local Definition compatible :=
  pullback_cone_projection_agreement E S X p t W etaE etaS chosen_square kW toE toS pullback_arrow_endpoint_commutation.
Local Definition from_end :=
  pullback_cone_from_projections E S X p t W etaE etaS chosen_square kW toE toS compatible.
Definition pullback_arrow_endpoint_path :=
  unary_map_span W U endpoint_cone kW stop from_end from_stop.

Local Lemma commutation_shape :
  pullback_endpoint_commutation_paste_type W X left0 right0 left_chosen right_chosen postE postS cone_square chosen_square =
    pullback_arrow_endpoint_commutation_type.
Proof.
  unfold pullback_endpoint_commutation_paste_type, pullback_arrow_endpoint_commutation_type,
    pullback_cone_projection_commutes, pasted_square_cancellation_type, PullbackSquarePastingLaws.chain,
    PullbackEndpointCommutationPasting.chain, cylinder_endpoint_chain, cone_square, pullback_square_at, three,
    left0, right0, left_chosen, right_chosen, postE, postS, e0, s0, etaE, etaS,
    CylinderEndpointPostcompositionCoherences.post_eq.
  reflexivity.
Qed.

Local Opaque pullback_endpoint_commutation_paste thenm eqq pullback_arrow_cylinder
  pullback_arrow_cylinder_total_endpoint pullback_arrow_cylinder_base_endpoint
  pullback_cylinder_end pullback_cone_projection_commutes pullback_square_at.
Theorem pullback_arrow_endpoint_commutation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma a (mapT W U)) -> derivable Sigma (j_tm Gamma b (mapT W U)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E (C.onE W E S X p t a) (C.onE W E S X p t b))) ->
  derivable Sigma (j_tm Gamma w (arrv variance side W S (C.onS W E S X p t a) (C.onS W E S X p t b))) ->
  derivable Sigma (j_tm Gamma h
    (PullbackLiftCylinderAgreement.arrow_agrees variance side W E S X
      (C.onE W E S X p t a) (C.onE W E S X p t b) (C.onS W E S X p t a) (C.onS W E S X p t b) z w p t l r)) ->
  derivable Sigma (j_tm Gamma pullback_arrow_endpoint_commutation pullback_arrow_endpoint_commutation_type) /\
  derivable Sigma (j_tm Gamma pullback_arrow_endpoint_path (eqm W U kW stop)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type a_type b_type z_type w_type comparison.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type U_square_type].
  assert (stop_type : derivable Sigma (j_tm Gamma stop (mapT W U))).
  { unfold stop, C.selected, PullbackLiftCylinderEndpointProjections.chosen. destruct variance, which; assumption. }
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type E_type a_type e_type) as aE.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type E_type b_type e_type) as bE.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type S_type a_type q_type) as aS.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type S_type b_type q_type) as bS.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type aE p_type) as xa.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type bE p_type) as xb.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type aS t_type) as ya.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type bS t_type) as yb.
  pose proof (pullback_square_at_typed Sigma Gamma W U E S X a e q p t square_at_U
    registry W_type U_type E_type S_type X_type a_type e_type q_type p_type t_type U_square_type) as aSquare.
  pose proof (pullback_square_at_typed Sigma Gamma W U E S X b e q p t square_at_U
    registry W_type U_type E_type S_type X_type b_type e_type q_type p_type t_type U_square_type) as bSquare.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type X_type xa ya aSquare) as l_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type X_type xb yb bSquare) as r_type.
  pose proof (PullbackLiftCylinderLegs.leg_formed_from_cell Sigma Gamma variance side W E _ _ z
    registry W_type E_type aE bE z_type) as m_parts.
  pose proof (PullbackLiftCylinderLegs.leg_formed_from_cell Sigma Gamma variance side W S _ _ w
    registry W_type S_type aS bS w_type) as n_parts.
  pose proof (PullbackLiftCylinderAgreement.lift_cylinder_agreement_typed Sigma Gamma variance side W E S X
    _ _ _ _ z w p t l r h registry W_type E_type S_type X_type aE bE aS bS z_type w_type p_type t_type
    l_type r_type comparison) as compat_type.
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
  pose proof compat_type as binary_compat_type.
  rewrite PullbackLiftCylinderAgreement.agrees_binary_shape in binary_compat_type.
  pose proof (bundled_binary_pullback_square_typed Sigma Gamma A0 B0 E S X p t m n compat registry
    A0_type B0_type E_type S_type X_type p_type t_type m_type n_type binary_compat_type) as zV_type.
  pose proof (into_pull_typed Sigma Gamma E S X p t V eV qV zV registry E_type S_type X_type p_type t_type V_type eV_type qV_type
    zV_type) as kV_type.
  assert (gen_checked : derivable Sigma (j_tm Gamma generator (maps (cylinder_inputs side W) V))) by now rewrite inputs_shape.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W V generator which registry gen_checked) as Wg_typed.
  change (derivable Sigma (j_tm Gamma (pullback_cylinder_end side W V generator which) (mapT W V))) in Wg_typed.
  rewrite <- CanonicalCylinderPostcomposition.interval_eval_shape in Wg_typed.
  assert (Wg_type : derivable Sigma (j_tm Gamma Wg (mapT W V))) by exact Wg_typed.
  destruct (pullback_arrow_cylinder_typed variance side W E S X p t a b z w l r h Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type a_type b_type z_type w_type l_type r_type comparison)
    as (cylinder_type & _ & endpoints).
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W U _ which registry cylinder_type) as kW_type.
  assert (gen_endpoint_input : derivable Sigma (j_tm Gamma generator (maps (B.inputs W side) V))) by now rewrite endpoint_inputs_shape.
  pose proof (cylinder_post_endpoint_typed Sigma Gamma side W I_ V U generator kV (Iend which)
    W_type I_type V_type U_type gen_endpoint_input kV_type (ends which)) as delta_checked.
  assert (delta_type : derivable Sigma (j_tm Gamma delta (eqm W U kW (thenm W V U Wg kV)))).
  { unfold cylinder_post_endpoint_type in delta_checked.
    rewrite evaluated_post_shape in delta_checked.
    exact delta_checked. }
  pose proof (pullback_square_at_typed Sigma Gamma W U E S X stop e q p t square_at_U
    registry W_type U_type E_type S_type X_type stop_type e_type q_type p_type t_type U_square_type) as chosen_square_type.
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
  pose proof (N.bundled_arrow_square_endpoint_cancellation_typed variance side W E S X p t a b z w h which Sigma Gamma
    registry W_type E_type S_type X_type p_type t_type m_binary_type n_binary_type compat_type norm_square_type) as given_type.
  assert (betaE_checked : derivable Sigma (j_tm Gamma betaE (eqm W E (EPR.F W E S m n side true which) etaE))).
  { change (derivable Sigma (j_tm Gamma betaE (eqm W E (CylinderPostcomposition.eval side W I_ E m (Iend which)) etaE))).
    rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
    rewrite <- chosen_total_map_shape.
    unfold G.m_stop. rewrite choice_shape.
    exact betaE_type. }
  assert (betaS_checked : derivable Sigma (j_tm Gamma betaS (eqm W S (EPR.F W E S m n side false which) etaS))).
  { change (derivable Sigma (j_tm Gamma betaS (eqm W S (CylinderPostcomposition.eval side W I_ S n (Iend which)) etaS))).
    rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
    rewrite <- chosen_base_map_shape.
    unfold G.n_stop. rewrite choice_shape.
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
  assert (given_shape : N.bundled_arrow_square_endpoint_cancellation_type variance side W E S X p t a b z w h which =
    eqq W X left2 right2 given (PullbackEndpointCommutationPasting.given_word W X left2 left_chosen right_chosen right2 left_tail chosen_square right_tail)).
  { unfold N.bundled_arrow_square_endpoint_cancellation_type, BundledLiftSquareEndpointCancellation.normalized_restriction_type,
      N.square, N.N.square_end.
    change (N.agreement variance side W E S X p t a b z w h) with compat.
    change (N.m variance side W E S X p t a b z) with m.
    change (N.n variance side W E S X p t a b w) with n.
    rewrite evaluated_square_shape, chosen_total_shape, chosen_base_shape, chosen_square_shape.
    cbv beta iota zeta delta
      [given R.given_restricted restricted_given_square R.rebase PullbackEndpointCommutationPasting.given_word
       N.left N.left_assoc N.left_post N.left_rho N.left_eval_beta N.right N.right_assoc N.right_post N.right_rho N.right_eval_beta
       left2 right2 R.B R.D eV qV chosen_square left_tail right_tail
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
  pose proof (pullback_endpoint_commutation_paste_typed Sigma Gamma W X left0 left1 left2 left_chosen right_chosen right2 right1 right0
    transportE ordinaryE left_tail chosen_square right_tail ordinaryS transportS given restricted cone_square postE postS
    given_eq ordinary_eq rebase_eq postE_eq postS_eq registry W_type X_type chosen_square_type given_type ordinary_type
    rebase_type postE_type postS_type) as square_eq.
  rewrite commutation_shape in square_eq.
  split; [exact square_eq|].
  unfold pullback_arrow_endpoint_commutation_type in square_eq.
  destruct (endpoints which) as [leg_E leg_S].
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type E_type stop_type e_type) as total_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type U_type S_type stop_type q_type) as base_type.
  pose proof (pullback_cone_readout_comparison_typed E S X p t W stop Sigma Gamma registry
    E_type S_type X_type p_type t_type W_type stop_type) as from_stop_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry from_stop_t)) as stop_eq.
  apply typed_cell_endpoints in stop_eq as [cone_t _].
  change (derivable Sigma (j_tm Gamma (C.pullback_arrow_cylinder_total_endpoint variance side W E S X p t a b z w l r h which)
    (eqm W E (C.onE W E S X p t (C.at_end variance side W E S X p t a b z w l r h which))
      (C.onE W E S X p t (C.selected variance a b which))))) in leg_E.
  change (derivable Sigma (j_tm Gamma (C.pullback_arrow_cylinder_base_endpoint variance side W E S X p t a b z w l r h which)
    (eqm W S (C.onS W E S X p t (C.at_end variance side W E S X p t a b z w l r h which))
      (C.onS W E S X p t (C.selected variance a b which))))) in leg_S.
  unfold C.at_end, C.onE in leg_E.
  unfold C.at_end, C.onS in leg_S.
  pose proof (pullback_cone_projection_agreement_typed E S X p t W etaE etaS chosen_square kW toE toS
    pullback_arrow_endpoint_commutation Sigma Gamma registry E_type S_type X_type p_type t_type W_type total_type base_type
    chosen_square_type kW_type leg_E leg_S square_eq) as comp.
  pose proof (pullback_cone_from_projections_typed E S X p t W etaE etaS chosen_square kW toE toS Sigma Gamma compatible
    registry E_type S_type X_type p_type t_type W_type total_type base_type chosen_square_type kW_type
    leg_E leg_S comp) as from_end_t.
  exact (unary_map_span_typed Sigma Gamma W U endpoint_cone kW stop from_end from_stop
    registry W_type U_type cone_t kW_type stop_type from_end_t from_stop_t).
Qed.
End Lift.
