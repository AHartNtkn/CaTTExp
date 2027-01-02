(* Read the forward cone comparison at the directed base arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  DirectedArrowPrecomposition DirectedPostcompositionPair FibrationSubstitution FibrationUnaryWhiskering
  LaxCommaProjectionTransport PullbackLiftBaseEquation ReflexivityEquality PullbackRebasedArrowProjection PullbackFormation PullbackChiPrefixProjection ProductProjectionTyping UnaryWhiskeringEquations LiftCarrierFormation Presupposition PullbackChiFrame ResidualFormation ResultTypeFormation TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRightBasePathArrowReadout ChiRightBaseArrowPath ChiRightBaseArrowChangeProjection ChiSourceChange ChiRightBasePathCoordinates RelativeMapPathEquations ChiRightBaseEndpointNaturality ChiRightCarrierBaseProjection ChiRightBaseCoordinate PullbackChiForwardSquare ChiConeAction ChiConeStructures ChiRightCarrierProjections ChiRightConeLiftEquality
  ChiRightRestrictionPoint FamilyChiLeftRestriction PullbackChiForwardArrowComparison PullbackChiLeftProjection
  PullbackChiRightProjection RebasedSquareDirectedPairDistribution FibrationCommaTyping
  DirectedPairDoublePosting.
From CaTTExp.Derived Require ChiRightProjectionFrame DirectedPairPostEndpointRebase ChiLeftConeProjection ChiRestrictionEquation
  ChiRightConeRebase ChiRightEquationTransport.
Import ChiRightConeCarrierComparison ListNotations.
Local Opaque thenm pull_sg precompose_directed_transport Lsg Rsg comma
  post_lift_cell pre_lift_cell postc pre glue.
Section Square.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiFrame.V v s S X t G.
Local Definition u := PullbackChiRightProjection.uE v s S X t G.
Local Definition a := PullbackChiRightProjection.aE v s S X t G.
Local Definition ell := PullbackChiRightProjection.ellE v s S X t G.
Local Definition W := PullbackChiForwardArrowComparison.W v s S X t G.
Local Definition h := PullbackChiForwardArrowComparison.h v s S X t G.
Local Definition z := PullbackChiForwardArrowComparison.z v s S X t G.
Local Definition zE := PullbackChiForwardArrowComparison.zE v s S X t G.
Local Definition suffix := PullbackChiForwardArrowComparison.suffix v s S X t G.
Local Definition R := pulled_chi_right v s S X t G.
Local Definition LE := pulled_chi_restricted_left v s S X t G.
Local Definition RE := pulled_chi_restricted_right v s S X t G.
Local Definition projected := thenm W (gen R 0) (gen RE 0)
  (pulled_chi_forward v s S X t G) (pullback_chi_right_projection v s S X t G).
Local Definition restricted := thenm W (gen LE 0) (gen RE 0)
  (pullback_chi_left_projection v s S X t G) (family_restricted_chi v s S X t G).

Local Definition ml := PullbackChiRightProjection.ml v s S X t G.
Local Definition kl := PullbackChiRightProjection.kl v s S X t G.
Local Definition rl := PullbackChiRightProjection.rl v s S X t G.
Local Definition m := pullback_chi_projected_cone_arrow v s S X t G W h z ml.
Local Definition k := pullback_chi_projected_cone_base v s S X t G W h z kl.
Local Definition r := pullback_chi_projected_cone_equation v s S X t G W h z ml kl rl.
Local Definition m' := nth 2 (chi_cone_arguments v s E X p V u a ell W h zE suffix) (var 0).
Local Definition k' := nth 1 (chi_cone_arguments v s E X p V u a ell W h zE suffix) (var 0).
Local Definition r' := nth 0 (chi_cone_arguments v s E X p V u a ell W h zE suffix) (var 0).
Local Definition mp := pullback_chi_forward_total_arrow_comparison v s S X t G.
Local Definition kp := pullback_chi_forward_base_arrow_comparison v s S X t G.
Local Definition r_rebased := right_cone_rebase v s E X p V u a ell W h zE m m' k k' r mp kp.
Local Definition left := pullback_chi_project_cone v s S X t G W h z ml kl rl.
Local Definition right := chi_cone_lift v s E X p V u a ell W h zE suffix.
Local Definition first := pullback_chi_forward_right_readback v s S X t G.
Local Definition last := pullback_chi_forward_left_readback v s S X t G.


Local Definition rp := pullback_chi_forward_top_comparison v s S X t G.
Definition pullback_chi_forward_carrier_base_path :=
  right_cone_carrier_base_path v s E X p V u a ell W h zE m k r m' k' mp kp.

Definition pullback_chi_forward_carrier_base_projection :=
  right_cone_carrier_base_projection v s E X p V u a ell W h zE m k r m' k' r' mp kp rp.

Local Definition B := gen (Lsg v s V X (thenm V E X a p)) 0.
Local Definition base_point k := right_base_cone v s E X p V a W h zE k.
Definition pullback_chi_forward_carrier_base_coordinate first :=
  right_cone_base_path_coordinate v s first E X p V u a ell W h zE m k r m' k' mp kp.
Definition pullback_chi_forward_carrier_base_coordinate_type (first : bool) :=
  map_path_projection_type W B (if first then V else X)
    (gen (Lsg v s V X (thenm V E X a p)) (if first then 1 else 2))
    (base_point k) (base_point k') (if first then h else thenm W E X zE p)
    (ChiRightBaseEndpointNaturality.beta v s E X p V a first W h zE k)
    (ChiRightBaseEndpointNaturality.beta v s E X p V a first W h zE k')
    pullback_chi_forward_carrier_base_path.

Definition pullback_chi_forward_carrier_base_arrow_readout :=
  right_cone_base_path_arrow_readout v s E X p V u a ell W h zE m k r m' k' mp kp.

Definition pullback_chi_forward_carrier_base_arrow_readout_type :=
  let L := Lsg v s V X (thenm V E X a p) in
  eqq W (gen L 0) (right_base_cone v s E X p V a W h zE k)
    (right_base_cone v s E X p V a W h zE k')
    (right_cone_rebase_base_path v s E X p V u a ell W h zE m k r m' k' mp kp)
    (chi_left_change v s X V (thenm V E X a p) W h (thenm W E X zE p)
      (right_base_arrow v s E X p V a W h zE k)
      (right_base_arrow v s E X p V a W h zE k')
      (right_base_arrow_path v s W E X V p a h zE k k' kp)).

Local Lemma forward_base_projection_data_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_carrier_base_projection
    (right_cone_carrier_base_projection_type v s E X p V u a ell W h zE m k r m' k' r' mp kp rp)) /\
  derivable Σ (j_tm Γ
    (right_cone_carrier_comparison v s E X p V u a ell W h zE m k r m' k' r' mp kp rp)
    (eqm W (gen RE 0) left right)) /\
  derivable Σ (j_tm Γ pullback_chi_forward_carrier_base_arrow_readout
    pullback_chi_forward_carrier_base_arrow_readout_type) /\
  forall first, derivable Σ (j_tm Γ (pullback_chi_forward_carrier_base_coordinate first)
    (pullback_chi_forward_carrier_base_coordinate_type first)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_top_comparison_typed v s S X t G Σ Γ registry St Xt tt family) as rp_t.
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & ut & atype & ellt & _).
  pose proof (pullback_chi_forward_right_readback_typed v s S X t G Σ Γ registry St Xt tt family) as first_t.
  pose proof (pullback_chi_forward_left_readback_typed v s S X t G Σ Γ registry St Xt tt family) as last_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as left_eq.
  apply typed_cell_endpoints in left_eq as [projected_t left_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_t)) as right_eq.
  apply typed_cell_endpoints in right_eq as [restricted_t right_t].
  pose proof left_t as lrows. pose proof right_t as rrows.
  change (derivable Σ (j_tm Γ (lft RE [r;k;m;zE;h;W] 0) (mapT W (gen RE 0)))) in lrows.
  change (derivable Σ (j_tm Γ (lft RE [r';k';m';zE;h;W] 0) (mapT W (gen RE 0)))) in rrows.
  apply term_derivation_iff in lrows as (pls & lr & lps).
  apply term_derivation_iff in rrows as (prs & rr & rps).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ lr lps) as (_ & _ & _ & largs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rr rps) as (_ & _ & _ & rargs).
  destruct (read_right_cone Σ Γ v s E X p V u a ell W h zE m k r largs) as (lbase & kt & rt).
  destruct (read_right_cone Σ Γ v s E X p V u a ell W h zE m' k' r' rargs) as (rbase & k't & _).
  destruct (pullback_chi_forward_total_arrow_comparison_typed v s S X t G Σ Γ registry St Xt tt family)
    as [mpt kpt].
  fold mp in mpt. fold kp in kpt.
  rewrite PullbackChiForwardSquare.carrier_total_arrow_type_exact in mpt.
  rewrite PullbackChiForwardSquare.carrier_base_arrow_type_exact in kpt.
  pose proof (right_cone_carrier_base_projection_typed
    v s E X p V u a ell W h zE m k r m' k' r' mp kp rp Σ Γ
    registry Et Xt pt Vt ut atype ellt lbase kt rt rbase k't mpt kpt rp_t) as projected_path.
  pose proof (right_cone_carrier_comparison_typed
    v s E X p V u a ell W h zE m k r m' k' r' mp kp rp Σ Γ
    registry Et Xt pt Vt ut atype ellt lbase kt rt rbase k't mpt kpt rp_t) as carrier_path.
  split; [exact projected_path|]. split; [exact carrier_path|].
  destruct (right_cone_carrier_parts_typed v s E X p V u a ell W h zE m k r m' k' r' mp kp rp Σ Γ
    registry Et Xt pt Vt ut atype ellt lbase kt rt rbase k't mpt kpt rp_t)
    as (_ & _ & _ & _ & _ & _ & _ & _ & inputs & _).
  split.
  { exact (right_cone_base_path_arrow_readout_typed Σ Γ v s E X p V u a ell W h zE m k r m' k' mp kp registry inputs). }
  intro first.
  exact (right_cone_base_path_coordinate_typed Σ Γ v s first E X p V u a ell W h zE m k r m' k' mp kp
    registry inputs).
Qed.

Theorem pullback_chi_forward_carrier_base_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_carrier_base_projection
    (right_cone_carrier_base_projection_type v s E X p V u a ell W h zE m k r m' k' r' mp kp rp)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (forward_base_projection_data_typed Σ Γ registry St Xt tt family)).
Qed.

Theorem forward_middle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ
    (right_cone_carrier_comparison v s E X p V u a ell W h zE m k r m' k' r' mp kp rp)
    (eqm W (gen RE 0) left right)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (forward_base_projection_data_typed Σ Γ registry St Xt tt family))).
Qed.
Theorem pullback_chi_forward_carrier_base_coordinate_typed Σ Γ first :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_forward_carrier_base_coordinate first)
    (pullback_chi_forward_carrier_base_coordinate_type first)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (forward_base_projection_data_typed Σ Γ registry St Xt tt family))) first).
Qed.
Theorem pullback_chi_forward_carrier_base_arrow_readout_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_carrier_base_arrow_readout
    pullback_chi_forward_carrier_base_arrow_readout_type).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (forward_base_projection_data_typed Σ Γ registry St Xt tt family)))).
Qed.
End Square.
