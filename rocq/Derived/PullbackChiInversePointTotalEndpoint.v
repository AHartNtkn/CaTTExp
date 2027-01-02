(* Coordinate square for the pointwise base readout of the actual forward map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ResultTypeFormation ContractionReflexivityTyping PullbackChiPrefixProjection DirectedEndpointTransportLaws PullbackFormation LastMapNaturalitySyntax LastRelativeMapEquationSyntax LiftCarrierFormation JudgmentPresentations Presupposition ResidualFormation UnaryMapEquations FibrationUnaryWhiskering DirectedArrowEquality FamilyPullbackLiftFields PullbackChiFrame ProductProjectionTyping.
From CaTTExp.Derived Require Import ChiSourceChange ChiLeftChangeCoordinates PullbackChiLeftProjection ChiConeStructures ChiCoordinateRouteCongruence ChiLeftCanonicalCoordinate ChiLeftProjectionCoordinates ChiLeftProjectionPosting ChiRightCoordinatePostcomposition ChiLeftConeBaseProjection FibrationCommaTyping PullbackChiInverse ChiRightBaseEndpointNaturality PullbackChiBaseSquares PullbackChiRightFields PullbackChiRoundtripCoordinates.

Import ListNotations.
Module Base := PullbackChiBaseSquares.
Module BaseCoordinates := PullbackChiRoundtripCoordinates.
Local Opaque thenm pull_sg postc pre.

From CaTTExp.Derived Require Import PullbackChiInverseLeftProjection PullbackChiRightProjection.
Module Inverse := PullbackChiInverseLeftProjection.
Module Project := PullbackChiRightProjection.
Section Point.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Base.U S X t G.
Local Definition E := Project.E G.
Local Definition q := Project.e S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition aq := Inverse.g v s S X t G.
Local Definition cmp := Inverse.cmp v s S X t G.
Local Definition W := Base.Wr v s S X t G.
Local Definition h := Base.hr v s S X t G.
Local Definition z := Base.zr v s S X t G.
Local Definition w := Base.wr v s S X t G.
Local Definition L := Base.L v s S X t G.

Local Definition posted_beta (first : bool) :=
  if first then BaseCoordinates.inverse_coordinate v s S X t G true
  else post_chi_coordinate W (gen L 0) U E (Base.inv v s S X t G) (gen L 2) q z
    (BaseCoordinates.inverse_coordinate v s S X t G false).
Local Definition point := Inverse.image v s S X t G.
Local Definition leg := Inverse.pi v s S X t G.
Local Definition B := gen (Inverse.M v s S X t G) 0.
Local Definition C (first : bool) := if first then V else E.
Local Definition pi (first : bool) := gen (Inverse.M v s S X t G) (if first then 1 else 2).
Local Definition coord (first : bool) D h' z' := if first then h' else thenm D U E z' q.
Local Definition beta (first : bool) := ChiLeftProjectionCoordinates.beta v s U E V a aq q cmp first.
Local Definition args := [w;z;h;W].
Local Definition coordinate_natural (first : bool) :=
  natural_last_map L args (gens L) (lifts L args 4) (C first)
    (ChiLeftProjectionCoordinates.H U E q first).
Local Definition coordinate_comparison (first : bool) :=
  if first then left_canonical_coordinate_comparison v s U V a W h z w
  else Canonical.chi_left_projection_canonical_posting v s U V a E q W h z w.

Definition pullback_chi_inverse_point_total_endpoint first :=
  relative_coordinate_change W (gen L 0) B (C first) (Base.inv v s S X t G) (pi first)
    point leg (coord first W h z) (coord first (gen L 0) (gen L 1) (gen L 2))
    (beta first W h z w) (beta first (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (Inverse.natural v s S X t G) (coordinate_natural first) (posted_beta first)
    (chi_left_projection_coordinate v s U E V a aq q cmp first W h z w) (coordinate_comparison first).

Definition pullback_chi_inverse_point_total_endpoint_type first :=
  relative_map_equation_naturality_type W (gen L 0) B (C first) (Base.inv v s S X t G) (pi first)
    point leg (coord first W h z) (coord first (gen L 0) (gen L 1) (gen L 2))
    (beta first W h z w) (beta first (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (Inverse.natural v s S X t G) (posted_beta first).

Theorem pullback_chi_inverse_point_total_endpoint_data_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_inverse_point_total_endpoint first)
    (pullback_chi_inverse_point_total_endpoint_type first)) /\
  derivable Σ (j_tm Γ (posted_beta first)
    (eqm W (C first) (thenm W (gen L 0) (C first) (Base.inv v s S X t G)
      (coord first (gen L 0) (gen L 1) (gen L 2))) (coord first W h z))).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & atype & aqt & qt & cmpt).
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv.
  change (derivable Σ (j_tm Γ (lft L [w;z;h;W] 0) (mapT W (gen L 0)))) in inv.
  apply term_derivation_iff in inv as (premises & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  pose proof (chi_left_projection_coordinate_typed v s U E V a aq q cmp first Σ Γ W h z w
    registry Ut Et Vt atype aqt qt cmpt args) as relative.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & _).
  assert (Ct : derivable Σ (j_tm Γ (C first) star)) by (unfold C; destruct first; assumption).
  assert (edge : derivable Σ (j_tm Γ (coordinate_comparison first)
    (eqq W (C first) (thenm W (gen L 0) (C first) (Base.inv v s S X t G)
      (coord first (gen L 0) (gen L 1) (gen L 2))) (coord first W h z)
      (coordinate_natural first) (posted_beta first)))).
  { unfold C, posted_beta, coordinate_comparison, coordinate_natural, coord. destruct first.
    - exact (left_canonical_coordinate_comparison_typed Σ Γ v s U V a W h z w registry Ut Vt atype args).
    - exact (Canonical.chi_left_projection_canonical_posting_typed v s U V a E q W h z w
        Σ Γ registry Ut Vt Et atype qt args). }
  split.
  2: { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry edge)) as formed.
       destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed) as (_ & _ & typed & _).
       exact typed. }
  exact (relative_coordinate_change_typed W (gen L 0) B (C first) (Base.inv v s S X t G) (pi first)
    point leg (coord first W h z) (coord first (gen L 0) (gen L 1) (gen L 2))
    (beta first W h z w) (beta first (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (Inverse.natural v s S X t G) (coordinate_natural first) (posted_beta first)
    (chi_left_projection_coordinate v s U E V a aq q cmp first W h z w)
    (coordinate_comparison first) Σ Γ registry Wt Ct relative edge).
Qed.

Theorem pullback_chi_inverse_point_total_endpoint_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_inverse_point_total_endpoint first)
    (pullback_chi_inverse_point_total_endpoint_type first)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (pullback_chi_inverse_point_total_endpoint_data_typed first Σ Γ registry St Xt tt family)).
Qed.
End Point.

Module Change.
Section Change.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Inverse.W v s S X t G.
Local Definition E := Inverse.E G.
Local Definition V := Inverse.V v s S X t G.
Local Definition U := Inverse.U S X t G.
Local Definition h := Inverse.h v s S X t G.
Local Definition z := Inverse.z v s S X t G.
Local Definition w := Inverse.w v s S X t G.
Local Definition f := Inverse.f v s S X t G.
Local Definition g := Inverse.g v s S X t G.
Local Definition e := Inverse.e S X t G.
Local Definition cmp := Inverse.cmp v s S X t G.
Local Definition a := Inverse.a v s S X t G.
Local Definition aE := Inverse.aE v s S X t G.
Local Definition yE := Inverse.yE v s S X t G.
Local Definition restricted := Inverse.restricted v s S X t G.
Local Definition change_source := Inverse.change_source v s S X t G.
Local Definition keep_target := Inverse.keep_target v s S X t G.
Local Definition raw := Inverse.raw v s S X t G.
Local Definition total := Inverse.total v s S X t G.
Local Definition moved := Inverse.moved v s S X t G.
Local Definition prescribed := Inverse.prescribed v s S X t G.
Local Definition agree := Inverse.agree v s S X t G.

Definition pullback_chi_inverse_left_arrow_coordinate first :=
  chi_left_change_coordinate v s E V g W h yE first moved prescribed agree.
Definition pullback_chi_inverse_left_arrow_coordinate_type first :=
  chi_left_change_coordinate_type v s E V g W h yE first moved prescribed agree.

Theorem pullback_chi_inverse_left_arrow_coordinate_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_inverse_left_arrow_coordinate first)
    (pullback_chi_inverse_left_arrow_coordinate_type first)).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & ft & gt & et & cmp_t).
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Wt & ht & zt & _).
  pose proof (thenm_typed Σ Γ W V U h f Wt Vt Ut ht ft) as a_t.
  pose proof (thenm_typed Σ Γ W U E a e Wt Ut Et a_t et) as aEt.
  pose proof (thenm_typed Σ Γ W U E z e Wt Ut Et zt et) as yEt.
  pose proof (thenm_typed Σ Γ W V E h g Wt Vt Et ht gt) as restricted_t.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h f g e cmp
    registry Wt Vt Ut Et ht ft gt et cmp_t) as change_t.
  pose proof (unary_map_refl_typed Σ Γ W E yE Wt Et yEt) as keep_t.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E restricted aE change_source registry change_t) as source_refl.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E yE yE keep_target registry keep_t) as target_refl.
  pose proof (pullback_chi_inverse_arrow_projection_typed v s S X t G Σ Γ true
    registry St Xt tt family) as leg_eq_t.
  change (derivable Σ (j_tm Γ (Inverse.leg_eq v s S X t G) (eqT (arrv v s W E aE yE) raw total))) in leg_eq_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E aE yE
    raw total _ registry leg_eq_t) as [raw_t total_t].
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W E aE yE restricted yE
    change_source keep_target change_source keep_target raw total _ _ _
    Wt Et aEt yEt restricted_t yEt change_t keep_t change_t keep_t raw_t total_t
    source_refl target_refl leg_eq_t) as agree_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E restricted yE
    moved prescribed agree registry agree_t) as [moved_t prescribed_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry moved_t)) as arrow_type.
  exact (chi_left_change_coordinate_typed v s E V g W h yE first Σ Γ moved prescribed agree
    registry Et Vt gt Wt ht yEt arrow_type moved_t prescribed_t agree_t).
Qed.
End Change.
End Change.
