(* Coordinate square for the pointwise base readout of the actual forward map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastMapNaturalitySyntax LastRelativeMapEquationSyntax LiftCarrierFormation JudgmentPresentations Presupposition ResidualFormation UnaryMapEquations FibrationUnaryWhiskering DirectedArrowEquality FamilyPullbackLiftFields PullbackChiFrame ProductProjectionTyping.
From CaTTExp.Derived Require Import ChiConeStructures ChiCoordinateRouteCongruence ChiLeftCanonicalCoordinate ChiLeftProjectionCoordinates ChiLeftProjectionPosting ChiRightCoordinatePostcomposition ChiLeftConeBaseProjection FibrationCommaTyping PullbackChiInverse ChiRightBaseEndpointNaturality PullbackChiBaseSquares PullbackChiRightFields PullbackChiRoundtripCoordinates.

Import ListNotations.
Module Base := PullbackChiBaseSquares.
Module BaseCoordinates := PullbackChiRoundtripCoordinates.
Local Opaque thenm pull_sg postc pre.

Module Forward.
Section Forward.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Base.U S X t G.
Local Definition q := Base.q S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition u := Base.u v s S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition ell := Base.ell v s S X t G.
Local Definition W := Base.Wl v s S X t G.
Local Definition h := Base.hl v s S X t G.
Local Definition z := Base.zl v s S X t G.
Local Definition args := Base.forward_args v s S X t G.
Local Definition m := nth 2 args (var 0).
Local Definition k := Base.kl v s S X t G.
Local Definition r := nth 0 args (var 0).

Definition pullback_chi_forward_point_base_endpoint first :=
  normalized_right_base_endpoint_naturality v s U S q V u a ell first W h z m k r.

Definition pullback_chi_forward_point_base_endpoint_type first :=
  normalized_right_base_endpoint_naturality_type v s U S q V u a ell first W h z m k r.

Theorem pullback_chi_forward_point_base_endpoint_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_forward_point_base_endpoint first)
    (pullback_chi_forward_point_base_endpoint_type first)).
Proof.
  intros registry St Xt tt family.
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & Vt & ut & atype & ellt).
  destruct (chi_right_structure Σ Γ v s U S q V u a ell registry Ut St qt Vt ut atype ellt)
    as (signed & supplied).
  exact (normalized_right_base_endpoint_naturality_typed v s U S q V u a ell first Σ Γ W h z m k r
    registry Ut St Vt qt atype signed supplied).
Qed.
End Forward.
End Forward.

Section Change.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Base.U S X t G.
Local Definition q := Base.q S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition W (forward : bool) := if forward then Base.Wl v s S X t G else Base.Wr v s S X t G.
Local Definition h (forward : bool) := if forward then Base.hl v s S X t G else Base.hr v s S X t G.
Local Definition z (forward : bool) := if forward then Base.zl v s S X t G else Base.zr v s S X t G.
Local Definition w (forward : bool) := if forward then Base.wl v s S X t G else Base.wr v s S X t G.
Local Definition k (forward : bool) := if forward then Base.kl v s S X t G else Base.kr v s S X t G.
Local Definition leg (forward : bool) :=
  if forward then reflT (arrv v s (W true) S (thenm (W true) U S (thenm (W true) V U (h true) a) q)
    (thenm (W true) U S (z true) q)) (k true)
  else pullback_chi_inverse_arrow_projection v s S X t G false.

Definition pullback_chi_base_change_coordinate forward first :=
  chi_left_cone_base_readback_coordinate v s (W forward) V U S (h forward) a q (z forward)
    (w forward) (k forward) (leg forward) first.

Definition pullback_chi_base_change_coordinate_type forward first :=
  chi_left_cone_base_readback_coordinate_type v s (W forward) V U S (h forward) a q (z forward)
    (w forward) (k forward) (leg forward) first.

Theorem pullback_chi_base_change_typed forward first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (chi_left_cone_base_readback v s (W forward) V U S (h forward) a q (z forward)
    (w forward) (k forward) (leg forward))
    (eqm (W forward) (gen (Base.B v s S X t G) 0)
      (ChiLeftConeProjection.pullback_chi_left_cone_image v s U S V a (Base.fq v s S X t G) q
        (Base.cmp v s S X t G) (W forward) (h forward) (z forward) (w forward))
      (ChiRightBaseCoordinate.right_base_cone v s U S q V a (W forward) (h forward) (z forward) (k forward)))) /\
  derivable Σ (j_tm Γ (pullback_chi_base_change_coordinate forward first)
    (pullback_chi_base_change_coordinate_type forward first)).
Proof.
  intros registry St Xt tt family.
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & Vt & _ & atype & _).
  destruct forward.
  - destruct (lax_comma_generators_typed Σ Γ v s V U a registry Vt Ut atype) as (Wt & ht & zt & wt).
    pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht atype) as hat.
    pose proof (post_lift_cell_typed Σ Γ v s (W true) U S _ (z true) (w true) q
      registry Wt Ut St hat zt wt qt) as kt.
    pose proof (directed_arrow_refl_typed Σ Γ v s (W true) S _ _ (k true) registry kt) as leg_t.
    split.
    + exact (chi_left_cone_base_readback_typed v s (W true) V U S (h true) a q (z true)
        (w true) (k true) (leg true) Σ Γ registry Wt Vt Ut St ht atype qt zt leg_t).
    + exact (chi_left_cone_base_readback_coordinate_typed v s (W true) V U S (h true) a q (z true)
        (w true) (k true) (leg true) first Σ Γ registry Wt Vt Ut St ht atype qt zt leg_t).
  - destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family)
      as (Wt & ht & zt & _).
    pose proof (pullback_chi_inverse_arrow_projection_typed v s S X t G Σ Γ false registry St Xt tt family) as leg_t.
    split.
    + exact (chi_left_cone_base_readback_typed v s (W false) V U S (h false) a q (z false)
        (w false) (k false) (leg false) Σ Γ registry Wt Vt Ut St ht atype qt zt leg_t).
    + exact (chi_left_cone_base_readback_coordinate_typed v s (W false) V U S (h false) a q (z false)
        (w false) (k false) (leg false) first Σ Γ registry Wt Vt Ut St ht atype qt zt leg_t).
Qed.
End Change.

Module Inverse.
Section Point.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := Base.U S X t G.
Local Definition q := Base.q S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition aq := Base.fq v s S X t G.
Local Definition cmp := Base.cmp v s S X t G.
Local Definition W := Base.Wr v s S X t G.
Local Definition h := Base.hr v s S X t G.
Local Definition z := Base.zr v s S X t G.
Local Definition w := Base.wr v s S X t G.
Local Definition L := Base.L v s S X t G.

Local Definition posted_beta (first : bool) :=
  if first then BaseCoordinates.inverse_coordinate v s S X t G true
  else post_chi_coordinate W (gen L 0) U S (Base.inv v s S X t G) (gen L 2) q z
    (BaseCoordinates.inverse_coordinate v s S X t G false).
Local Definition point := Base.inverse_point v s S X t G.
Local Definition leg := Base.left_readback v s S X t G.
Local Definition B := gen (Base.B v s S X t G) 0.
Local Definition C (first : bool) := if first then V else S.
Local Definition pi (first : bool) := gen (Base.B v s S X t G) (if first then 1 else 2).
Local Definition coord (first : bool) D h' z' := if first then h' else thenm D U S z' q.
Local Definition beta (first : bool) := ChiLeftProjectionCoordinates.beta v s U S V a aq q cmp first.
Local Definition args := [w;z;h;W].
Local Definition coordinate_natural (first : bool) :=
  natural_last_map L args (gens L) (lifts L args 4) (C first)
    (ChiLeftProjectionCoordinates.H U S q first).
Local Definition coordinate_comparison (first : bool) :=
  if first then left_canonical_coordinate_comparison v s U V a W h z w
  else Canonical.chi_left_projection_canonical_posting v s U V a S q W h z w.

Definition pullback_chi_inverse_point_base_endpoint first :=
  relative_coordinate_change W (gen L 0) B (C first) (Base.inv v s S X t G) (pi first)
    point leg (coord first W h z) (coord first (gen L 0) (gen L 1) (gen L 2))
    (beta first W h z w) (beta first (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (Base.inverse_first v s S X t G) (coordinate_natural first) (posted_beta first)
    (chi_left_projection_coordinate v s U S V a aq q cmp first W h z w) (coordinate_comparison first).

Definition pullback_chi_inverse_point_base_endpoint_type first :=
  relative_map_equation_naturality_type W (gen L 0) B (C first) (Base.inv v s S X t G) (pi first)
    point leg (coord first W h z) (coord first (gen L 0) (gen L 1) (gen L 2))
    (beta first W h z w) (beta first (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (Base.inverse_first v s S X t G) (posted_beta first).

Theorem pullback_chi_inverse_point_base_endpoint_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_inverse_point_base_endpoint first)
    (pullback_chi_inverse_point_base_endpoint_type first)).
Proof.
  intros registry St Xt tt family.
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & Vt & _ & atype & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut St atype qt) as aqt.
  pose proof (unary_map_refl_typed _ _ V S aq Vt St aqt) as cmpt.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv.
  change (derivable Σ (j_tm Γ (lft L [w;z;h;W] 0) (mapT W (gen L 0)))) in inv.
  apply term_derivation_iff in inv as (premises & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  pose proof (chi_left_projection_coordinate_typed v s U S V a aq q cmp first Σ Γ W h z w
    registry Ut St Vt atype aqt qt cmpt args) as relative.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & _).
  assert (Ct : derivable Σ (j_tm Γ (C first) star)) by (unfold C; destruct first; assumption).
  assert (edge : derivable Σ (j_tm Γ (coordinate_comparison first)
    (eqq W (C first) (thenm W (gen L 0) (C first) (Base.inv v s S X t G)
      (coord first (gen L 0) (gen L 1) (gen L 2))) (coord first W h z)
      (coordinate_natural first) (posted_beta first)))).
  { unfold C, posted_beta, coordinate_comparison, coordinate_natural, coord. destruct first.
    - exact (left_canonical_coordinate_comparison_typed Σ Γ v s U V a W h z w registry Ut Vt atype args).
    - exact (Canonical.chi_left_projection_canonical_posting_typed v s U V a S q W h z w
        Σ Γ registry Ut Vt St atype qt args). }
  exact (relative_coordinate_change_typed W (gen L 0) B (C first) (Base.inv v s S X t G) (pi first)
    point leg (coord first W h z) (coord first (gen L 0) (gen L 1) (gen L 2))
    (beta first W h z w) (beta first (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (Base.inverse_first v s S X t G) (coordinate_natural first) (posted_beta first)
    (chi_left_projection_coordinate v s U S V a aq q cmp first W h z w)
    (coordinate_comparison first) Σ Γ registry Wt Ct relative edge).
Qed.
End Point.
End Inverse.
