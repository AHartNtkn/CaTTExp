From Stdlib Require Lia.
From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require FamilyPullbackCommaTyping.
From CaTTExp.Facts Require FamilyPullbackLifts.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Derived Require ChiPullbackSection.
From CaTTExp.Derived Require ChiRestrictionEquation.
From CaTTExp.Derived Require ChiRightRestriction.
From CaTTExp.Derived Require ChiPullbackComparisons.
From CaTTExp.Facts Require PullbackFormation.
From CaTTExp.Derived Require FamilyChiLeftRestriction.
From CaTTExp.Facts Require FibrationUnaryWhiskering.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Facts Require PullbackLiftTotalArrow.
From CaTTExp.Facts Require SelfPullSupportingCoherences.
From CaTTExp.Facts Require SphereBridgeTyping.
From CaTTExp.Facts Require UnaryMapEquations.
From CaTTExp.Derived Require ChiRestrictionCoordinates.
From CaTTExp.Derived Require ChiRightKNormalization.
From CaTTExp.Derived Require ChiSourceChange.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require PullbackCoordinateComparison.

Module FamilyChiRestriction.
(* The original χ pulled back along the right-cone restriction at the comma map. *)
Import Lia.
Import Judgments.
Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation FibrationPremiseTyping Presupposition ResidualFormation ResultTypeFormation.
Import ChiPullbackSection ChiRestrictionEquation ChiRightRestriction.
Import ChiPullbackComparisons.
Import ChiPullbackMapComparison ChiPullbackObjectEquality.
Import ListNotations.

Section Restriction.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).

Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition P := pull_sg E S X p t.
Local Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Local Definition V := comma variance side (gen P 0) S (gen P 2) 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition L := chosen_chi_left variance side X G.
Local Definition R := chosen_chi_right variance side X G.
Local Definition forward := chosen_chi_forward variance side X G.

Definition restricted_family_chi_right :=
  gen (restricted_chi_right variance side E X p T u a ell V h) 0.
Definition family_chi_right_restriction :=
  chi_right_restriction variance side E X p T u a ell V h.

Definition family_chi_restriction_pullback :=
  pull_sg restricted_family_chi_right L R family_chi_right_restriction forward.

Theorem family_chi_restriction_pullback_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  let W := restricted_family_chi_right in
  let lift := family_chi_right_restriction in
  let Q := family_chi_restriction_pullback in
  let c := chosen_chi_pullback_object_equality variance side X G W lift in
  let d := chosen_chi_pullback_map_comparison variance side X G W lift in
  derivable Sigma (j_tm Gamma lift (mapT W R)) /\
  derivable Sigma (j_tm Gamma c (Inv1 (gen Q 0) W)) /\
  derivable Sigma (j_tm Gamma d (Inv2 (gen Q 0) W (gen Q 1) c)).
Proof.
  intros registry X_type S_type t_type family W lift Q c d.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (chi_right_restriction_typed Sigma Gamma variance side E X p T u a ell V h
    registry E_type X_type p_type T_type u_type (part_type 2 ltac:(cbv; lia))
    (part_type 4 ltac:(cbv; lia)) V_type h_type) as lift_type.
  change (derivable Sigma (j_tm Gamma lift (mapT W R))) in lift_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lift_type)) as map_type.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] R) map_type) as (_ & _ & sources).
  pose proof (Forall_inv sources) as W_type.
  split; [exact lift_type|]. split.
  - exact (chosen_chi_pullback_object_equality_typed variance side X G Sigma Gamma W lift
      registry X_type family W_type lift_type).
  - exact (chosen_chi_pullback_map_comparison_typed variance side X G Sigma Gamma W lift
      registry X_type family W_type lift_type).
Qed.
End Restriction.
End FamilyChiRestriction.

Module FamilyChiRestrictionCone.
(* The χ restriction square gives a cone over the original χ. *)
Import Judgments.
Import PullbackFormation ResidualFormation ResultTypeFormation.
Import ChiPullbackSection FamilyChiLeftRestriction.
Import FamilyChiRestriction.
Import ListNotations.

Section RestrictionCone.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Definition left := chosen_chi_left variance side X G.
Local Definition right := chosen_chi_right variance side X G.
Local Definition original_chi := chosen_chi_forward variance side X G.
Local Definition left_cone := restricted_family_chi_left variance side S X t G.
Local Definition right_cone := restricted_family_chi_right variance side S X t G.
Local Definition restrict_left := family_chi_left_restriction variance side S X t G.
Local Definition restrict_right := family_chi_right_restriction variance side S X t G.
Local Definition square := family_chi_restriction_square variance side S X t G.
Local Definition Q := family_chi_restriction_pullback variance side S X t G.

Local Definition restricted_chi := family_restricted_chi variance side S X t G.
Definition family_chi_restriction_cone :=
  into_pull right_cone left right restrict_right original_chi left_cone restricted_chi restrict_left square.
Definition family_chi_restriction_projection :=
  cone_beta Q [square; restrict_left; restricted_chi; left_cone] 1.
Definition family_chi_restriction_second_projection :=
  cone_beta Q [square; restrict_left; restricted_chi; left_cone] 2.

Lemma square_shape :
  eqm (FamilyChiLeftRestriction.W variance side S X t G)
    (gen (FamilyChiLeftRestriction.R variance side X G) 0)
    (FamilyChiLeftRestriction.right_composite variance side S X t G)
    (FamilyChiLeftRestriction.left_composite variance side S X t G) =
  eqm left_cone right (thenm left_cone right_cone right restricted_chi restrict_right)
    (thenm left_cone left right restrict_left original_chi).
Proof.
  unfold FamilyChiLeftRestriction.right_composite, FamilyChiLeftRestriction.left_composite,
    FamilyChiLeftRestriction.R, FamilyChiLeftRestriction.Q, left_cone, right_cone, restricted_chi,
    restrict_right, restrict_left, left, right, original_chi.
  unfold restricted_family_chi_left, restricted_family_chi_right, family_chi_right_restriction,
    family_chi_left_restriction, chosen_chi_left, chosen_chi_right, chosen_chi_forward. reflexivity.
Qed.

Theorem family_chi_restriction_cone_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_cone (mapT left_cone (gen Q 0))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_projection
    (eqm left_cone right_cone
      (thenm left_cone (gen Q 0) right_cone family_chi_restriction_cone (gen Q 1)) restricted_chi)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_second_projection
    (eqm left_cone left
      (thenm left_cone (gen Q 0) left family_chi_restriction_cone (gen Q 2)) restrict_left)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (left_leg & _ & _ & _ & _ & _ & restricted_type & square_type).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (right_leg & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (left_type & right_type & original_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [left_cone] right_cone)
    (Logic.proj2 (term_presupposition _ _ _ _ registry restricted_type))) as (_ & right_cone_type & sources).
  pose proof (Forall_inv sources) as left_cone_type.
  rewrite square_shape in square_type.
  split.
  - exact (into_pull_typed Sigma Gamma right_cone left right restrict_right original_chi left_cone
      restricted_chi restrict_left square registry right_cone_type left_type right_type right_leg original_type
      left_cone_type restricted_type left_leg square_type).
  - split.
    + exact (pull_first_beta_typed Sigma Gamma right_cone left right restrict_right original_chi left_cone
      restricted_chi restrict_left square registry right_cone_type left_type right_type right_leg original_type
      left_cone_type restricted_type left_leg square_type).
    + exact (pull_projection_beta_typed Sigma Gamma right_cone left right restrict_right original_chi left_cone
        restricted_chi restrict_left square false registry right_cone_type left_type right_type right_leg original_type
        left_cone_type restricted_type left_leg square_type).
Qed.
End RestrictionCone.
End FamilyChiRestrictionCone.

Module FamilyChiRestrictionReverse.
(* Read the left cone of the restricted arrow from a point of the pullback. *)
Import Lia.
Import Judgments.
Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping PullbackFormation PullbackLiftTotalArrow ResidualFormation ResultTypeFormation SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations.
Import ChiPullbackSection ChiRestrictionCoordinates ChiRestrictionEquation ChiRightKNormalization ChiSourceChange FamilyChiLeftRestriction FibrationCommaTyping PullbackCoordinateComparison.
Import FamilyChiRestriction.
Import ListNotations.

Section ReverseCone.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Definition E := part_of G 0.
Definition p := part_of G 1.
Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition P := pull_sg E S X p t.
Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Local Definition V := comma variance side (gen P 0) S (gen P 2) 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Definition L := Lsg variance side T E a.
Local Definition R := Rsg variance side E X p T u a ell.
Local Definition H := restricted_chi_right variance side E X p T u a ell V h.
Definition restricted_L := Lsg variance side V E (thenm V T E h a).
Definition L0 := gen L 0.
Local Definition R0 := gen R 0.
Local Definition H0 := gen H 0.
Local Definition χ := chosen_chi_forward variance side X G.
Local Definition restrict_right := family_chi_right_restriction variance side S X t G.
Definition Q := family_chi_restriction_pullback variance side S X t G.
Definition W := gen Q 0.
Local Definition e := gen Q 1.
Definition d := gen Q 2.
Definition t_V := thenm W H0 V e (gen H 1).
Definition t_T := thenm W L0 T d (gen L 1).
Definition z := thenm W L0 E d (gen L 2).

Definition family_chi_coordinate_comparison :=
  pullback_coordinate_comparison W H0 L0 R0 V T restrict_right χ (gen H 1) (gen L 1) h (gen R 1) e d
    (chi_restriction_first_coordinate variance side E X p T u a ell V h)
    (chi_first_coordinate variance side E X p T u a ell) (gen Q 3).

Definition restricted_end := thenm V T E h a.
Definition original_start := thenm W T E t_T a.
Definition restricted_start := thenm W V E t_V restricted_end.
Definition through_T := thenm W T E (thenm W V T t_V h) a.
Definition end_path := term (postc (sphere_map_equation W T (thenm W V T t_V h) t_T
  family_chi_coordinate_comparison) E a).
Definition start_path := unary_map_span W E through_T restricted_start original_start
  (assoc3 W V T E t_V h a) end_path.
Definition original_arrow := pre_lift_cell variance side W L0 E d
  (thenm L0 T E (gen L 1) a) (gen L 2) (gen L 3).
Definition nested_start := thenm W L0 E d (thenm L0 T E (gen L 1) a).
Definition source_path := ChiRightKNormalization.pair_map_comparison W E restricted_start original_start nested_start
  start_path (assoc3 W L0 T E d (gen L 1) a).
Definition restricted_arrow := PullbackLiftTotalArrow.move_lift_leg variance side W E
  nested_start z restricted_start z source_path (reflT (mapT W E) z) original_arrow.
Definition family_chi_restriction_reverse := lft restricted_L [restricted_arrow; z; t_V; W] 0.

Record reverse_input_checks (Sigma : list opaque) (Gamma : list ty) : Prop := {
  original_left_checked : derivable Sigma (j_tm Gamma L0 star);
  original_projection_checked : derivable Sigma (j_tm Gamma d (mapT W L0));
  original_source_checked : derivable Sigma (j_tm Gamma (thenm L0 T E (gen L 1) a) (mapT L0 E));
  original_target_checked : derivable Sigma (j_tm Gamma (gen L 2) (mapT L0 E));
  original_directed_checked : derivable Sigma
    (j_tm Gamma (gen L 3) (arrv variance side L0 E (thenm L0 T E (gen L 1) a) (gen L 2)));
  reverse_source_path_checked : derivable Sigma (j_tm Gamma source_path (eqm W E restricted_start nested_start))
}.

Local Lemma family_chi_restriction_reverse_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_coordinate_comparison (eqm W T (thenm W V T t_V h) t_T)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_reverse
    (mapT W (restricted_family_chi_left variance side S X t G))) /\
  reverse_input_checks Sigma Gamma.
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  pose proof (part_type 2 ltac:(cbv; lia)) as a_type.
  pose proof (part_type 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family) as (L_type & R_type & χ_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (right_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [H0] R0)
    (Logic.proj2 (term_presupposition _ _ _ _ registry right_type))) as (_ & _ & sources).
  pose proof (Forall_inv sources) as H_type.
  pose proof (pull_typed Sigma Gamma H0 L0 R0 restrict_right χ registry H_type L_type R_type right_type χ_type) as W_type.
  change (derivable Sigma (j_tm Gamma W star)) in W_type.
  pose proof (pull_first_projection_typed Sigma Gamma H0 L0 R0 restrict_right χ registry
    H_type L_type R_type right_type χ_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma H0 L0 R0 restrict_right χ registry
    H_type L_type R_type right_type χ_type) as (d_type & square_type).
  cbv zeta in e_type, d_type, square_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & t_L_type & z_L_type & w_L_type).
  destruct (chi_restriction_coordinates_typed variance side E X p T u a ell V h Sigma Gamma registry
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (t_H_type & t_R_type & beta_L & beta_H).
  pose proof (pullback_coordinate_comparison_typed Sigma Gamma W H0 L0 R0 V T restrict_right χ (gen H 1) (gen L 1)
    h (gen R 1) e d _ _ _ registry W_type H_type L_type R_type V_type T_type right_type χ_type t_H_type t_L_type
    h_type t_R_type e_type d_type beta_H beta_L square_type) as coordinates.
  split; [exact coordinates|].
  pose proof (thenm_typed Sigma Gamma W H0 V e (gen H 1) W_type H_type V_type e_type t_H_type) as t_V_type.
  pose proof (thenm_typed Sigma Gamma W L0 T d (gen L 1) W_type L_type T_type d_type t_L_type) as t_T_type.
  pose proof (thenm_typed Sigma Gamma W L0 E d (gen L 2) W_type L_type E_type d_type z_L_type) as z_type.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as restricted_end_type.
  pose proof (thenm_typed Sigma Gamma W V T t_V h W_type V_type T_type t_V_type h_type) as flat_coordinate_type.
  pose proof (thenm_typed Sigma Gamma W T E (thenm W V T t_V h) a W_type T_type E_type flat_coordinate_type a_type) as through_type.
  pose proof (thenm_typed Sigma Gamma W T E t_T a W_type T_type E_type t_T_type a_type) as original_start_type.
  pose proof (thenm_typed Sigma Gamma W V E t_V restricted_end W_type V_type E_type t_V_type restricted_end_type) as restricted_start_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E (thenm W V T t_V h) t_T family_chi_coordinate_comparison a
    registry W_type T_type E_type flat_coordinate_type t_T_type coordinates a_type) as posted.
  pose proof (assoc3_typed Sigma Gamma W V T E t_V h a W_type V_type T_type E_type t_V_type h_type a_type) as assoc_path.
  pose proof (unary_map_span_typed Sigma Gamma W E through_T restricted_start original_start
    (assoc3 W V T E t_V h a) end_path registry W_type E_type through_type restricted_start_type original_start_type assoc_path posted) as start.
  pose proof (thenm_typed Sigma Gamma L0 T E (gen L 1) a L_type T_type E_type t_L_type a_type) as source_L_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W L0 E d (thenm L0 T E (gen L 1) a) (gen L 2) (gen L 3)
    registry W_type L_type E_type d_type source_L_type z_L_type w_L_type) as original.
  set (nested := thenm W L0 E d (thenm L0 T E (gen L 1) a)).
  pose proof (thenm_typed Sigma Gamma W L0 E d (thenm L0 T E (gen L 1) a) W_type L_type E_type
    d_type source_L_type) as nested_type.
  pose proof (assoc3_typed Sigma Gamma W L0 T E d (gen L 1) a W_type L_type T_type E_type d_type t_L_type a_type) as old_assoc.
  pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma W E restricted_start original_start nested
    start_path (assoc3 W L0 T E d (gen L 1) a) W_type E_type restricted_start_type original_start_type nested_type start old_assoc) as transport.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E nested z restricted_start z
    _ (reflT (mapT W E) z) original_arrow W_type E_type nested_type z_type restricted_start_type z_type transport
    (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) original) as moved.
  split.
  - exact (chi_into_left_typed Sigma Gamma variance side E V restricted_end W t_V z
      _ registry E_type V_type restricted_end_type W_type t_V_type z_type moved).
  - constructor; assumption.
Qed.

Theorem family_chi_restriction_reverse_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_coordinate_comparison (eqm W T (thenm W V T t_V h) t_T)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_reverse
    (mapT W (restricted_family_chi_left variance side S X t G))).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_restriction_reverse_fields_typed Sigma Gamma registry X_type S_type t_type family)
    as (coordinate & reverse_map & _).
  exact (conj coordinate reverse_map).
Qed.

Theorem family_chi_restriction_reverse_input_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  reverse_input_checks Sigma Gamma.
Proof.
  intros registry X_type S_type t_type family.
  exact (Logic.proj2 (Logic.proj2
    (family_chi_restriction_reverse_fields_typed Sigma Gamma registry X_type S_type t_type family))).
Qed.
End ReverseCone.
End FamilyChiRestrictionReverse.
