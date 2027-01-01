(* Project the complete reverse image path and compute its middle pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation
  FibrationPremiseTyping ProductProjectionTyping PullbackConeCenterComputation PullbackConeComparison PullbackEndpointProjectionPasting
  PullbackFormation ResidualFormation ResultTypeFormation SelfPullSupportingCoherences UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse ChiConeStructures ChiPostMapTriple ChiProjectedPullbackReturn ChiRestrictionCoordinates
  ChiReverseImagePasting FamilyChiRestriction FamilyChiRestrictionCone FamilyChiReverseRightPaths FamilyChiReverseSecondProjection
  FamilyChiTriangleArrow FamilyChiTriangleCoordinates FibrationCommaTyping ChiPullbackSection.
Import ListNotations.
Module Paths := FamilyChiReverseRightPaths.

Section Image.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation ell := (part_of G 4).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation u := (FamilyChiTriangleCoordinates.u variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation L := (gen (FamilyChiTriangleCoordinates.L variance side X G) 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation H0 := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 0).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation q := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 1).
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.L variance side X G) 1).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation chi := (chosen_chi_forward variance side X G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation image_left := (Paths.left_image variance side S X t G).
Local Abbreviation image_right := (Paths.right_image variance side S X t G).
Local Abbreviation start := (Paths.image_composite variance side S X t G).
Local Abbreviation right := (Paths.image_through_d variance side S X t G).
Local Abbreviation original := (family_chi_reverse_right_image_path variance side S X t G).
Local Definition first_corner := thenm A A R m image_left.
Local Definition second_corner := thenm A A R m image_right.
Local Abbreviation pi := (gen (Rsg variance side E X p T u a ell) 1).
Local Definition x := assoc3 A A H0 R m e r.
Local Definition y := wh A A R m image_left image_right (gen Q 3).
Local Definition z := assoc3 A A L R m d chi.
Local Definition second := PullbackEndpointProjectionPasting.post_path A L R chi (thenm A A L m d) d beta_d.
Local Definition inverse := reverse_map_equality A R image_left image_right (gen Q 3).
Local Definition middle := three (mH A R) start first_corner second_corner right x y z.
Local Definition regrouped :=
  chi_reverse_image_regrouped A R start first_corner second_corner right image_right image_left x y z second inverse.
Local Definition post x y e := PullbackEndpointProjectionPasting.post_path A R T pi x y e.
Local Definition image x := thenm A R T x pi.
Local Definition distributed :=
  chi_post_map_triple_path false A R T pi start right image_right image_left middle second inverse.
Local Definition regroup :=
  chi_reverse_image_pasting A R start first_corner second_corner right image_right image_left x y z second inverse.
Local Definition beta_q := chi_restriction_first_coordinate variance side E X p T u a ell V h.
Local Definition beta_l := chi_first_coordinate variance side E X p T u a ell.

Local Definition distributed_image_type :=
  eqq A T (image start) (image image_left) (post start image_left original) distributed.
Local Definition distributed_comparison :=
  PullbackConeComparison.square_chain A T (image start) (image image_left)
    (post start image_left original) (post start image_left regrouped) distributed
    (PullbackConeCenterComputation.post_equation A R T pi start image_left original regrouped regroup)
    (chi_post_map_triple true false A R T pi start right image_right image_left middle second inverse).

Local Definition square_comparison :=
  chi_projected_pullback_return_comparison A A H0 L R V T m e d r chi q j h pi beta_q beta_l (gen Q 3).
Local Definition distributed_square :=
  chi_post_map_triple_path true A R T pi start first_corner second_corner right x y z.
Local Definition distribute_square :=
  chi_post_map_triple true true A R T pi start first_corner second_corner right x y z.

Local Definition canonical_square :=
  chi_projected_pullback_return A A H0 L R V T m e d r chi q j h pi beta_q beta_l (gen Q 3).
Definition family_chi_reverse_image_coordinate_square :=
  PullbackConeComparison.square_chain A T (image start) (image right)
    (post start right middle) distributed_square canonical_square distribute_square square_comparison.
Definition family_chi_reverse_image_coordinate_square_type :=
  eqq A T (image start) (image right) (post start right middle) canonical_square.
Local Definition canonical_route :=
  chain_three_maps A T (image start) (image right) (image image_right) (image image_left)
    canonical_square (post right image_right second) (post image_right image_left inverse).
Definition family_chi_reverse_projected_image_type :=
  eqq A T (image start) (image image_left) (post start image_left original) canonical_route.
Definition family_chi_reverse_projected_image :=
  PullbackConeComparison.square_chain A T (image start) (image image_left)
    (post start image_left original) distributed canonical_route distributed_comparison
    (chi_reverse_image_change_first A T (image start) (image right) (image image_right) (image image_left)
      (post start right middle) canonical_square (post right image_right second) (post image_right image_left inverse)
      family_chi_reverse_image_coordinate_square).

Local Lemma distributed_and_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma distributed_comparison distributed_image_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_image_coordinate_square family_chi_reverse_image_coordinate_square_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 1 ltac:(cbv; repeat constructor)) as p_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  pose proof (field 4 ltac:(cbv; repeat constructor)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & _ & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (map_formed & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] H0) map_formed) as (_ & H_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (r_type & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & _).
  pose proof (pull_first_projection_typed Sigma Gamma H0 L R r chi registry H_type L_type R_type r_type chi_type)
    as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma H0 L R r chi registry H_type L_type R_type r_type chi_type)
    as (d_type & sq_type).
  cbv zeta in e_type, d_type, sq_type.
  destruct (chi_restriction_coordinates_typed variance side E X p T u a ell V h Sigma Gamma registry
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (q_type & pi_type & beta_l_type & beta_q_type).
  pose proof (thenm_typed Sigma Gamma A W A b f A_type W_type A_type b_type f_type) as m_type.
  destruct (family_chi_reverse_right_paths_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & old).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R start first_corner image_right image_left
    x _ inverse old) as (start_type & first_corner_type & right_image_type & left_image_type & x_type & subpath & inv_type).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R first_corner second_corner right image_right
    y _ second subpath) as (_ & second_corner_type & right_type & _ & y_type & _ & second_type).
  pose proof (assoc3_typed Sigma Gamma A A L R m d chi A_type A_type L_type R_type m_type d_type chi_type) as z_type.
  pose proof (chi_reverse_image_pasting_typed Sigma Gamma A R start first_corner second_corner right image_right
    image_left x y z second inverse A_type R_type start_type first_corner_type second_corner_type right_type
    right_image_type left_image_type x_type y_type z_type second_type inv_type) as paste.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry paste)) as paste_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paste_formed) as (_ & _ & grouped_type & _).
  pose proof (PullbackConeCenterComputation.post_equation_typed Sigma Gamma A R T pi start image_left original regrouped
    regroup A_type R_type T_type pi_type start_type left_image_type old grouped_type paste) as posted.
  pose proof (chi_post_map_triple_typed Sigma Gamma true false A R T pi start right image_right image_left
    middle second inverse A_type R_type T_type pi_type grouped_type) as expanded.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted)) as posted_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posted_formed) as (paths & post_old & post_regrouped & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paths) as (_ & image_start & image_finish & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry expanded)) as expanded_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ expanded_formed) as (_ & _ & distributed_type & _).
  split.
  - unfold distributed_comparison, distributed_image_type.
    eapply PullbackConeComparison.square_chain_typed; eassumption.
  - destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
      as (_ & j_type & _ & _).
    pose proof (chi_projected_pullback_return_comparison_typed Sigma Gamma A A H0 L R V T m e d r chi q j h pi
      beta_q beta_l (gen Q 3) registry A_type A_type H_type L_type R_type V_type T_type m_type
      e_type d_type r_type chi_type q_type j_type h_type pi_type beta_q_type beta_l_type sq_type) as compared.
    destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R start right image_right image_left middle second inverse
      grouped_type) as (_ & _ & _ & _ & middle_type & _ & _).
    pose proof (chi_post_map_triple_typed Sigma Gamma true true A R T pi start first_corner second_corner right x y z
      A_type R_type T_type pi_type middle_type) as distributed_middle.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry distributed_middle)) as distributed_formed.
    destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ distributed_formed)
      as (square_paths & posted_square & distributed_square_type & _).
    destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ square_paths) as (_ & image_start' & image_right_type & _).
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compared_formed.
    destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & canonical_square_type & _).
    exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T (image start) (image right)
      (post start right middle) distributed_square canonical_square distribute_square square_comparison
      A_type T_type image_start' image_right_type posted_square distributed_square_type canonical_square_type
      distributed_middle compared).
Qed.
Theorem family_chi_reverse_projected_image_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_projected_image family_chi_reverse_projected_image_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (distributed_and_square_typed Sigma Gamma registry X_type S_type t_type family)
    as (expanded & square).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry expanded)) as expanded_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ expanded_formed) as (paths & orig_type & dist_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paths) as (map_formed & image_start & image_finish & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & carriers).
  pose proof (Forall_inv carriers) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry square)) as square_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ square_formed) as (_ & _ & canonical_square_type & _).
  pose proof (chi_reverse_image_change_first_typed Sigma Gamma A T (image start) (image right)
    (image image_right) (image image_left) (post start right middle) canonical_square
    (post right image_right second) (post image_right image_left inverse)
    family_chi_reverse_image_coordinate_square A_type T_type dist_type canonical_square_type square) as replaced.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry replaced)) as replaced_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ replaced_formed) as (_ & _ & canonical_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T (image start) (image image_left)
    (post start image_left original) distributed canonical_route distributed_comparison _
    A_type T_type image_start image_finish orig_type dist_type canonical_type expanded replaced).
Qed.
End Image.
