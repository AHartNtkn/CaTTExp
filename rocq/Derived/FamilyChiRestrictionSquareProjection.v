(* Project the ordinary χ pullback square comparison to the original comma object. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition FamilyPullbackCommaTyping FamilyPullbackLifts
  FibrationCommaFormation FibrationPremiseTyping FibrationUnaryWhiskering LiftArrowTransformEquations LiftCarrierFormation JudgmentPresentations PullbackSquarePastingLaws PullbackConeCenterComputation PullbackSquareProjectionCompatibility
  ProductProjectionTyping PullbackConeComparison PullbackEndpointProjectionPasting PullbackFormation PullbackSquareProjectionRestriction
  ResidualFormation ResultTypeFormation SphereBridgeTyping SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiCoordinateEdgePasting ChiCoordinateTriangleReturn ChiForwardCoordinateReturn ChiRightEndpointReturn ChiRightKNormalization ChiLeftCoordinates ChiPostMapPasting ChiPostMapTriple ChiProjectedPullbackReturn ChiPullbackSection ChiRestrictionCoordinates ChiRestrictionEquation FamilyChiLeftRestriction FibrationCommaTyping.
From CaTTExp.Derived Require Import FamilyChiRestrictionCones.
Import FamilyChiRestriction FamilyChiRestrictionCone FamilyChiRestrictionReverse.
From CaTTExp.Facts Require Import UnaryArrowTransport.
Import ListNotations.

Section Project.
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
Local Definition H := restricted_family_chi_right variance side S X t G.
Local Definition W := restricted_family_chi_left variance side S X t G.
Local Definition old_chi := chosen_chi_forward variance side X G.
Local Definition right_restriction := family_chi_right_restriction variance side S X t G.
Local Definition new_chi := family_restricted_chi variance side S X t G.
Local Definition left_restriction := family_chi_left_restriction variance side S X t G.
Local Definition given := family_chi_restriction_square variance side S X t G.
Local Definition pi := gen (Rsg variance side E X p T u a ell) 1.
Local Definition Q := family_chi_restriction_pullback variance side S X t G.
Local Definition A := gen Q 0.
Local Definition forward := family_chi_restriction_cone variance side S X t G.
Local Definition first := thenm W A H forward (gen Q 1).
Local Definition second := thenm W A L forward (gen Q 2).
Local Definition source := thenm W H R first right_restriction.
Local Definition target := thenm W L R left_restriction old_chi.
Local Definition via_right := thenm W H R new_chi right_restriction.
Local Definition via_left := thenm W L R second old_chi.
Local Definition nested_right := thenm W A R forward (thenm A H R (gen Q 1) right_restriction).
Local Definition nested_left := thenm W A R forward (thenm A L R (gen Q 2) old_chi).
Local Definition beta_first := family_chi_restriction_projection variance side S X t G.
Local Definition beta_second := family_chi_restriction_second_projection variance side S X t G.
Local Definition posted_first := PullbackEndpointProjectionPasting.post_path W H R right_restriction first new_chi beta_first.
Local Definition posted_second := PullbackEndpointProjectionPasting.post_path W L R old_chi second left_restriction beta_second.
Local Definition carried_square := wh W A R forward
  (thenm A H R (gen Q 1) right_restriction) (thenm A L R (gen Q 2) old_chi) (gen Q 3).
Local Definition square_on_projections := three (mH W R) source nested_right nested_left via_left
  (assoc3 W A H R forward (gen Q 1) right_restriction) carried_square
  (assoc3 W A L R forward (gen Q 2) old_chi).
Local Definition left_route := cylinder_endpoint_chain W R source via_right target posted_first given.
Local Definition right_route := cylinder_endpoint_chain W R source via_left target square_on_projections posted_second.
Local Definition ordinary :=
  pullback_square_projection_compatibility H L R right_restriction old_chi W new_chi left_restriction given.

Definition family_chi_restriction_projected_square :=
  PullbackConeCenterComputation.post_equation W R T pi source target left_route right_route ordinary.
Definition family_chi_restriction_projected_square_type :=
  PullbackConeCenterComputation.post_equation_type W R T pi source target left_route right_route.

Local Definition project m := thenm W R T m pi.
Local Definition post a b e := PullbackEndpointProjectionPasting.post_path W R T pi a b e.
Local Definition distributed_left := cylinder_endpoint_chain W T (project source) (project via_right) (project target)
  (post source via_right posted_first) (post via_right target given).
Local Definition distributed_right := cylinder_endpoint_chain W T (project source) (project via_left) (project target)
  (post source via_left square_on_projections) (post via_left target posted_second).
Local Definition project_left := chi_post_map_paste false W R T pi source via_right target posted_first given.
Local Definition project_right := chi_post_map_paste true W R T pi source via_left target square_on_projections posted_second.
Local Definition join := PullbackConeComparison.square_chain W T (project source) (project target).

Definition family_chi_restriction_distributed_square :=
  join distributed_left (post source target right_route) distributed_right
    (join distributed_left (post source target left_route) (post source target right_route)
      project_left family_chi_restriction_projected_square) project_right.
Definition family_chi_restriction_distributed_square_type :=
  eqq W T (project source) (project target) distributed_left distributed_right.

Local Definition right_point := FamilyChiLeftRestriction.right_point variance side S X t G.
Local Definition left_point := FamilyChiLeftRestriction.left_point variance side S X t G.
Local Definition right_naturality := FamilyChiLeftRestriction.right_naturality variance side S X t G.
Local Definition carrier_change := family_chi_restriction_carrier variance side S X t G.
Local Definition left_naturality :=
  reverse_map_equality W R target left_point (family_chi_left_composite variance side S X t G).
Local Definition assoc_right := assoc3 W A H R forward (gen Q 1) right_restriction.
Local Definition assoc_left := assoc3 W A L R forward (gen Q 2) old_chi.

Definition family_chi_supplied_square_posted_edges :=
  chi_post_map_triple true false W R T pi via_right right_point left_point target
    right_naturality carrier_change left_naturality.
Definition family_chi_supplied_square_posted_edges_type :=
  chi_post_map_triple_type true false W R T pi via_right right_point left_point target
    right_naturality carrier_change left_naturality.
Definition family_chi_ordinary_square_posted_edges :=
  chi_post_map_triple true true W R T pi source nested_right nested_left via_left
    assoc_right carried_square assoc_left.
Definition family_chi_ordinary_square_posted_edges_type :=
  chi_post_map_triple_type true true W R T pi source nested_right nested_left via_left
    assoc_right carried_square assoc_left.

Local Definition supplied_projected_edges :=
  chi_post_map_triple_path false W R T pi via_right right_point left_point target
    right_naturality carrier_change left_naturality.
Local Definition ordinary_projected_edges :=
  chi_post_map_triple_path true W R T pi source nested_right nested_left via_left
    assoc_right carried_square assoc_left.
Local Definition post_first := post source via_right posted_first.
Local Definition post_second := post via_left target posted_second.
Local Definition fully_projected_left :=
  cylinder_endpoint_chain W T (project source) (project via_right) (project target) post_first supplied_projected_edges.
Local Definition fully_projected_right :=
  cylinder_endpoint_chain W T (project source) (project via_left) (project target) ordinary_projected_edges post_second.
Local Definition left_edges_return :=
  chi_post_map_triple false false W R T pi via_right right_point left_point target
    right_naturality carrier_change left_naturality.
Local Definition fix_first := reflT (eqm W T (project source) (project via_right)) post_first.
Local Definition fix_second := reflT (eqm W T (project via_left) (project target)) post_second.
Local Definition unfold_left := chi_map_paste_congruence W T (project source) (project via_right) (project target)
  post_first post_first supplied_projected_edges (post via_right target given) fix_first left_edges_return.
Local Definition unfold_right := chi_map_paste_congruence W T (project source) (project via_left) (project target)
  (post source via_left square_on_projections) ordinary_projected_edges post_second post_second
  family_chi_ordinary_square_posted_edges fix_second.

Definition family_chi_restriction_normalized_square :=
  join fully_projected_left distributed_right fully_projected_right
    (join fully_projected_left distributed_left distributed_right unfold_left family_chi_restriction_distributed_square)
    unfold_right.
Definition family_chi_restriction_normalized_square_type :=
  eqq W T (project source) (project target) fully_projected_left fully_projected_right.

Local Definition supplied_coordinate_bridge := family_chi_supplied_coordinate_bridge variance side S X t G.
Local Definition coordinate_left :=
  cylinder_endpoint_chain W T (project source) (project via_right) (project target) post_first supplied_coordinate_bridge.
Local Definition compare_coordinate_left :=
  chi_map_paste_congruence W T (project source) (project via_right) (project target)
    post_first post_first supplied_coordinate_bridge supplied_projected_edges fix_first
    (family_chi_supplied_coordinate_bridge_comparison variance side S X t G).

Definition family_chi_restriction_coordinate_square :=
  join coordinate_left fully_projected_left fully_projected_right compare_coordinate_left family_chi_restriction_normalized_square.
Definition family_chi_restriction_coordinate_square_type :=
  eqq W T (project source) (project target) coordinate_left fully_projected_right.

Local Definition compare_whiskered_return :=
  chi_projected_pullback_return_comparison W A H L R V T forward (gen Q 1) (gen Q 2)
    right_restriction old_chi (gen (restricted_chi_right variance side E X p T u a ell V h) 1)
    (gen (Lsg variance side T E a) 1) h pi
    (chi_restriction_first_coordinate variance side E X p T u a ell V h)
    (chi_first_coordinate variance side E X p T u a ell) (gen Q 3).
Local Definition whiskered_return :=
  chi_projected_pullback_return W A H L R V T forward (gen Q 1) (gen Q 2)
    right_restriction old_chi (gen (restricted_chi_right variance side E X p T u a ell V h) 1)
    (gen (Lsg variance side T E a) 1) h pi
    (chi_restriction_first_coordinate variance side E X p T u a ell V h)
    (chi_first_coordinate variance side E X p T u a ell) (gen Q 3).
Local Definition coordinate_right :=
  cylinder_endpoint_chain W T (project source) (project via_left) (project target) whiskered_return post_second.
Local Definition compare_coordinate_right :=
  chi_map_paste_congruence W T (project source) (project via_left) (project target)
    ordinary_projected_edges whiskered_return post_second post_second compare_whiskered_return fix_second.
Definition family_chi_restriction_whiskered_coordinate_square :=
  join coordinate_left fully_projected_right coordinate_right family_chi_restriction_coordinate_square compare_coordinate_right.
Definition family_chi_restriction_whiskered_coordinate_square_type :=
  eqq W T (project source) (project target) coordinate_left coordinate_right.

Local Definition left_cone_end := FamilyChiLeftRestriction.f_old variance side S X t G.
Local Definition left_cone_arrow := FamilyChiLeftRestriction.w_old variance side S X t G.
Local Definition left_qty := gen (Lsg variance side T E a) 1.
Local Definition left_cone_beta :=
  left_coordinate_beta variance side E T a true W left_cone_end (FamilyChiLeftRestriction.z variance side S X t G)
    left_cone_arrow.

Definition family_chi_left_forward_coordinate_return :=
  chi_left_forward_coordinate_return W A L T forward (gen Q 2) left_qty left_cone_end left_restriction beta_second left_cone_beta.

Definition family_chi_left_forward_coordinate_return_comparison :=
  chi_left_forward_coordinate_return_comparison W A L R T forward (gen Q 2) old_chi left_qty pi
    left_cone_end left_restriction (chi_first_coordinate variance side E X p T u a ell) beta_second left_cone_beta.
Local Definition right_qty := gen (restricted_chi_right variance side E X p T u a ell V h) 1.
Local Definition restricted_left_signature := Lsg variance side V E (thenm V T E h a).
Local Definition restricted_qty := gen restricted_left_signature 1.
Local Definition restricted_chi_beta := chi_first_coordinate variance side E X p V
  (thenm V T E h u) (thenm V T E h a) (pre_lift_cell variance side V T E h u a ell).
Local Definition return_right := chi_right_forward_coordinate_return W A H V T forward (gen Q 1) right_qty h
  restricted_qty new_chi beta_first restricted_chi_beta.
Local Definition right_forward_comparison := chi_right_forward_coordinate_return_comparison W A H R V T forward
  (gen Q 1) right_restriction right_qty h pi restricted_qty new_chi
  (chi_restriction_first_coordinate variance side E X p T u a ell V h) beta_first restricted_chi_beta.
Local Definition at_pulled_right := thenm A V T (thenm A H V (gen Q 1) right_qty) h.
Local Definition at_pulled_left := thenm A L T (gen Q 2) left_qty.
Local Definition over_right := thenm W A T forward at_pulled_right.
Local Definition over_left := thenm W A T forward at_pulled_left.
Local Definition endpoint := thenm W V T restricted_qty h.
Local Definition projected_right_bound :=
  chi_projected_right_return W A H R V T forward (gen Q 1) right_restriction right_qty h pi
    (chi_restriction_first_coordinate variance side E X p T u a ell V h).
Local Definition projected_left_bound :=
  chi_projected_left_return W A L R T forward (gen Q 2) old_chi left_qty pi
    (chi_first_coordinate variance side E X p T u a ell).
Local Definition projected_middle := wh W A T forward at_pulled_right at_pulled_left
  (family_chi_coordinate_comparison variance side S X t G).

Local Definition left_forward_comparison_type :=
  chi_left_forward_coordinate_return_type W A L R T forward (gen Q 2) old_chi left_qty pi
    left_cone_end left_restriction (chi_first_coordinate variance side E X p T u a ell) beta_second left_cone_beta.
Local Definition right_forward_comparison_type :=
  chi_right_forward_coordinate_return_type W A H R V T forward (gen Q 1)
    right_restriction right_qty h pi restricted_qty new_chi
    (chi_restriction_first_coordinate variance side E X p T u a ell V h) beta_first restricted_chi_beta.

Definition family_chi_first_coordinate_return :=
  chi_coordinate_triangle_return W T (project source) (project via_right) (project via_left) (project target)
    over_right over_left endpoint post_first post_second
    (FamilyChiLeftRestriction.right_canonical_route variance side S X t G)
    (FamilyChiLeftRestriction.left_canonical_route variance side S X t G)
    projected_right_bound projected_left_bound projected_middle return_right family_chi_left_forward_coordinate_return
    family_chi_restriction_whiskered_coordinate_square right_forward_comparison family_chi_left_forward_coordinate_return_comparison.
Definition family_chi_first_coordinate_return_type :=
  eqq W T over_right endpoint return_right
    (cylinder_endpoint_chain W T over_right over_left endpoint projected_middle family_chi_left_forward_coordinate_return).

Local Opaque thenm wh glue postc cone_beta.

Local Lemma square_routes_shape :
  pullback_square_projection_compatibility_type H L R right_restriction old_chi W new_chi left_restriction given =
  eqq W R source target left_route right_route.
Proof.
  cbv [pullback_square_projection_compatibility_type pasted_square_cancellation_type PullbackSquarePastingLaws.chain
    PullbackSquareProjectionCompatibility.left PullbackSquareProjectionCompatibility.right
    PullbackSquareProjectionCompatibility.L PullbackSquareProjectionCompatibility.R PullbackSquareProjectionCompatibility.left_given
    PullbackSquareProjectionCompatibility.right_given PullbackSquareProjectionCompatibility.assoc_E
    PullbackSquareProjectionCompatibility.assoc_S PullbackSquareProjectionCompatibility.post_E PullbackSquareProjectionCompatibility.post_S
    PullbackSquareProjectionCompatibility.restricted PullbackSquareProjectionCompatibility.map_E PullbackSquareProjectionCompatibility.map_S
    PullbackSquareProjectionCompatibility.u_X PullbackSquareProjectionCompatibility.v_X PullbackSquareProjectionCompatibility.beta_E
    PullbackSquareProjectionCompatibility.beta_S PullbackSquareProjectionCompatibility.U PullbackSquareProjectionCompatibility.u
    PullbackSquareProjectionCompatibility.v PullbackSquareProjectionCompatibility.k PullbackSquareProjectionCompatibility.P
    PullbackSquareProjectionCompatibility.args source target left_route right_route square_on_projections carried_square
    nested_right nested_left via_right via_left posted_first posted_second first second beta_first beta_second
    family_chi_restriction_projection family_chi_restriction_second_projection family_chi_restriction_cone
    into_pull family_chi_restriction_pullback Q A forward three cylinder_endpoint_chain PullbackEndpointProjectionPasting.post_path].
  reflexivity.
Qed.

Local Lemma square_ends Sigma Gamma U m n l r e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma e (eqq W U m n l r)) ->
  derivable Sigma (j_tm Gamma l (eqm W U m n)) /\ derivable Sigma (j_tm Gamma r (eqm W U m n)).
Proof.
  intros registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W U m n) l r))) in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (_ & left & right & _).
  exact (conj left right).
Qed.

Local Lemma pair_inputs Sigma Gamma U a b c e f :
  derivable Sigma (j_tm Gamma (cylinder_endpoint_chain W U a b c e f) (eqm W U a c)) ->
  derivable Sigma (j_tm Gamma a (mapT W U)) /\ derivable Sigma (j_tm Gamma b (mapT W U)) /\
  derivable Sigma (j_tm Gamma c (mapT W U)) /\ derivable Sigma (j_tm Gamma e (eqm W U a b)) /\
  derivable Sigma (j_tm Gamma f (eqm W U b c)).
Proof.
  intro path.
  apply term_derivation_iff in path as (premises & row & typed).
  change (Some ([j_ty ChiRightKNormalization.pair_domain ChiRightKNormalization.pair_codomain;
    j_side (s_coherent ChiRightKNormalization.pair_domain ChiRightKNormalization.pair_codomain);
    j_sub Gamma [f; e; c; b; a; U; W] ChiRightKNormalization.pair_domain], eqm W U a c) =
    Some (premises, eqm W U a c)) in row.
  inversion row; subst premises.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail typed))) as arguments.
  apply substitution_iff in arguments as [_ arguments].
  repeat (apply arguments_ext_iff in arguments as [arguments ?]).
  repeat split; assumption.
Qed.

Local Lemma normalized_square_and_edges_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_projected_square family_chi_restriction_projected_square_type) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_distributed_square family_chi_restriction_distributed_square_type) /\
  (derivable Sigma (j_tm Gamma family_chi_supplied_square_posted_edges family_chi_supplied_square_posted_edges_type) /\
   derivable Sigma (j_tm Gamma family_chi_ordinary_square_posted_edges family_chi_ordinary_square_posted_edges_type)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_normalized_square family_chi_restriction_normalized_square_type) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_coordinate_square family_chi_restriction_coordinate_square_type) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_whiskered_coordinate_square
    family_chi_restriction_whiskered_coordinate_square_type) /\
  (derivable Sigma (j_tm Gamma right_forward_comparison right_forward_comparison_type) /\
   derivable Sigma (j_tm Gamma family_chi_left_forward_coordinate_return_comparison left_forward_comparison_type)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (left_type & _ & _ & _ & _ & _ & new_chi_type & square_type).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (right_type & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & old_chi_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry new_chi_type))) as (_ & H_type & W_source).
  pose proof (Forall_inv W_source) as W_type.
  rewrite FamilyChiRestrictionCone.square_shape in square_type.
  change (derivable Sigma (j_tm Gamma given (eqm W R via_right target))) in square_type.
  pose proof (pull_typed Sigma Gamma H L R right_restriction old_chi registry H_type L_type R_type
    right_type old_chi_type) as A_type.
  pose proof (pull_first_projection_typed Sigma Gamma H L R right_restriction old_chi registry H_type L_type R_type
    right_type old_chi_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma H L R right_restriction old_chi registry H_type L_type
    R_type right_type old_chi_type) as (d_type & square_Q_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (forward_type & beta_first_type & beta_second_type).
  pose proof (thenm_typed Sigma Gamma W A H forward (gen Q 1) W_type A_type H_type forward_type e_type) as first_type.
  pose proof (thenm_typed Sigma Gamma W A L forward (gen Q 2) W_type A_type L_type forward_type d_type) as second_type.
  pose proof (thenm_typed Sigma Gamma W H R first right_restriction W_type H_type R_type first_type right_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W L R left_restriction old_chi W_type L_type R_type left_type old_chi_type) as target_type.
  pose proof (thenm_typed Sigma Gamma W H R new_chi right_restriction W_type H_type R_type new_chi_type right_type) as via_right_type.
  pose proof (thenm_typed Sigma Gamma W L R second old_chi W_type L_type R_type second_type old_chi_type) as via_left_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W H R first new_chi beta_first right_restriction registry
    W_type H_type R_type first_type new_chi_type beta_first_type right_type) as first_leg.
  pose proof (sphere_post_equation_typed Sigma Gamma W L R second left_restriction beta_second old_chi registry
    W_type L_type R_type second_type left_type beta_second_type old_chi_type) as second_leg.
  pose proof (restricted_given_square_typed Sigma Gamma W A H L R forward (gen Q 1) (gen Q 2)
    right_restriction old_chi (gen Q 3) registry W_type A_type H_type L_type R_type forward_type
    e_type d_type right_type old_chi_type square_Q_type) as square_leg.
  change (derivable Sigma (j_tm Gamma square_on_projections (eqm W R source via_left))) in square_leg.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  pose proof (parts 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (chi_restriction_coordinates_typed variance side E X p T u a ell V h Sigma Gamma registry
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (q_type & pi_type & beta_l & beta_q).
  pose proof (pullback_square_projection_compatibility_typed H L R right_restriction old_chi W new_chi left_restriction
    given Sigma Gamma registry H_type L_type R_type right_type old_chi_type W_type new_chi_type left_type square_type)
    as ordinary_typed.
  rewrite square_routes_shape in ordinary_typed.
  destruct (square_ends Sigma Gamma R source target left_route right_route ordinary registry ordinary_typed)
    as (left_path & right_path).
  pose proof (PullbackConeCenterComputation.post_equation_typed Sigma Gamma W R T pi source target left_route right_route
    ordinary W_type R_type T_type pi_type source_type target_type left_path right_path ordinary_typed) as comparison.
  split; [exact comparison|].
  pose proof (chi_post_map_paste_typed Sigma Gamma false W R T pi source via_right target posted_first given
    W_type R_type T_type pi_type source_type via_right_type target_type first_leg square_type) as left_expanded.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W R T pi source via_left target square_on_projections posted_second
    W_type R_type T_type pi_type source_type via_left_type target_type square_leg second_leg) as right_expanded.
  pose proof (thenm_typed Sigma Gamma W R T source pi W_type R_type T_type source_type pi_type) as projected_source.
  pose proof (thenm_typed Sigma Gamma W R T target pi W_type R_type T_type target_type pi_type) as projected_target.
  destruct (square_ends Sigma Gamma T (project source) (project target) distributed_left (post source target left_route)
    project_left registry left_expanded) as (distributed_left_type & original_left_type).
  destruct (square_ends Sigma Gamma T (project source) (project target) (post source target right_route) distributed_right
    project_right registry right_expanded) as (original_right_type & distributed_right_type).
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T (project source) (project target)
    distributed_left (post source target left_route) (post source target right_route) project_left
    family_chi_restriction_projected_square W_type T_type projected_source projected_target
    distributed_left_type original_left_type original_right_type left_expanded comparison) as middle.
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T (project source) (project target)
    distributed_left (post source target right_route) distributed_right _ project_right W_type T_type projected_source
    projected_target distributed_left_type original_right_type distributed_right_type middle right_expanded) as distributed.
  pose proof (chi_post_map_triple_typed Sigma Gamma true false W R T pi via_right right_point left_point target
    right_naturality carrier_change left_naturality W_type R_type T_type pi_type square_type) as supplied_edges.
  pose proof (chi_post_map_triple_typed Sigma Gamma true true W R T pi source nested_right nested_left via_left
    assoc_right carried_square assoc_left W_type R_type T_type pi_type square_leg) as ordinary_edges.
  split; [exact distributed|].
  split; [exact (conj supplied_edges ordinary_edges)|].
  pose proof (chi_post_map_triple_typed Sigma Gamma false false W R T pi via_right right_point left_point target
    right_naturality carrier_change left_naturality W_type R_type T_type pi_type square_type) as supplied_return.
  pose proof (thenm_typed Sigma Gamma W R T via_right pi W_type R_type T_type via_right_type pi_type) as projected_via_right.
  pose proof (thenm_typed Sigma Gamma W R T via_left pi W_type R_type T_type via_left_type pi_type) as projected_via_left.
  pose proof (sphere_post_equation_typed Sigma Gamma W R T source via_right posted_first pi registry
    W_type R_type T_type source_type via_right_type first_leg pi_type) as post_first_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W R T via_left target posted_second pi registry
    W_type R_type T_type via_left_type target_type second_leg pi_type) as post_second_type.
  destruct (square_ends Sigma Gamma T (project via_right) (project target) supplied_projected_edges (post via_right target given)
    left_edges_return registry supplied_return) as (supplied_path & supplied_whole).
  destruct (square_ends Sigma Gamma T (project source) (project via_left)
    (post source via_left square_on_projections) ordinary_projected_edges family_chi_ordinary_square_posted_edges
    registry ordinary_edges) as (ordinary_whole & ordinary_path).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (project source) (project via_right) (project target)
    post_first post_first supplied_projected_edges (post via_right target given) fix_first left_edges_return
    W_type T_type projected_source projected_via_right projected_target post_first_type post_first_type
    supplied_path supplied_whole (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T (project source)
      (project via_right) post_first registry post_first_type) supplied_return) as expanded_left.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (project source) (project via_left) (project target)
    (post source via_left square_on_projections) ordinary_projected_edges post_second post_second
    family_chi_ordinary_square_posted_edges fix_second W_type T_type projected_source projected_via_left projected_target
    ordinary_whole ordinary_path post_second_type post_second_type ordinary_edges
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T (project via_left) (project target)
      post_second registry post_second_type)) as expanded_right.
  destruct (square_ends Sigma Gamma T (project source) (project target) fully_projected_left distributed_left unfold_left
    registry expanded_left) as (fully_left_type & _).
  destruct (square_ends Sigma Gamma T (project source) (project target) distributed_right fully_projected_right unfold_right
    registry expanded_right) as (_ & fully_right_type).
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T (project source) (project target)
    fully_projected_left distributed_left distributed_right unfold_left family_chi_restriction_distributed_square
    W_type T_type projected_source projected_target fully_left_type distributed_left_type distributed_right_type
    expanded_left distributed) as partial.
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T (project source) (project target)
    fully_projected_left distributed_right fully_projected_right _ unfold_right W_type T_type projected_source
    projected_target fully_left_type distributed_right_type fully_right_type partial expanded_right) as normalized.
  split; [exact normalized|].
  pose proof (family_chi_supplied_coordinate_bridge_comparison_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as bridge.
  change (derivable Sigma (j_tm Gamma (family_chi_supplied_coordinate_bridge_comparison variance side S X t G)
    (eqq W T (project via_right) (project target) supplied_coordinate_bridge supplied_projected_edges))) in bridge.
  destruct (square_ends Sigma Gamma T (project via_right) (project target) supplied_coordinate_bridge
    supplied_projected_edges _ registry bridge) as (bridge_type & _).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (project source) (project via_right) (project target)
    post_first post_first supplied_coordinate_bridge supplied_projected_edges fix_first _ W_type T_type
    projected_source projected_via_right projected_target post_first_type post_first_type bridge_type supplied_path
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T (project source)
      (project via_right) post_first registry post_first_type) bridge) as coordinated.
  destruct (square_ends Sigma Gamma T (project source) (project target) coordinate_left fully_projected_left
    compare_coordinate_left registry coordinated) as (coordinate_left_type & _).
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T (project source) (project target)
    coordinate_left fully_projected_left fully_projected_right compare_coordinate_left family_chi_restriction_normalized_square
    W_type T_type projected_source projected_target coordinate_left_type fully_left_type fully_right_type coordinated normalized)
    as coordinate_square.
  split; [exact coordinate_square|].
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & l_coordinate_type & _ & _).
  pose proof (chi_projected_pullback_return_comparison_typed Sigma Gamma W A H L R V T forward
    (gen Q 1) (gen Q 2) right_restriction old_chi (gen (restricted_chi_right variance side E X p T u a ell V h) 1)
    (gen (Lsg variance side T E a) 1) h pi _ _ _
    registry W_type A_type H_type L_type R_type V_type T_type forward_type e_type d_type right_type old_chi_type
    q_type l_coordinate_type h_type pi_type beta_q beta_l square_Q_type) as returned.
  change (derivable Sigma (j_tm Gamma compare_whiskered_return
    (eqq W T (project source) (project via_left) ordinary_projected_edges whiskered_return))) in returned.
  destruct (square_ends Sigma Gamma T (project source) (project via_left) ordinary_projected_edges whiskered_return
    compare_whiskered_return registry returned) as (_ & return_type).
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T (project source) (project via_left) (project target)
    ordinary_projected_edges whiskered_return post_second post_second compare_whiskered_return fix_second W_type T_type
    projected_source projected_via_left projected_target ordinary_path return_type post_second_type post_second_type returned
    (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W T (project via_left)
      (project target) post_second registry post_second_type)) as compared_right.
  destruct (square_ends Sigma Gamma T (project source) (project target) fully_projected_right coordinate_right
    compare_coordinate_right registry compared_right) as (_ & coordinate_right_type).
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W T (project source) (project target)
    coordinate_left fully_projected_right coordinate_right family_chi_restriction_coordinate_square compare_coordinate_right
    W_type T_type projected_source projected_target coordinate_left_type fully_right_type coordinate_right_type
    coordinate_square compared_right) as return_square.
  split; [exact return_square|].
  set (left_signature := Lsg variance side T E a).
  set (z := FamilyChiLeftRestriction.z variance side S X t G).
  pose proof left_type as left_map.
  change (derivable Sigma (j_tm Gamma (lft left_signature [left_cone_arrow; z; left_cone_end; W] 0)
    (mapT W (gen left_signature 0)))) in left_map.
  pose proof (Logic.proj1 (left_lift_coordinate_pair_typed variance side E T a Sigma Gamma W left_cone_end z left_cone_arrow
    registry T_type E_type a_type left_map)) as left_beta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_beta)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (_ & _ & coordinate & _).
  pose proof (chi_left_forward_coordinate_return_comparison_typed Sigma Gamma W A L R T forward (gen Q 2) old_chi
    left_qty pi left_cone_end left_restriction (chi_first_coordinate variance side E X p T u a ell) beta_second left_cone_beta
    W_type A_type L_type R_type T_type forward_type d_type old_chi_type l_coordinate_type pi_type coordinate left_type
    beta_l beta_second_type left_beta) as left_strip.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_u.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as restricted_a.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u a ell
    registry V_type T_type E_type h_type u_type a_type ell_type) as restricted_ell.
  destruct (chi_right_structure Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) registry E_type X_type p_type V_type restricted_u restricted_a restricted_ell)
    as (restricted_signed & restricted_fields).
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E (thenm V T E h a)
    registry V_type E_type restricted_a) as (_ & restricted_t & _ & _).
  pose proof (chi_first_coordinate_typed variance side E X p V (thenm V T E h u) (thenm V T E h a)
    (pre_lift_cell variance side V T E h u a ell) Sigma Gamma V_type registry restricted_signed restricted_fields) as restricted_beta.
  pose proof (chi_right_forward_coordinate_return_comparison_typed Sigma Gamma W A H R V T forward (gen Q 1)
    right_restriction right_qty h pi restricted_qty new_chi (chi_restriction_first_coordinate variance side E X p T u a ell V h)
    beta_first restricted_chi_beta registry W_type A_type H_type R_type V_type T_type forward_type e_type right_type
    q_type h_type pi_type restricted_t new_chi_type beta_q beta_first_type restricted_beta) as right_strip.
  exact (conj right_strip left_strip).
Qed.

Theorem family_chi_restriction_projected_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_projected_square family_chi_restriction_projected_square_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (typed & _).
  exact typed.
Qed.

Theorem family_chi_restriction_distributed_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_distributed_square family_chi_restriction_distributed_square_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & typed & _).
  exact typed.
Qed.

Theorem family_chi_restriction_square_posted_edges_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_supplied_square_posted_edges family_chi_supplied_square_posted_edges_type) /\
  derivable Sigma (j_tm Gamma family_chi_ordinary_square_posted_edges family_chi_ordinary_square_posted_edges_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & typed & _).
  exact typed.
Qed.

Theorem family_chi_restriction_normalized_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_normalized_square family_chi_restriction_normalized_square_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & typed & _).
  exact typed.
Qed.

Theorem family_chi_restriction_coordinate_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_coordinate_square family_chi_restriction_coordinate_square_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & coordinates & _).
  exact coordinates.
Qed.

Theorem family_chi_restriction_whiskered_coordinate_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_whiskered_coordinate_square
    family_chi_restriction_whiskered_coordinate_square_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & coordinates & _).
  exact coordinates.
Qed.

Theorem family_chi_first_coordinate_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_coordinate_return family_chi_first_coordinate_return_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (normalized_square_and_edges_typed Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & return_square & right_strip & left_strip).
  destruct (square_ends Sigma Gamma T (project source) (project target) coordinate_left coordinate_right
    _ registry return_square) as (supplied_path & ordinary_path).
  destruct (pair_inputs Sigma Gamma T _ _ _ _ _ supplied_path)
    as (projected_source & projected_via_right & projected_target & post_first_type & _).
  destruct (pair_inputs Sigma Gamma T _ _ _ _ _ ordinary_path)
    as (_ & projected_via_left & _ & return_type & post_second_type).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] T)
    (Logic.proj2 (term_presupposition _ _ _ _ registry projected_source))) as (_ & T_type & source_types).
  pose proof (Forall_inv source_types) as W_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry right_strip)) as right_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ right_formed) as (_ & right_first & right_second & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry left_strip)) as left_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ left_formed) as (_ & left_first & left_second & _).
  destruct (pair_inputs Sigma Gamma T _ _ _ _ _ right_first) as (_ & _ & endpoint_type & _ & right_route).
  destruct (pair_inputs Sigma Gamma T _ _ _ _ _ left_first) as (_ & _ & _ & _ & left_route).
  destruct (pair_inputs Sigma Gamma T _ _ _ _ _ right_second) as (_ & right_type_end & _ & right_bound & right_return).
  destruct (pair_inputs Sigma Gamma T _ _ _ _ _ left_second) as (_ & left_type_end & _ & left_bound & left_return).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma true W T _ _ _ _ _ _ _ return_type) as (_ & _ & _ & _ & _ & center & _).
  exact (chi_coordinate_triangle_return_typed Sigma Gamma W T (project source) (project via_right) (project via_left)
    (project target) over_right over_left endpoint post_first post_second
    (FamilyChiLeftRestriction.right_canonical_route variance side S X t G)
    (FamilyChiLeftRestriction.left_canonical_route variance side S X t G)
    projected_right_bound projected_left_bound projected_middle return_right family_chi_left_forward_coordinate_return
    family_chi_restriction_whiskered_coordinate_square right_forward_comparison family_chi_left_forward_coordinate_return_comparison
    registry W_type T_type projected_source projected_via_right projected_via_left projected_target right_type_end left_type_end endpoint_type
    post_first_type post_second_type right_route left_route right_bound left_bound center right_return left_return
    return_square right_strip left_strip).
Qed.
End Project.
