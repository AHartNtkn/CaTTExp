(* Project the ordinary χ pullback square comparison to the original comma object. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FamilyPullbackLifts
  FibrationCommaFormation FibrationPremiseTyping PastedSquareCancellation PullbackConeCenterComputation PullbackSquareProjectionCompatibility
  ResidualFormation ResultTypeFormation SphereBridgeTyping.
From CaTTExp.Derived Require Import ChiConeStructures ChiPullbackSection ChiRestrictionCoordinates FamilyChiLeftRestriction
  FamilyChiRestriction FamilyChiRestrictionCone FibrationCommaTyping.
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
Local Definition posted_first := term (postc (sphere_map_equation W H first new_chi beta_first) R right_restriction).
Local Definition posted_second := term (postc (sphere_map_equation W L second left_restriction beta_second) R old_chi).
Local Definition carried_square := wh W A R forward
  (thenm A H R (gen Q 1) right_restriction) (thenm A L R (gen Q 2) old_chi) (gen Q 3).
Local Definition square_on_projections := glue (mH W R) [source; nested_right; nested_left; via_left]
  [(0, 1, assoc3 W A H R forward (gen Q 1) right_restriction); (1, 2, carried_square);
   (3, 2, assoc3 W A L R forward (gen Q 2) old_chi)] 0 3.
Local Definition left_route := glue (mH W R) [source; via_right; target] [(0, 1, posted_first); (1, 2, given)] 0 2.
Local Definition right_route :=
  glue (mH W R) [source; via_left; target] [(0, 1, square_on_projections); (1, 2, posted_second)] 0 2.
Local Definition ordinary :=
  pullback_square_projection_compatibility H L R right_restriction old_chi W new_chi left_restriction given.

Definition family_chi_restriction_projected_square :=
  PullbackConeCenterComputation.post_equation W R T pi source target left_route right_route ordinary.
Definition family_chi_restriction_projected_square_type :=
  PullbackConeCenterComputation.post_equation_type W R T pi source target left_route right_route.

Local Opaque thenm wh glue postc cone_beta.

Local Lemma square_routes_shape :
  pullback_square_projection_compatibility_type H L R right_restriction old_chi W new_chi left_restriction given =
  eqq W R source target left_route right_route.
Proof.
  cbv [pullback_square_projection_compatibility_type pasted_square_cancellation_type PastedSquareCancellation.chain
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
    into_pull family_chi_restriction_pullback Q A forward sphere_map_equation].
  reflexivity.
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
  pose proof (pullback_square_projection_compatibility_typed H L R right_restriction old_chi W new_chi left_restriction
    given Sigma Gamma registry H_type L_type R_type right_type old_chi_type W_type new_chi_type left_type square_type)
    as ordinary_typed.
  rewrite square_routes_shape in ordinary_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ordinary_typed)) as formed.
  change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W R source target) left_route right_route))) in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (paths & left_path & right_path & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ paths) as (_ & source_type & target_type & _).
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
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (_ & pi_type & _).
  exact (PullbackConeCenterComputation.post_equation_typed Sigma Gamma W R T pi source target left_route right_route
    ordinary W_type R_type T_type pi_type source_type target_type left_path right_path ordinary_typed).
Qed.
End Project.
