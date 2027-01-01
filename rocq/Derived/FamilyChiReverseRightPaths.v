(* The two right-cone paths of the reverse-then-forward composite. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPullbackCommaTyping FibrationCommaFormation
  FibrationPremiseTyping FibrationUnaryWhiskering ProductProjectionTyping PullbackEndpointProjectionPasting
  PullbackFormation ResidualFormation ResultTypeFormation SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftCoordinates ChiLeftInverse ChiPullbackSection ChiRestrictionCoordinates ChiRightKNormalization FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates FibrationCommaTyping.
From CaTTExp.Derived Require Import FamilyChiRestrictionCones FamilyChiTriangleArrows.
Import FamilyChiRestriction FamilyChiRestrictionCone FamilyChiTriangleArrow.
Import ListNotations.

Section RightPaths.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation ell := (part_of G 4).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation L := (gen (FamilyChiTriangleCoordinates.L variance side X G) 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation H := (FamilyChiTriangleCoordinates.H variance side S X t G).
Local Abbreviation H0 := (gen H 0).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation chi := (chosen_chi_forward variance side X G).
Local Abbreviation chi_h := (FamilyChiTriangleCoordinates.restricted_chi variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation q := (gen H 1).
Local Abbreviation j := (gen J 1).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation beta := (family_chi_restriction_projection variance side S X t G).
Local Abbreviation chi_beta := (FamilyChiTriangleCoordinates.chi_beta variance side S X t G).
Local Abbreviation b_beta := (FamilyChiTriangleCoordinates.reverse_beta variance side S X t G true).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation join := ChiRightKNormalization.pair_map_comparison.
Local Definition first_leg := thenm A A H0 m e.
Local Definition first_coord := thenm A H0 V e q.
Local Definition composite_coord := thenm A H0 V first_leg q.
Local Definition through_f := thenm W A V f first_coord.
Local Definition through_fe := thenm W H0 V (thenm W A H0 f e) q.
Local Definition through_chi := thenm W H0 V chi_h q.
Local Definition reverse_coord := thenm A W V b j.
Local Definition coord_through_f :=
  chain_three_maps W V through_f through_fe through_chi j
    (reverse_map_equality W V through_fe through_f (assoc3 W A H0 V f e q))
    (post W H0 V q (thenm W A H0 f e) chi_h beta) chi_beta.
Definition family_chi_reverse_right_comma_path :=
  chain_three_maps A V composite_coord (thenm A A V m first_coord) (thenm A W V b through_f) first_coord
    (assoc3 A A H0 V m e q) (assoc3 A W A V b f first_coord)
    (join A V (thenm A W V b through_f) reverse_coord first_coord
      (wh A W V b through_f j coord_through_f) b_beta).

Local Definition left_image := thenm A H0 R e r.
Local Definition right_image := thenm A L R d chi.
Local Definition image_through_d := thenm A L R (thenm A A L m d) chi.
Local Definition image_composite := thenm A H0 R first_leg r.
Local Definition image_route :=
  chain_three_maps A R (thenm A A R m left_image) (thenm A A R m right_image) image_through_d right_image
    (wh A A R m left_image right_image (gen Q 3))
    (reverse_map_equality A R image_through_d (thenm A A R m right_image) (assoc3 A A L R m d chi))
    (post A L R chi (thenm A A L m d) d beta_d).
Definition family_chi_reverse_right_image_path :=
  chain_three_maps A R image_composite (thenm A A R m left_image) right_image left_image
    (assoc3 A A H0 R m e r) image_route (reverse_map_equality A R left_image right_image (gen Q 3)).

Local Opaque post thenm assoc3 wh join chain_three_maps.

Theorem family_chi_reverse_right_paths_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_right_comma_path (eqm A V composite_coord first_coord)) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_right_image_path (eqm A R image_composite left_image)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as E_type.
  pose proof (field 1 ltac:(cbv; lia)) as p_type.
  pose proof (field 2 ltac:(cbv; lia)) as a_type.
  pose proof (field 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & endpoint_type & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (map_formed & fe_type & chi_h_type & _).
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
  destruct (chi_restriction_coordinates_typed variance side E X p T _ a ell V h Sigma Gamma registry
    E_type X_type p_type T_type u_type a_type ell_type V_type h_type) as (q_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h _ V_type T_type E_type h_type u_type) as h_u_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h _ a ell
    registry V_type T_type E_type h_type u_type a_type ell_type) as h_ell_type.
  destruct (chi_right_structure Sigma Gamma variance side E X p V _ _ _
    registry E_type X_type p_type V_type h_u_type endpoint_type h_ell_type) as (H_signed & H_args).
  pose proof (chi_first_coordinate_typed variance side E X p V _ _ _ Sigma Gamma V_type registry H_signed H_args)
    as chi_beta_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E _ registry V_type E_type endpoint_type)
    as (_ & j_type & _ & _).
  destruct (left_lift_coordinate_pair_typed variance side E V _ Sigma Gamma A
    (FamilyChiTriangleCoordinates.reverse_t variance side S X t G)
    (FamilyChiTriangleCoordinates.reverse_z variance side S X t G)
    (FamilyChiTriangleCoordinates.reverse_w variance side S X t G)
    registry V_type E_type endpoint_type b_type) as (b_beta_type & _).
  change (derivable Sigma (j_tm Gamma b_beta (eqm A V reverse_coord first_coord))) in b_beta_type.
  pose proof (thenm_typed Sigma Gamma A W A b f A_type W_type A_type b_type f_type) as m_type.
  pose proof (thenm_typed Sigma Gamma A A H0 m e A_type A_type H_type m_type e_type) as first_leg_type.
  split.
  - pose proof (thenm_typed Sigma Gamma A H0 V e q A_type H_type V_type e_type q_type) as first_coord_type.
    pose proof (thenm_typed Sigma Gamma A H0 V first_leg q A_type H_type V_type first_leg_type q_type)
      as composite_coord_type.
    pose proof (thenm_typed Sigma Gamma W A V f first_coord W_type A_type V_type f_type first_coord_type)
      as through_f_type.
    pose proof (thenm_typed Sigma Gamma W H0 V (thenm W A H0 f e) q W_type H_type V_type fe_type q_type)
      as through_fe_type.
    pose proof (thenm_typed Sigma Gamma W H0 V chi_h q W_type H_type V_type chi_h_type q_type)
      as through_chi_type.
    pose proof (assoc3_typed Sigma Gamma W A H0 V f e q W_type A_type H_type V_type f_type e_type q_type)
      as assoc_f.
    pose proof (reverse_map_equality_typed Sigma Gamma W V through_fe through_f _ W_type V_type
      through_fe_type through_f_type assoc_f) as unassociate.
    pose proof (sphere_post_equation_typed Sigma Gamma W H0 V (thenm W A H0 f e) chi_h beta q
      registry W_type H_type V_type fe_type chi_h_type beta_type q_type) as post_beta.
    pose proof (chain_three_maps_typed Sigma Gamma W V through_f through_fe through_chi j _ _ _
      W_type V_type through_f_type through_fe_type through_chi_type j_type unassociate post_beta chi_beta_type)
      as coord_f_type.
    pose proof (thenm_typed Sigma Gamma A W V b through_f A_type W_type V_type b_type through_f_type)
      as through_b_type.
    pose proof (thenm_typed Sigma Gamma A W V b j A_type W_type V_type b_type j_type)
      as reverse_coord_type.
    pose proof (wh_typed Sigma Gamma A W V b through_f j coord_through_f registry
      A_type W_type V_type b_type through_f_type j_type coord_f_type) as whiskered.
    pose proof (ChiRightKNormalization.pair_map_comparison_typed Sigma Gamma A V (thenm A W V b through_f)
      reverse_coord first_coord _ _ A_type V_type through_b_type reverse_coord_type first_coord_type whiskered b_beta_type)
      as last.
    exact (chain_three_maps_typed Sigma Gamma A V composite_coord (thenm A A V m first_coord)
      (thenm A W V b through_f) first_coord _ _ _ A_type V_type composite_coord_type
      (thenm_typed Sigma Gamma A A V m first_coord A_type A_type V_type m_type first_coord_type)
      through_b_type first_coord_type
      (assoc3_typed Sigma Gamma A A H0 V m e q A_type A_type H_type V_type m_type e_type q_type)
      (assoc3_typed Sigma Gamma A W A V b f first_coord A_type W_type A_type V_type b_type f_type first_coord_type) last).
  - pose proof (family_chi_reverse_second_projection_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
      as second_projection.
    pose proof (thenm_typed Sigma Gamma A H0 R e r A_type H_type R_type e_type r_type) as left_image_type.
    pose proof (thenm_typed Sigma Gamma A L R d chi A_type L_type R_type d_type chi_type) as right_image_type.
    pose proof (thenm_typed Sigma Gamma A A L m d A_type A_type L_type m_type d_type) as md_type.
    pose proof (thenm_typed Sigma Gamma A H0 R first_leg r A_type H_type R_type first_leg_type r_type)
      as image_composite_type.
    pose proof (thenm_typed Sigma Gamma A A R m left_image A_type A_type R_type m_type left_image_type)
      as m_left_type.
    pose proof (thenm_typed Sigma Gamma A A R m right_image A_type A_type R_type m_type right_image_type)
      as m_right_type.
    pose proof (thenm_typed Sigma Gamma A L R (thenm A A L m d) chi A_type L_type R_type md_type chi_type)
      as image_through_d_type.
    pose proof (wh_typed Sigma Gamma A A R m left_image right_image (gen Q 3)
      registry A_type A_type R_type m_type left_image_type right_image_type sq_type) as whisker_square.
    pose proof (assoc3_typed Sigma Gamma A A L R m d chi A_type A_type L_type R_type m_type d_type chi_type)
      as assoc_d.
    pose proof (reverse_map_equality_typed Sigma Gamma A R image_through_d (thenm A A R m right_image)
      _ A_type R_type image_through_d_type m_right_type assoc_d) as unassociate.
    pose proof (sphere_post_equation_typed Sigma Gamma A L R (thenm A A L m d) d beta_d chi
      registry A_type L_type R_type md_type d_type second_projection chi_type) as post_second.
    pose proof (chain_three_maps_typed Sigma Gamma A R (thenm A A R m left_image) (thenm A A R m right_image)
      image_through_d right_image _ _ _ A_type R_type m_left_type m_right_type image_through_d_type right_image_type
      whisker_square unassociate post_second) as middle.
    exact (chain_three_maps_typed Sigma Gamma A R image_composite (thenm A A R m left_image) right_image left_image _ _ _
      A_type R_type image_composite_type m_left_type right_image_type left_image_type
      (assoc3_typed Sigma Gamma A A H0 R m e r A_type A_type H_type R_type m_type e_type r_type)
      middle (reverse_map_equality_typed Sigma Gamma A R left_image right_image _ A_type R_type
        left_image_type right_image_type sq_type)).
Qed.
End RightPaths.
