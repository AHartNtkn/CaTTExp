(* The last edge of the projected reverse image is the inverse coordinate square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping ProductProjectionTyping ContractionReflexivityTyping JudgmentPresentations Presupposition
  PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiForwardCoordinateReturn FamilyChiTriangleArrow FamilyChiReverseSecondProjection FibrationCommaTyping ChiRestrictionCoordinates ChiLeftInverse ChiConeStructures FamilyChiRestriction ChiPullbackSection FamilyChiTriangleCoordinates ChiPostMapTriple ChiProjectedPullbackReturn ChiReverseImageInverse
  FamilyChiRestrictionReverse FamilyChiReversePostedImage FamilyChiReverseRightPaths PullbackCoordinateComparison.
Import ListNotations.
Module Image := FamilyChiReversePostedImage.

Local Lemma inverse_argument Sigma Gamma W X a b e :
  derivable Sigma (j_tm Gamma (reverse_map_equality W X a b e) (eqm W X b a)) ->
  derivable Sigma (j_tm Gamma e (eqm W X a b)).
Proof.
  intro typed.
  apply term_derivation_iff in typed as (ps & row & checked).
  set (D := tel_ctx [star;star;mapT (var 0) (var 1);mapT (var 0) (var 1);eqm (var 0) (var 1) (var 2) (var 3)]).
  set (C := eqm (var 4) (var 3) (var 1) (var 2)).
  change (Some ([j_ty D C;j_side (s_coherent D C);j_sub Gamma [e;b;a;X;W] D], eqm W X b a) = Some (ps, eqm W X b a)) in row.
  inversion row; subst ps.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as input.
  apply substitution_iff in input as (_ & arguments).
  apply arguments_ext_iff in arguments as (_ & edge).
  exact edge.
Qed.

Section Inverse.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation R := (chosen_chi_right variance side X G).
Local Abbreviation L := (gen (FamilyChiTriangleCoordinates.L variance side X G) 0).
Local Abbreviation H0 := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 0).
Local Abbreviation q := (gen (FamilyChiTriangleCoordinates.H variance side S X t G) 1).
Local Abbreviation j := (gen (FamilyChiTriangleCoordinates.L variance side X G) 1).
Local Abbreviation pi := (gen (Rsg variance side (part_of G 0) X (part_of G 1) T (FamilyChiTriangleCoordinates.u variance side X G) (part_of G 2) (part_of G 4)) 1).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation chi := (chosen_chi_forward variance side X G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation d := (gen Q 2).
Local Abbreviation left_image := (FamilyChiReverseRightPaths.left_image variance side S X t G).
Local Abbreviation right_image := (FamilyChiReverseRightPaths.right_image variance side S X t G).
Local Abbreviation beta_q := (Image.beta_q variance side S X t G).
Local Abbreviation beta_l := (Image.beta_l variance side X G).
Local Definition left_boundary := ChiProjectedPullbackReturn.compare_left_at A H0 R V T e r q h pi beta_q.
Local Definition right_boundary := ChiProjectedPullbackReturn.compare_right_at A L R T d chi j pi beta_l.
Local Definition right_coordinate := thenm A V T (thenm A H0 V e q) h.
Local Definition left_coordinate := thenm A L T d j.
Local Definition coord := family_chi_coordinate_comparison variance side S X t G.
Local Definition reverse_square := reverse_map_equality A R left_image right_image (gen Q 3).

Definition family_chi_reverse_image_inverse :=
  chi_reverse_image_inverse A R T pi left_image right_image right_coordinate left_coordinate
    left_boundary right_boundary (gen Q 3).
Definition family_chi_reverse_image_inverse_route :=
  chain_three_maps A T (thenm A R T right_image pi) left_coordinate right_coordinate (thenm A R T left_image pi)
    right_boundary (reverse_map_equality A T right_coordinate left_coordinate coord)
    (reverse_map_equality A T (thenm A R T left_image pi) right_coordinate left_boundary).
Definition family_chi_reverse_image_inverse_type :=
  eqq A T (thenm A R T right_image pi) (thenm A R T left_image pi)
    (PullbackEndpointProjectionPasting.post_path A R T pi right_image left_image reverse_square)
    family_chi_reverse_image_inverse_route.

Local Opaque thenm assoc3 wh glue postc cone_beta.
Local Lemma coordinate_shape :
  coord = chi_reverse_image_square_route A R T pi left_image right_image right_coordinate left_coordinate
    left_boundary right_boundary (gen Q 3).
Proof.
  unfold coord, family_chi_coordinate_comparison.
  rewrite pullback_coordinate_comparison_shape.
  reflexivity.
Qed.

Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Abbreviation beta_d := (family_chi_reverse_second_projection variance side S X t G).
Local Definition coordinate_back := reverse_map_equality A T right_coordinate left_coordinate coord.
Definition family_chi_reverse_image_left_return :=
  chi_left_forward_coordinate_return_comparison A A L R T m d chi j pi right_coordinate d beta_l beta_d coordinate_back.
Definition family_chi_reverse_image_left_return_type :=
  chi_left_forward_coordinate_return_type A A L R T m d chi j pi right_coordinate d beta_l beta_d coordinate_back.

Theorem family_chi_reverse_image_endpoints_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_image_inverse family_chi_reverse_image_inverse_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_image_left_return family_chi_reverse_image_left_return_type).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (coordinate & _).
  change (derivable Sigma (j_tm Gamma coord (eqm A T right_coordinate left_coordinate))) in coordinate.
  rewrite coordinate_shape in coordinate.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T right_coordinate _ _ left_coordinate _ _ right_boundary coordinate)
    as (right_type & _ & _ & left_type & edge & _ & right_boundary_type).
  pose proof (inverse_argument Sigma Gamma A T (thenm A R T left_image pi) right_coordinate left_boundary edge) as left_boundary_type.
  destruct (family_chi_reverse_right_paths_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & image_path).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A R _ _ right_image left_image _ _ reverse_square image_path)
    as (_ & _ & right_image_type & left_image_type & _ & _ & reverse_square_type).
  pose proof (inverse_argument Sigma Gamma A R left_image right_image (gen Q 3) reverse_square_type) as square_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry square_type)) as square_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ square_formed) as (maps & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] R) maps) as (_ & R_type & carriers).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coordinate)) as coord_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ coord_formed) as (T_maps & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) T_maps) as (_ & T_type & _).
  set (E := part_of G 0).
  set (base := part_of G 1).
  set (a := part_of G 2).
  set (ell := part_of G 4).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 1 ltac:(cbv; repeat constructor)) as base_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  pose proof (field 4 ltac:(cbv; repeat constructor)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X base registry E_type X_type base_type)
    as (_ & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X base t registry
    E_type S_type X_type base_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (chi_restriction_coordinates_typed variance side E X base T _ a ell V h Sigma Gamma registry
    E_type X_type base_type T_type u_type a_type ell_type V_type h_type) as (_ & pi_type & beta_l_type & _).
  pose proof (Forall_inv carriers) as A_type.
  split.
  - unfold family_chi_reverse_image_inverse, family_chi_reverse_image_inverse_type, family_chi_reverse_image_inverse_route.
    rewrite coordinate_shape.
    exact (chi_reverse_image_inverse_typed Sigma Gamma A R T pi left_image right_image right_coordinate left_coordinate
      left_boundary right_boundary (gen Q 3) A_type R_type T_type pi_type
      left_image_type right_image_type right_type left_type left_boundary_type right_boundary_type square_type).
  - destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
      as (L_type & _ & chi_type & _).
    destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
      as [_ d_type _ _ _ _].
    destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
      as (_ & j_type & _ & _).
    destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
      as (_ & _ & W_type & _ & _ & _ & _ & _ & f_type & b_type).
    pose proof (ProductProjectionTyping.thenm_typed Sigma Gamma A _ A _ _ A_type W_type A_type b_type f_type) as m_type.
    pose proof (family_chi_reverse_second_projection_typed variance side S X t G Sigma Gamma
      registry X_type S_type t_type family) as beta_d_type.
    pose proof (reverse_map_equality_typed Sigma Gamma A T right_coordinate left_coordinate coord
      A_type T_type right_type left_type ltac:(rewrite coordinate_shape; exact coordinate)) as rev_type.
    exact (chi_left_forward_coordinate_return_comparison_typed Sigma Gamma A A L R T m d chi j pi
      right_coordinate d beta_l beta_d coordinate_back A_type A_type L_type R_type T_type m_type d_type chi_type
      j_type pi_type right_type d_type beta_l_type beta_d_type rev_type).
Qed.
End Inverse.
