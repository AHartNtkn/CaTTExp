(* Match the reverse composite's left return with the forward left return whiskered by the reverse map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FibrationCommaFormation FibrationPremiseTyping
  Presupposition ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiLeftCoordinates ChiReverseLeftWhiskeredReturn FamilyChiLeftRestriction
  FamilyChiRestrictionCone FamilyChiRestrictionReverse FamilyChiReverseImageInverse FamilyChiReverseLeftCoordinate
  FamilyChiReversePostedLeftCoordinate FamilyChiReverseSecondProjection FamilyChiTriangleCoordinates FibrationCommaTyping.
Import ListNotations.
Module Inverse := FamilyChiReverseImageInverse.
Module Left := FamilyChiReversePostedLeftCoordinate.

Section Return.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation a := (part_of G 2).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation L := (FamilyChiTriangleCoordinates.L variance side X G).
Local Abbreviation L0 := (gen L 0).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation Q := (FamilyChiTriangleCoordinates.Q variance side S X t G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation b := (FamilyChiTriangleCoordinates.backward variance side S X t G).
Local Abbreviation f := (FamilyChiTriangleCoordinates.forward variance side S X t G).
Local Abbreviation d := (gen Q 2).
Local Abbreviation r := (FamilyChiTriangleCoordinates.restrict_left variance side S X t G).
Local Abbreviation j := (gen L 1).
Local Abbreviation s := (FamilyChiLeftRestriction.f_old variance side S X t G).
Local Abbreviation z := (Left.endpoint variance side S X t G).
Local Abbreviation beta := (family_chi_restriction_second_projection variance side S X t G).
Local Abbreviation back := (Inverse.coordinate_back variance side S X t G).
Local Abbreviation composite := (family_chi_reverse_second_projection variance side S X t G).
Local Abbreviation point := (Left.target_beta variance side S X t G).
Local Abbreviation tail := (Left.canonical_eta variance side S X t G).

Definition family_chi_reverse_left_whiskered_return :=
  chi_reverse_left_whiskered_normalization A W L0 T b f d r j s z beta point tail composite back
    (family_chi_reverse_full_left_coordinate variance side S X t G).
Definition family_chi_reverse_left_whiskered_return_type :=
  chi_reverse_left_whiskered_normalization_type A W L0 T b f d r j s z beta point tail composite back.

Local Opaque thenm wh glue assoc3 postc cone_beta.
Theorem family_chi_reverse_left_whiskered_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_left_whiskered_return family_chi_reverse_left_whiskered_return_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (family_chi_reverse_full_left_coordinate_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as full.
  destruct (family_chi_reverse_left_coordinates_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & postcomp).
  destruct (family_chi_reverse_image_endpoints_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & returned).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned)) as returned_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ returned_formed) as (_ & _ & pair & _).
  destruct (Left.pair_edges Sigma Gamma A T _ _ _ _ _ pair) as (_ & _ & z_type & _ & old_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry postcomp)) as postcomp_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ postcomp_formed) as (map_path & _ & tail_type & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ map_path) as (map_formed & _ & _ & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [A] T) map_formed) as (_ & T_type & A_args).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (f_type & _ & beta_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (left_maps & _ & r_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] L0) left_maps) as (_ & L_type & W_args).
  destruct (family_chi_restriction_reverse_input_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as [_ d_type _ _ _ _].
  destruct (family_chi_restriction_reverse_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & b_type).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as field.
  pose proof (field 0 ltac:(cbv; repeat constructor)) as E_type.
  pose proof (field 2 ltac:(cbv; repeat constructor)) as a_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (_ & j_type & _ & _).
  destruct (left_lift_coordinate_pair_typed variance side E T a Sigma Gamma W s
    (FamilyChiLeftRestriction.z variance side S X t G) (FamilyChiLeftRestriction.w_old variance side S X t G)
    registry T_type E_type a_type r_type) as (point_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry point_type)) as point_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ point_formed) as (_ & _ & s_type & _).
  exact (chi_reverse_left_whiskered_normalization_typed A W L0 T b f d r j s z beta point tail composite back _
    Sigma Gamma registry (Forall_inv A_args) (Forall_inv W_args) L_type T_type b_type f_type d_type r_type j_type
    s_type z_type beta_type point_type tail_type old_type full).
Qed.
End Return.
