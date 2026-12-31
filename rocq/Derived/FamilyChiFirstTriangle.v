(* The reverse after the forward χ restriction is the identity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ProductProjectionTyping.
From CaTTExp.Derived Require Import ChiCommaMorphismEndpoints ChiCommaReturn FamilyChiTriangleArrow
  FamilyChiTriangleCoordinates FamilyChiTriangleGenerator.

Section FirstTriangle.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation W := (FamilyChiTriangleCoordinates.W variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation endpoint := (FamilyChiTriangleCoordinates.endpoint variance side S X t G).
Local Abbreviation roundtrip := (FamilyChiTriangleCoordinates.roundtrip variance side S X t G).
Local Abbreviation source := (FamilyChiTriangleCoordinates.first_end variance side S X t G).
Local Abbreviation beta_first := (family_chi_first_triangle_comma_coordinate variance side S X t G).
Local Abbreviation beta_second := (family_chi_first_triangle_total_coordinate variance side S X t G).
Local Abbreviation arrow_comparison := (family_chi_first_triangle_directed_comparison variance side S X t G).

Definition family_chi_first_triangle :=
  chi_comma_return variance side V E endpoint roundtrip beta_first beta_second arrow_comparison.

Local Opaque thenm assoc3 wh postc glue cone_beta.

Local Lemma directed_type_shape :
  ChiCommaReturn.directed_type variance side V E endpoint roundtrip beta_first beta_second =
  eqT (arrv variance side W E source (gen J 2))
    (family_chi_first_triangle_transported_arrow variance side S X t G) (gen J 3).
Proof.
  unfold ChiCommaReturn.directed_type, ChiCommaReturn.directed_cone_type, ChiCommaReturn.source_of_generator,
    ChiCommaReturn.restricted_arrow, ChiCommaReturn.start, ChiCommaReturn.finish,
    ChiCommaReturn.old_source, ChiCommaReturn.new_source, ChiCommaReturn.new_target, chi_comma_source_back,
    family_chi_first_triangle_transported_arrow,
    FamilyChiTriangleCoordinates.start_path, FamilyChiTriangleCoordinates.finish_path,
    FamilyChiTriangleCoordinates.carried_start, FamilyChiTriangleCoordinates.carried_finish, FamilyChiTriangleCoordinates.flat_start,
    FamilyChiTriangleCoordinates.posted_path.
  reflexivity.
Qed.

Theorem family_chi_first_triangle_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_first_triangle (eqm W W roundtrip (id_ob W))).
Proof.
  intros registry X_type S_type t_type family.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (E_type & V_type & W_type & A_type & endpoint_type & _ & _ & _ & forward_type & backward_type).
  pose proof (thenm_typed Sigma Gamma W _ W _ _ W_type A_type W_type forward_type backward_type) as roundtrip_type.
  destruct (family_chi_first_triangle_coordinates_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as (first_coordinate & second_coordinate & _).
  pose proof (family_chi_first_triangle_directed_comparison_typed variance side S X t G Sigma Gamma
    registry X_type S_type t_type family) as directed.
  rewrite <- directed_type_shape in directed.
  exact (chi_comma_return_typed variance side V E endpoint roundtrip beta_first beta_second arrow_comparison
    Sigma Gamma registry V_type E_type endpoint_type roundtrip_type first_coordinate second_coordinate directed).
Qed.
End FirstTriangle.
