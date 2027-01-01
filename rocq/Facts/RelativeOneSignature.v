(* The level-one pair of entries over the original projection. *)
From Stdlib Require Import List PeanoNat.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField DiagonalComparedFields OrdinaryProjectedCarrier
  RelativeOneProjectedType RelativeTruncationProjectedFields.
Import ListNotations.

Definition append_relative_one es i B p :=
  let X := var i in
  append_projected_unary_field es (relative_one_projected_type X B p) (relative_one_projected_base X B p).

Theorem append_relative_one_formed Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_relative_one es i B p).
Proof.
  intros checked formed placement projection.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [X_type [B_type p_type]].
  destruct (relative_one_projected_fields_typed (var i) B p Sigma (sg_ctx es ++ Gamma)
    checked X_type B_type p_type) as [field_type base_type].
  unfold append_relative_one, relative_one_projected_type, relative_one_projected_hom, diagonal_compared_hom.
  eapply (iterated_diagonal_comparison_fields_formed Sigma Gamma es i B p 3 1).
  - exact checked.
  - exact formed.
  - exact placement.
  - exact projection.
  - repeat constructor.
  - discriminate.
  - exact field_type.
  - exact base_type.
Qed.
