(* Select the coordinate of a right cone used by the carrier projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationSubstitution LiftRenaming PlacesAmbientSyntax TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightCoordinate
  ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiRightRestrictionTotalCoordinate LastMapNaturalitySubstitution.
Import ListNotations.

Local Lemma right_total_beta_substitution f variance side E X p T u a ell W t z m k r :
  sub f (right_total_beta variance side E X p T u a ell W t z m k r) =
  right_total_beta variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f a) (sub f ell)
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  pose proof (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (width & _).
  unfold right_total_beta.
  rewrite natural_last_map_substitution by (rewrite width; simpl; repeat constructor).
  rewrite LiftRenaming.gens_substitution, LiftRenaming.lifts_substitution, FibrationSubstitution.rsg_substitution, width.
  change (sub (up_sub 6 f) (var 3)) with (up_sub 6 f 3).
  now rewrite PlacesAmbientSyntax.up_sub_keeps by repeat constructor.
Qed.
Local Lemma right_total_coordinate_typed variance side E X p T u a ell Sigma Gamma :
  signature_over Sigma Gamma Last (entries (Rsg variance side E X p T u a ell)) ->
  derivable Sigma (j_tm Gamma (gen (Rsg variance side E X p T u a ell) 2)
    (mapT (gen (Rsg variance side E X p T u a ell) 0) E)).
Proof.
  intro signed.
  set (R := Rsg variance side E X p T u a ell).
  pose proof (generated_structure_typed Sigma Gamma Last (entries R) signed) as generated.
  assert (shape : Sg Last (entries R) = R) by (unfold R; rewrite right_cone_shape; reflexivity).
  rewrite shape in generated.
  assert (width : sg_size R = 6) by (unfold R; apply (Logic.proj1 (ChiRightRestrictionNaturality.right_cone_widths _ _ _ _ _ _ _ _ _))).
  unfold gens in generated. rewrite width in generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u a ell (gen R 0) (gen R 1) (gen R 2)
    (gen R 3) (gen R 4) (gen R 5) generated) as [left _].
  destruct (read_left_cone Sigma Gamma variance side E T u (gen R 0) (gen R 1) (gen R 2) (gen R 3) left)
    as (_ & _ & total & _).
  exact total.
Qed.

Definition coordinate_type (first : bool) (T E : tm) := if first then T else E.
Definition coordinate_index (first : bool) := if first then 1 else 2.
Definition coordinate_value := coordinate_type.
Definition selected_beta (first : bool) v s E X p T u a ell W h z m k r :=
  if first then ChiRightCoordinate.right_coordinate_beta v s E X p T u a ell W h z m k r
  else right_total_beta v s E X p T u a ell W h z m k r.
Lemma selected_beta_substitution f first v s E X p T u a ell W h z m k r :
  sub f (selected_beta first v s E X p T u a ell W h z m k r) =
  selected_beta first v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f a) (sub f ell)
    (sub f W) (sub f h) (sub f z) (sub f m) (sub f k) (sub f r).
Proof. unfold selected_beta; destruct first; [apply ChiRightCoordinate.right_coordinate_beta_substitution|apply right_total_beta_substitution]. Qed.

Lemma selected_projection_typed first v s E X p T u a ell Σ Γ :
  let R := Rsg v s E X p T u a ell in
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_tm Γ (gen R (coordinate_index first)) (mapT (gen R 0) (coordinate_type first T E))).
Proof. cbv zeta. destruct first; [apply ChiRightCoordinate.right_coordinate_typed|apply right_total_coordinate_typed]. Qed.
Lemma wk_coordinate n first T E :
  wk n (coordinate_type first T E) = coordinate_type first (wk n T) (wk n E).
Proof. destruct first; reflexivity. Qed.
