(* The first map of a right cone is preserved by a carrier lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationSubstitution JudgmentPresentations LiftRenaming PlacesAmbientSyntax SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeTopChange
  ChiRightConeTyping ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiSourceChange
  LastMapNaturality LastMapNaturalitySubstitution LastRelativeMapNaturality.
Import ListNotations.
(* Keep signature operations shared while unfolding the local frame. *)
Local Strategy 1000 [sg_ctx entries].
Local Abbreviation v := var.

Section FirstCoordinate.
Context (variance : sign) (side : side) (E X p T u u' a : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' a).
Local Definition frame := sg_ctx (entries R).

Local Lemma coordinate_frame_typed Sigma Gamma :
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 4) (mapT (v 5) (wk 6 T))).
Proof.
  intro context.
  replace (wk 6 T) with (wk 5 (wk 1 T)) by now rewrite wk_add.
  change (derivable Sigma (j_tm (frame ++ Gamma) (v 4) (wk_ty 5 (mapT (v 0) (wk 1 T))))).
  apply variable_derivable; [exact context|].
  unfold frame. rewrite right_cone_context_shape, ChiSourceChange.left_chi_shape.
  reflexivity.
Qed.

Lemma right_coordinate_typed Sigma Gamma :
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_tm Gamma (gen R 1) (mapT (gen R 0) T)).
Proof.
  intro signed.
  pose proof (generated_structure_typed Sigma Gamma Last _ signed) as args.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as (width & _).
  change (derivable Sigma (j_args Gamma (gens R) frame)) in args.
  unfold gens in args. rewrite width in args.
  change (derivable Sigma (j_args Gamma [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0] frame)) in args.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' a (gen R 0) (gen R 1)
    (gen R 2) (gen R 3) (gen R 4) (gen R 5) args) as (source & _ & _).
  exact (Logic.proj1 (Logic.proj2 (read_left_cone Sigma Gamma variance side E T u _ _ _ _ source))).
Qed.

Definition right_coordinate_beta W t z m k r :=
  let args := [r; k; m; z; t; W] in natural_last_map R args (gens R) (lifts R args 6) T (v 4).

Theorem right_coordinate_beta_typed Sigma Gamma W t z m k r :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma T star) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (right_coordinate_beta W t z m k r)
    (eqm W T (thenm W (gen R 0) T (lft R [r; k; m; z; t; W] 0) (gen R 1)) t)).
Proof.
  intros registry T_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' a W t z m k r fields) as (source & _ & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (_ & t_type & _ & _).
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries R)) signature) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  pose proof (coordinate_frame_typed Sigma Gamma context) as relative.
  destruct (right_cone_carrier_shape variance side E X p T u u' a) as (shape & _).
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' a) as (width & mor_width).
  set (args := [r; k; m; z; t; W]).
  pose proof (last_relative_map_naturality (firstn 5 (entries R)) Sigma Gamma args T (v 4) registry) as natural.
  cbv zeta in natural. rewrite shape, width, mor_width in natural.
  pose proof (natural (right_cone_operations variance side E X p T u u' a) signature fields T_type t_type relative) as beta.
  assert (generators : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0])
    by (unfold gens; now rewrite width).
  rewrite generators in beta. unfold args in beta.
  unfold right_coordinate_beta. cbv zeta. rewrite generators. exact beta.
Qed.
End FirstCoordinate.

Lemma right_coordinate_beta_substitution f variance side E X p T u a ell W t z m k r :
  sub f (right_coordinate_beta variance side E X p T u a ell W t z m k r) =
  right_coordinate_beta variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f a) (sub f ell)
    (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  pose proof (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u a ell) as (width & _).
  unfold right_coordinate_beta.
  rewrite natural_last_map_substitution by (rewrite width; simpl; repeat constructor).
  rewrite LiftRenaming.gens_substitution, LiftRenaming.lifts_substitution, rsg_substitution, width.
  change (sub (up_sub 6 f) (v 4)) with (up_sub 6 f 4).
  now rewrite PlacesAmbientSyntax.up_sub_keeps by repeat constructor.
Qed.
