(* The natural first map agrees with the canonical left-cone projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution FibrationCommaFormation FibrationSubstitution LiftRenaming PlacesAmbientSyntax
  PullbackConeComparison Presupposition RunSound PasteSubstitution SourceSubstitution SubstitutionJudgment TermFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiLeftCoordinates ChiLeftCoordinateIdentity LastMapNaturality LastMapNaturalitySubstitution LastMorphismFrameComputation ChiSourceChange.
Import ListNotations.
Local Abbreviation v := var.

Local Definition frame variance side := tel_ctx
  [star; star; mapT (v 0) (v 1); star; mapT (v 3) (v 0); mapT (v 3) (v 1);
   arrv variance side (v 3) (v 1) (thenm (v 3) (v 0) (v 1) (v 4) (v 2)) (v 5)].
Local Definition frame_typed variance side : derivable [] (j_ctx (frame variance side)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  destruct variance, side; apply (run_sound [] 24 [] _ empty); vm_compute; reflexivity.
Qed.

Section Projection.
Context (variance : sign) (side : side) (E T a W t z m : tm).
Local Definition L := Lsg variance side T E a.
Local Definition args := [m; z; t; W].
Local Definition carried := lft L args 0.
Local Definition natural := natural_last_map L args (gens L) (lifts L args 4) T (v 2).
Local Definition canonical := left_coordinate_beta variance side E T a true W t z m.
Local Definition carried_coordinate := thenm W (gen L 0) T carried (gen L 1).

Local Definition canonical_in_frame :=
  let W' := wk 8 W in let T' := wk 8 T in let t' := wk 8 t in
  let part := ChiLeftCoordinateIdentity.part T' W' t' in let inputs := [v 3; v 7] in
  unary_map_span W' T' (carried_ part inputs) (thenm W' (v 7) T' (v 3) (v 6)) t'
    (v 2) (drop_ part inputs).
Local Definition map_motive := LastMapNaturalitySyntax.natural_map_type L args T (v 2).
Local Definition natural_in_frame :=
  morphism_contraction_in_frame L args map_motive (unit_l W T t).
Local Definition motive :=
  eqq (wk 8 W) (wk 8 T) (thenm (wk 8 W) (v 7) (wk 8 T) (v 3) (v 6)) (wk 8 t)
    natural_in_frame canonical_in_frame.
Local Definition ambient_identity := thenm W W T (id_ob W) t.
Local Definition center :=
  PullbackConeComparison.square_chain W T ambient_identity t
    (natural_last_map_identity L args T (v 2)) (unit_l W T t) (ChiLeftCoordinateIdentity.canonical T W t)
    (natural_last_map_identity_computation L args T (v 2)) (ChiLeftCoordinateIdentity.proof T W t).
Local Definition comparison_template :=
  con (ordinary_motive (eMor L args)) motive center (lifts L args 4 ++ gens L).
Definition left_canonical_coordinate_comparison_type := eqq W T carried_coordinate t natural canonical.
End Projection.

Local Lemma template_typed variance side :
  derivable [] (j_tm (frame variance side)
    (comparison_template variance side (v 5) (v 6) (v 4) (v 3) (v 2) (v 1) (v 0))
    (left_canonical_coordinate_comparison_type variance side (v 5) (v 6) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  pose proof (frame_typed variance side) as context.
  destruct variance, side;
    apply (run_at_sound [] 70 100 _ _ context); vm_compute; reflexivity.
Qed.

Definition left_canonical_coordinate_comparison variance side E T a W t z m :=
  (comparison_template variance side (v 5) (v 6) (v 4) (v 3) (v 2) (v 1) (v 0))[! [m; z; t; W; a; E; T]].

Local Lemma comparison_type_substitution f variance side E T a W t z m :
  sub_ty f (left_canonical_coordinate_comparison_type variance side E T a W t z m) =
  left_canonical_coordinate_comparison_type variance side (sub f E) (sub f T) (sub f a)
    (sub f W) (sub f t) (sub f z) (sub f m).
Proof.
  unfold left_canonical_coordinate_comparison_type, carried_coordinate, carried, natural, canonical, L, args.
  rewrite subst_eqq, subst_thenm.
  change (sub f (gen (Lsg variance side T E a) 0)) with (gen (sub_sg f (Lsg variance side T E a)) 0).
  change (sub f (gen (Lsg variance side T E a) 1)) with (gen (sub_sg f (Lsg variance side T E a)) 1).
  change (sub f (lft (Lsg variance side T E a) [m; z; t; W] 0))
    with (lft (sub_sg f (Lsg variance side T E a)) [sub f m; sub f z; sub f t; sub f W] 0).
  assert (width : sg_size (Lsg variance side T E a) = 4) by now rewrite ChiSourceChange.left_chi_shape.
  rewrite natural_last_map_substitution by (rewrite width; simpl; lia).
  rewrite LiftRenaming.gens_substitution, LiftRenaming.lifts_substitution, !lsg_substitution, width.
  change (sub (up_sub 4 f) (v 2)) with (up_sub 4 f 2).
  rewrite PlacesAmbientSyntax.up_sub_keeps by lia.
  unfold left_coordinate_beta.
  change (sub f (cone_beta (Lsg variance side T E a) [m; z; t; W] 1))
    with (sub f (cone_beta (comma_sg variance side T E a) [m; z; t; W] 1)).
  rewrite FibrationCommaFormation.first_beta_substitution by reflexivity.
  reflexivity.
Qed.

Theorem left_canonical_coordinate_comparison_typed Sigma Gamma variance side E T a W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_args Gamma [m; z; t; W] (sg_ctx (entries (Lsg variance side T E a)))) ->
  derivable Sigma (j_tm Gamma (left_canonical_coordinate_comparison variance side E T a W t z m)
    (left_canonical_coordinate_comparison_type variance side E T a W t z m)).
Proof.
  intros registry E_type T_type a_type fields.
  destruct (read_left_cone Sigma Gamma variance side E T a W t z m fields)
    as (W_type & t_type & z_type & m_type).
  pose proof (derivable_registry_extension [] Sigma _ (template_typed variance side)) as template.
  set (args := [m; z; t; W; a; E; T]).
  assert (substitution : derivable Sigma (j_sub Gamma args (frame variance side))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold frame, args. destruct variance, side;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ T_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ substitution template) as result.
  now rewrite comparison_type_substitution in result.
Qed.
