(* Substitute ambient terms in a natural map from the first carrier. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import NamedTermSubstitution PasteSubstitution PlacesAmbientSyntax SourceSubstitution StructureSourceSubstitution.
From CaTTExp.Derived Require Import LastMapNaturality.
Import ListNotations.

Local Lemma first_structure_substitution f P sigma :
  0 < sg_size P -> length sigma = sg_size P ->
  sub f (LastMapNaturalitySyntax.first_structure P sigma) =
  LastMapNaturalitySyntax.first_structure (sub_sg f P) (sub_args f sigma).
Proof.
  intros positive size. unfold LastMapNaturalitySyntax.first_structure, sub_args.
  rewrite substituted_signature_entry_size.
  rewrite (@nth_indep tm (map (sub f) sigma) (sg_size P - 1) (var 0) (sub f (var 0))) by (rewrite length_map; lia).
  symmetry. apply map_nth.
Qed.

Local Lemma natural_map_type_substitution f P sigma U F :
  0 < sg_size P -> length sigma = sg_size P ->
  sub_ty (up_sub (sg_size P + sg_mor P) f) (LastMapNaturalitySyntax.natural_map_type P sigma U F) =
  LastMapNaturalitySyntax.natural_map_type (sub_sg f P) (sub_args f sigma) (sub f U)
    (sub (up_sub (sg_size P) f) F).
Proof.
  intros positive size. unfold LastMapNaturalitySyntax.natural_map_type, LastMapNaturalitySyntax.natural_width. cbv zeta.
  rewrite substituted_signature_entry_size, substituted_signature_mor_size, subst_eqm, subst_thenm.
  rewrite !sub_wk_ambient, first_structure_substitution by assumption.
  rewrite subst_instantiated_source, size.
  assert (body : sub (up_sub (sg_size P + sg_mor P) f) (wk (sg_mor P) F) =
      wk (sg_mor P) (sub (up_sub (sg_size P) f) F)).
  { rewrite Nat.add_comm. apply sub_wk_across. }
  rewrite body.
  change (sub (up_sub (sg_size P + sg_mor P) f) (var (sg_size P + sg_mor P - 1)))
    with (up_sub (sg_size P + sg_mor P) f (sg_size P + sg_mor P - 1)).
  change (sub (up_sub (sg_size P + sg_mor P) f) (var (sg_mor P - 1)))
    with (up_sub (sg_size P + sg_mor P) f (sg_mor P - 1)).
  now rewrite !up_sub_keeps by lia.
Qed.

Theorem natural_last_map_substitution f P sigma tau h U F :
  0 < sg_size P -> length sigma = sg_size P ->
  sub f (natural_last_map P sigma tau h U F) =
  natural_last_map (sub_sg f P) (sub_args f sigma) (sub_args f tau) (sub_args f h)
    (sub f U) (sub (up_sub (sg_size P) f) F).
Proof.
  intros positive size. unfold natural_last_map.
  rewrite subst_mor_con, natural_map_type_substitution by assumption.
  rewrite subst_unit_l, first_structure_substitution by assumption.
  now rewrite subst_instantiated_source, size, subst_args_app.
Qed.
