(* Placement of a value in the generic morphism frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient OrdinaryMorphismFormation PlacesAmbientFrame PlacesAmbientSyntax RelativePlaceLookup RelativePlacementFrame
  RecordedSignatureSyntax RelativePlacementTransport RelativePlacementViews RuleWidths SignatureContextSubstitution SignatureScope
  SourceSubstitution StructureSourceSubstitution StructuredValueInputs Substitution.
Import ListNotations.

Theorem star_term_after_prefix pad es {bz} w :
  star_term es [] bz w ->
  star_term (pad ++ es) [] bz (wk_value (total entry_size pad) w).
Proof.
  intro placed.
  apply (star_term_after_replacing_prefix_at_base [] pad es).
  change (star_term es [] bz (wkv 0 w)).
  now rewrite wk_value_zero.
Qed.

Theorem star_term_after_morphism_dummies es w :
  star_term es [] None w ->
  star_term (dummies (total mor_size es) ++ es) [] None (wk_value (total mor_size es) w).
Proof.
  intro placed.
  pose proof (star_term_after_prefix (dummies (total mor_size es)) es w placed) as shifted.
  now rewrite morphism_dummies_width in shifted.
Qed.

Theorem structured_generic_value_placement es w :
  star_term es [] None w ->
  let n := total entry_size es in let m := total mor_size es in
  star_term (dummies m ++ es) [] None
    (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w).
Proof.
  intros placed n m.
  pose proof (star_term_after_morphism_dummies es w placed) as generic.
  replace (sub_value (fun i => if i <? n then var (m + i) else var (i + m)) w) with (wk_value m w).
  - exact generic.
  - unfold wk_value. rewrite ren_value_as_sub.
    apply PlacesAmbientFrame.sub_value_everywhere. intro i. destruct (i <? n); [reflexivity|].
    now rewrite Nat.add_comm.
Qed.

Theorem fixed_structured_value_placement_in_frame es w :
  star_term [] [] None w ->
  let n := total entry_size es in let m := total mor_size es in
  star_term (dummies m ++ es) [] None (wk_value (n + m) w).
Proof.
  intros placed n m.
  pose proof (star_term_after_prefix (dummies m ++ es) [] w placed) as weakened.
  rewrite app_nil_r, total_entry_size_app, morphism_dummies_width in weakened.
  fold n in weakened. now rewrite Nat.add_comm in weakened.
Qed.
