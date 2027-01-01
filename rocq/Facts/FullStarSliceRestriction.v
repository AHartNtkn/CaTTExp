(* The ordinary full-carrier expansion does not add Core projection fields. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import FullStarClassifierCovariance FullStarDeclarations FullStarFillerComparison
  FullStarSourceRecords PlacesAmbientCommaShape PlacesAmbientSyntax RelativePlaceLookup.
Import ListNotations.

Local Lemma sliced_over_cell_tail hid Z vis es w c inverse record :
  sliced hid Z vis (over_cell w c inverse record :: es) -> sliced hid Z vis es.
Proof.
  intro annotated. inversion annotated; subst; try contradiction; try assumption.
  all: match goal with
  | H : over_cell _ _ _ _ = proj _ \/ _ |- _ =>
      destruct H as [wrong | [r wrong]]; discriminate
  end.
Qed.

Local Lemma sliced_field_after_over_cell_tail hid Z vis es A r w c inverse record :
  sliced hid Z vis (field A r :: over_cell w c inverse record :: es) ->
  sliced hid Z vis (over_cell w c inverse record :: es).
Proof. intro formed. inversion formed; subst; try contradiction; assumption. Qed.

Local Lemma sliced_directed_field_has_fixed_target hid Z vis es W i g a b r :
  sliced hid Z vis (field (cell To g (maps [W] (var i)) a b) r :: es) ->
  fixed_in (es ++ vis) hid (var i).
Proof.
  intro formed. inversion formed; subst; try contradiction.
  all: first
    [ match goal with
      | H : field (cell To _ _ _ _) _ = proj _ \/ _ |- _ =>
          destruct H as [wrong | [r' wrong]]; discriminate
      end
    | match goal with
      | base : base_type (cell To _ _ _ _) = (_,_) |- _ =>
          injection base as <- <-; assumption
      end
    | match goal with
      | H : eqT _ _ _ = cell To _ _ _ _ |- _ => unfold eqT, eq_ in H; discriminate
      | H : cell To _ _ _ _ = eqT _ _ _ |- _ => unfold eqT, eq_ in H; discriminate
      end ].
Qed.

Theorem full_star_ordinary_expansion_not_sliced hid Z vis es i v s G filled :
  el_of es i = Some (Fam v s G) ->
  full_star_chosen_entries es i = Some filled ->
  ~ sliced hid Z vis filled.
Proof.
  intros lookup entries sliced_filled.
  unfold full_star_chosen_entries in entries. rewrite lookup in entries.
  destruct (full_star_chosen_arrow es i) as [chosen|] eqn:arrow; [|discriminate].
  injection entries as <-.
  unfold full_star_chosen_filler in sliced_filled. cbv beta iota zeta in sliced_filled.
  destruct (full_star_filler_value v s G (var i) 3 (var 2) (var 1) (var 0)) as [w c].
  cbv beta iota zeta in sliced_filled. unfold full_star_comparison_annotation in sliced_filled.
  apply sliced_over_cell_tail in sliced_filled.
  unfold full_star_chosen_arrow in arrow. rewrite lookup in arrow.
  cbv beta iota zeta delta [family_sign] in arrow.
  lazymatch type of arrow with
  | context[full_star_classifier_value ?P ?X ?F] => destruct (full_star_classifier_value P X F)
  end.
  cbv beta iota zeta in arrow. injection arrow as <-.
  cbn [record] in sliced_filled.
  apply sliced_field_after_over_cell_tail, sliced_over_cell_tail in sliced_filled.
  apply sliced_directed_field_has_fixed_target in sliced_filled.
  eapply protected_variable_not_fixed; [|exact sliced_filled].
  pose proof (FullStarClassifierCovariance.el_carrier_bound es i (Fam v s G) lookup) as carrier.
  apply carrier_at_inside in carrier. rewrite !total_entry_size_app. lia.
Qed.
