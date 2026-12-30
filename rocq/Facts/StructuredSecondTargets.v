(* The actual base of the second component of a full value row. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import BasedOrdinaryFormation MorphismAtomScope PartSourceArity PlacesAmbientSyntax SignaturePartsSubstitution RelativePlacementTransport SignatureScope RenamingSyntax
  SourceSubstitution StructureSourceSubstitution StructuredValueInputs Substitution.
Import ListNotations.

Lemma eq_snd_over_keeps_weakened_base a b W Y :
  base_of (view (pS b)) = Some ([wk 1 W], wk 1 Y) ->
  base_of (view (eq_snd_over a b)) = Some ([wk 1 W], wk 1 Y).
Proof.
  intro base.
  assert (interchange : forall t x, sub (at_ [t]) (ren (wk_in 1 1) (wk 1 x)) = wk 1 x).
  {
    intros t x. unfold wk_in. rewrite ren_tm_as_sub.
    rewrite <- (SourceSubstitution.sub_agree (wk 1 x) _ _ (up_sub_ren_as_sub 1 (Nat.add 1))).
    rewrite sub_wk_ambient, <- wk_as_sub.
    change (sub (at_ [t]) (wk (length [t]) (wk 1 x)) = wk 1 x).
    apply SourceSubstitution.subst_args_cancel_wk.
  }
  unfold eq_snd_over, eq_snd. rewrite eqT_base, substituted_hom_base.
  cbn [wk_pair pS]. rewrite renamed_hom_base, base.
  cbn [map option_map fst snd sub_args]. now rewrite !interchange.
Qed.

Local Lemma end_comparison_keeps_base T S_ W Y a b c d :
  base_type S_ = ([wk 1 W], wk 1 Y) -> of_maps S_ ->
  of_maps (eq_snd_over (Pair T S_ a b) (Pair T S_ c d)) /\
  base_type (eq_snd_over (Pair T S_ a b) (Pair T S_ c d)) = ([wk 1 W], wk 1 Y).
Proof.
  intros base maps.
  set (B := eq_snd_over (Pair T S_ a b) (Pair T S_ c d)).
  assert (shape : base_of (view B) = Some ([wk 1 W], wk 1 Y)).
  { unfold B. apply eq_snd_over_keeps_weakened_base. cbn [pS]. now rewrite map_type_base, base. }
  assert (based : of_maps B).
  { clear -shape. induction B; cbn [view base_of of_maps] in *; try discriminate; auto. }
  split; [exact based|]. rewrite map_type_base in shape by exact based. now injection shape.
Qed.

Local Lemma second_boundary_keeps_base bs T S_ W Y :
  of_maps S_ -> base_type S_ = ([wk 1 W], wk 1 Y) ->
  let B := snd (star_boundary_types T S_ bs) in
  of_maps B /\ base_type B = ([wk 1 W], wk 1 Y).
Proof.
  revert bs T S_. fix IH 1.
  intros [|[t u] [|[t' u'] bs]] T S_ maps base; try now split.
  cbn [star_boundary_types]. apply IH.
  - exact (Logic.proj1 (end_comparison_keeps_base T S_ W Y t u t' u' base maps)).
  - exact (Logic.proj2 (end_comparison_keeps_base T S_ W Y t u t' u' base maps)).
Qed.

Local Lemma el_lookup_carrier_is_place es i F :
  el_of es i = Some F -> is_place es i.
Proof.
  unfold el_of, is_place, comp_index.
  destruct (locate es i) as [[[[latest e] older] j]|] eqn:at_i; [|discriminate].
  destruct latest as [|entry latest]; [discriminate|].
  destruct entry; try discriminate.
  - destruct latest as [|entry latest]; [discriminate|].
    destruct entry; try discriminate. destruct e; discriminate.
  - destruct e; discriminate.
Qed.

Theorem full_value_second_base es e w r {bz} :
  entry_ok AnySignature [] [] bz es e ->
  value_entry e -> mor_size e = 2 ->
  part_sources es e 0 = [of_value w r] ->
  let A := part_ty es e 1 in
  of_maps A /\ fst (base_type A) = [wk 1 (val_total w)] /\ cov (cut e 1 es) [] None (snd (base_type A)).
Proof.
  intros placement row full sources A.
  inversion placement; subst; cbn [value_entry mor_size] in *; try contradiction; try discriminate.
  - cbn [part_sources] in sources. rewrite wk_value_zero in sources. injection sources as value rec. subst r0.
    subst w0. rewrite app_nil_r in *.
    assert (value_placed : star_term es [] bz w) by assumption.
    destruct (star_term_weakened_projections es [] bz w value_placed 1) as (total & _ & _).
    unfold A. cbn [part_ty]. destruct (declared es) as [[B R] j] eqn:syntax.
    match goal with declaration : B = _ /\ _ |- _ => destruct declaration as [-> lookup] end.
    cbn [target_of view output]. split; [exact I|].
    split; [change ([val_total (wkv 1 w)] = [wk 1 (val_total w)]); exact (f_equal (fun t => [t]) total)|].
    change (cov (over_value_first w r :: es) [] None (var (X + 1))).
    replace (X + 1) with (1 + X) by lia.
    apply (covariance_after_prefix [over_value_first w r] es (var X)).
    apply cov_carrier. exact (el_lookup_carrier_is_place _ _ _ lookup).
  - cbn [part_sources] in sources. rewrite wk_value_zero in sources. injection sources as value rec. subst r0.
    rewrite app_nil_r in *.
    assert (source_cov : cov es [] bz (val_source (fst (star_ends F G)))).
    { unfold star_ends. destruct (star_sign F G); cbn [fst snd];
      [|match goal with same : val_source F = val_source G |- _ => rewrite <- same end];
        match goal with guard : AnySignature <> LastOnly -> _ |- _ => apply guard; discriminate end. }
    assert (value_placed : star_term es [] bz w).
    {
      assert (value_placed : star_term es [] bz (fst (star_ends F G)))
        by (unfold star_ends; now destruct (star_sign F G)).
      now rewrite value in value_placed.
    }
    rewrite value in source_cov.
    unfold A. cbn [part_ty]. unfold star_types.
    destruct (star_ends F G) as [start finish]. cbn [fst] in value. subst start.
    destruct (star_term_weakened_projections es [] bz w value_placed 1) as (base_total & _ & base_source).
    change (let B := snd (star_boundary_types (maps [val_total w] (val_total finish))
        (eqT (maps [val_total (wkv 1 w)] (val_source (wkv 1 w)))
           (thenm (val_total (wkv 1 w)) (val_total (wkv 1 finish))
             (val_source (wkv 1 w)) (var 0) (val_map (wkv 1 finish)))
           (val_map (wkv 1 w))) bs) in of_maps B /\ fst (base_type B) = [wk 1 (val_total w)] /\
      cov (cut (star_cell k F G r bs) 1 es) [] None (snd (base_type B))).
    rewrite base_source, base_total. cbv zeta.
    match goal with
    | |- of_maps (snd (star_boundary_types ?T ?S ?bs)) /\ _ =>
      destruct (second_boundary_keeps_base bs T S (val_total w) (val_source w) I eq_refl)
        as [maps base]
    end.
    rewrite base. split; [exact maps|]. split; [reflexivity|].
    apply (covariance_after_prefix [first_part (star_cell k F G r bs)] es
      (val_source w)); now apply (covariance_without_base es bz).
Qed.


Theorem full_structured_second_base es e Z P r {bz} :
  entry_ok AnySignature [] [] bz es e ->
  value_entry e -> mor_size e = 2 ->
  part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  let A := part_ty es e 1 in
  of_maps A /\ fst (base_type A) = [wk 1 (gen P 0)] /\ cov (cut e 1 es) [] None (snd (base_type A)).
Proof. exact (full_value_second_base es e (structure Z P) (Some r) (bz := bz)). Qed.
