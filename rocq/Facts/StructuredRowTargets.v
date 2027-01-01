(* The first component of a value-bearing row has a covariant target. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NamedScope BasedOrdinaryFormation BasedSourceActions PartSourceArity PlacesAmbientFamilies PlacesAmbientSyntax SignaturePrefixes
  SourceMap SourceSubstitution StructuredValueInputs.
Import ListNotations.

Local Lemma el_block_total_is_place later es v s :
  is_place (later ++ el v s :: es) (total entry_size later + (fib_size - 1)).
Proof.
  unfold is_place. change (source_comp_index (later ++ el v s :: es)
    (var (total entry_size later + (fib_size - 1))) <> None).
  rewrite BasedSourceActions.computed_el_object_index. discriminate.
Qed.

Local Lemma first_family_part_of_variables i :
  part_of (vs i fib_size) 0 = var (i + (fib_size - 1)).
Proof.
  unfold part_of, vs.
  change (nth 7 (map var (seq i 8)) (var 0) = var (i + 7)).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Lemma el_lookup_total_is_place es i F :
  el_of es i = Some F -> exists j, fam_total F = var j /\ is_place es j.
Proof.
  unfold el_of, locate.
  destruct (locate_ [] es i) as [[[[later e] older] slot]|] eqn:at_i; [|discriminate].
  destruct later as [|companion later]; [discriminate|].
  destruct companion as [|B|v s| | | | | | | |]; try discriminate.
  - destruct later as [|other later]; [discriminate|].
    destruct other as [| |v s| | | | | | | |]; try discriminate.
    destruct e; try discriminate.
    intros family. injection family as <-.
    destruct (locate_decomposition _ _ _ _ _ _ _ at_i) as (layout & within & position).
    cbn [entry_size] in within. replace slot with 0 in position by lia.
    cbn [total entry_size rev app Nat.add] in layout, position.
    rewrite <- !app_assoc in layout. cbn [app] in layout. subst es.
    rewrite <- (reversed_entry_width later) in position.
    cbn [fam_total]. rewrite first_family_part_of_variables.
    replace (i - 1 - fib_size) with (total entry_size (rev later)) by (unfold fib_size in *; lia).
    eexists. split; [reflexivity|apply el_block_total_is_place].
  - destruct e; try discriminate.
    intros family. injection family as <-.
    destruct (locate_decomposition _ _ _ _ _ _ _ at_i) as (layout & within & position).
    cbn [entry_size] in within. replace slot with 0 in position by lia.
    cbn [total entry_size rev app Nat.add] in layout, position.
    rewrite <- app_assoc in layout. cbn [app] in layout. subst es.
    rewrite <- (reversed_entry_width later) in position.
    cbn [fam_total]. rewrite first_family_part_of_variables.
    replace (i - fib_size) with (total entry_size (rev later)) by lia.
    eexists. split; [reflexivity|apply el_block_total_is_place].
Qed.

Local Lemma el_target_covariant es i F :
  el_of es i = Some F -> cov es [] None (fam_total (wk_fam 0 F)).
Proof.
  intro lookup.
  destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ lookup) as (v & s & k & -> & _).
  assert (zero : wk_fam 0 (Fam v s (vs k fib_size)) = Fam v s (vs k fib_size)).
  {
    change (Fam v s (map (wk 0) (vs k fib_size)) = Fam v s (vs k fib_size)).
    reflexivity.
  }
  rewrite zero. destruct (el_lookup_total_is_place _ _ _ lookup) as (j & -> & point).
  now apply cov_carrier.
Qed.

Local Lemma map_base_view A Xs X :
  base_of (view A) = Some (Xs, X) -> base_type A = (Xs, X).
Proof.
  intro shape. assert (maps : of_maps A).
  { induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in shape by exact maps. now injection shape.
Qed.

Local Lemma star_first_value_target F G bs :
  snd (base_type (star_first_type F G bs)) = val_total (snd (star_ends F G)).
Proof.
  unfold star_first_type. destruct (star_ends F G) as [start finish]. cbn [snd].
  enough (base : base_of (view (fold_left (fun T ab => eqT T (fst ab) (snd ab)) bs
    (maps [val_total start] (val_total finish)))) = Some ([val_total start], val_total finish)).
  { now rewrite (map_base_view _ _ _ base). }
  assert (initial : base_of (view (maps [val_total start] (val_total finish))) = Some ([val_total start], val_total finish))
    by reflexivity.
  revert initial. generalize (maps [val_total start] (val_total finish)) as A.
  induction bs as [|[t u] bs IH]; intros A base; [exact base|].
  cbn [fold_left]. apply IH. now rewrite eqT_base.
Qed.

Theorem initial_value_row_target_covariant es e {bz} :
  entry_ok AnySignature [] [] bz es e -> value_entry e ->
  cov es [] None (snd (base_type (part_ty es e 0))).
Proof.
  intros placed value.
  inversion placed; subst; cbn [value_entry] in *; try contradiction; rewrite app_nil_r in *.
  - cbn [part_ty]. destruct (declared es) as [[A R] o] eqn:syntax.
    match goal with declaration : A = _ /\ _ |- _ => destruct declaration as [-> lookup] end.
    unfold target_fam. cbn [base_type snd target_of view output].
    change (cov es [] None (fam_total (wk_fam 0 (match el_of es X with Some F => F | None => no_fam end)))).
    rewrite lookup. now apply el_target_covariant with X.
  - rewrite <- first_part_type. cbn [first_part part_ty].
    rewrite star_first_value_target. now apply (covariance_without_base es bz).
  - cbn [part_ty]. destruct (declared es) as [[A R] o] eqn:syntax.
    match goal with declaration : A = _ /\ _ |- _ => destruct declaration as [-> lookup] end.
    unfold target_fam. cbn [base_type snd target_of view output].
    change (cov es [] None (fam_total (wk_fam 0 (match el_of es X with Some F => F | None => no_fam end)))).
    rewrite lookup. now apply el_target_covariant with X.
  - cbn [part_ty]. rewrite star_first_value_target. now apply (covariance_without_base es bz).
Qed.
