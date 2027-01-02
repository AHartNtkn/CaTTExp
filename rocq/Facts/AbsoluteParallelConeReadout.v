(* The lift comparison of a recorded unary carrier field has no face-depth bound. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveDiagonalComparison AbsolutePositiveSectionCandidate CarrierConeLiftReadout CarrierSourceFormation ConePartsSubstitution ConeSubstitution ContractionReflexivityTyping
  SubstitutionJudgment FieldMorphismComputation LiftRenaming MorphismPrefixFormation PullbackMorphismFormation RuleWidths.
Import ListNotations.
Local Definition fields := CarrierConeLiftReadout.fields.

Local Lemma carrier_field_morphism_comparison newer arguments later A Z x σ y τ h :
  length arguments = length newer ->
  cone_ones (later ++ [carrier]) σ = one_mor Last (later ++ [carrier]) σ ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let P := Sg Last (newer ++ field A [Some 1] :: es) in
  let H := pre (last σ (var 0)) (last h (var 0)) (Cel (view (A[^ τ])) y) in
  comp_at self_pull Last es (atom_of A [Some 1]) σ τ h (one_mor Last es σ) x y =
  eqT (ty_of (hom_of H)) (carried_ (part_at P (arguments ++ x :: σ) (length es)) (h ++ τ)) (term H).
Proof.
  intros arguments_size shape base σ_size h_size es P H.
  unfold comp_at. unfold P.
  rewrite part_at_from_suffix by exact arguments_size.
  assert (along_eq : along self_pull Last es (atom_of A [Some 1]) σ τ h (one_mor Last es σ) y = H).
  { now apply along_from_carrier with (Z := Z). }
  rewrite along_eq. f_equal.
  assert (σ_width : length σ = total entry_size es).
  { unfold es. rewrite carrier_signature_width. cbn [entry_size]. lia. }
  unfold part_at.
  change (length (entries (Sg Last (field A [Some 1] :: es)))) with (S (length es)).
  replace (S (length es) - length es) with 1 by lia.
  cbn [entries Nat.sub nth skipn carried_].
  fold es in shape.
  rewrite shape.
  assert (atom : atom_of A [Some 1] = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold atom_of, inputs. now rewrite base. }
  rewrite atom.
  exact (PullbackMorphismFormation.unary_carried_self self_pull no_self es A (var (total entry_size later)) (Some 1) σ τ h x).
Qed.

Lemma carrier_field_lift_component_shape newer A later Z arguments x sigma incoming y tau i :
  length arguments = length newer ->
  length incoming = length newer ->
  cone_ones (later ++ [carrier]) sigma = one_mor Last (later ++ [carrier]) sigma ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length sigma = S (total entry_size later) ->
  let tail := later ++ [carrier] in
  let P := Sg Last (fields newer ++ field A [Some 1] :: tail) in
  let source := arguments ++ x :: sigma in
  let h := lifts P source i in
  i = total mor_size tail ->
  gens P = incoming ++ y :: tau ->
  let precomposed := pre (last sigma (var 0)) (last h (var 0)) (Cel (view (A[^tau])) y) in
  lift_result_type P source i =
    eqT (ty_of (hom_of precomposed)) (carried_ (part_at P source (length tail)) (h ++ tau)) (term precomposed).
Proof.
  intros args_width incoming_width cone maps sigma_width tail P source h index generated precomposed.
  change (mor_ty Last (fields newer ++ field A [Some 1] :: tail) i source (gens P) h
    (one_mor Last (fields newer ++ field A [Some 1] :: tail) source) =
    eqT (ty_of (hom_of precomposed)) (carried_ (part_at P source (length tail)) (h ++ tau)) (term precomposed)).
  rewrite CarrierConeLiftReadout.mor_type_drop_fields by (rewrite index; cbn [total mor_size]; lia).
  assert (src_drop : skipn (length newer) source = x :: sigma).
  { unfold source. rewrite <- args_width, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (tgt_drop : skipn (length newer) (gens P) = y :: tau).
  { rewrite generated, <- incoming_width, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite src_drop, tgt_drop.
  replace i with (total mor_size tail + 0) at 1 by lia.
  rewrite mor_type_at_entry_component.
  change (comp_at self_pull Last tail (atom_of A [Some 1]) sigma tau h
    (skipn (mor_size (field A [Some 1])) (one_mor Last (field A [Some 1] :: tail) (x :: sigma))) x y =
    eqT (ty_of (hom_of precomposed)) (carried_ (part_at P source (length tail)) (h ++ tau)) (term precomposed)).
  rewrite (skipn_one_mor_entry Last tail (field A [Some 1]) (x :: sigma)).
  apply (carrier_field_morphism_comparison (fields newer) arguments later A Z x sigma y tau h);
    try assumption.
  - unfold fields, CarrierConeLiftReadout.fields. now rewrite length_map.
  - unfold h, tail in *. rewrite LiftRenaming.lifts_length, index, CarrierSourceFormation.total_app. cbn. lia.
Qed.


Local Lemma parallel_field_base A xs Z :
  of_maps A -> base_type A = (xs,Z) -> base_of (view A) = Some (xs,Z).
Proof.
  induction A as [|Ys Y|kind gap A IH x y]; cbn [base_type of_maps view base_of].
  - contradiction.
  - intros _ same. now rewrite same.
  - exact IH.
Qed.

Local Lemma carrier_field_cone_ones A X Z es x s :
  base_of (view A) = Some ([X],Z) ->
  cone_ones es s = one_mor Last es s ->
  cone_ones (field A [Some 1] :: es) (x::s) =
     one_mor Last (field A [Some 1] :: es) (x::s).
Proof.
  intros base same.
  change (one_at no_self Last es (atom_of A [Some 1]) s (cone_ones es s) x :: cone_ones es s =
    one_at self_pull Last es (atom_of A [Some 1]) s (one_mor Last es s) x :: one_mor Last es s).
  rewrite same.
  assert (atom : atom_of A [Some 1] = Atom A [of_ty X (Some 1)]).
  { unfold atom_of,inputs. now rewrite base. }
  rewrite atom, (PullbackMorphismFormation.one_at_object_source_self no_self self_pull). reflexivity.
Qed.

Lemma absolute_parallel_cone_ones g k C s :
  length s = sg_size (parallel_sg g k C) ->
  cone_ones (entries (parallel_sg g k C)) s =
    one_mor Last (entries (parallel_sg g k C)) s.
Proof.
  revert s. induction k as [|k IH]; intros s width.
  - destruct s as [|x [|y s]]; try discriminate. reflexivity.
  - destruct s as [|z [|y s]].
    { unfold sg_size in width. rewrite absolute_parallel_entries_step in width. discriminate. }
    { unfold sg_size in width. rewrite absolute_parallel_entries_step in width. discriminate. }
    assert (tail_width : length s = sg_size (parallel_sg g k C)).
    { unfold sg_size in *. rewrite absolute_parallel_entries_step in width.
      cbn [total length entry_size] in width. now injection width. }
    rewrite absolute_parallel_entries_step.
    destruct (absolute_parallel_first_base g k C) as [first_maps first_base].
    destruct (absolute_parallel_second_base g k C) as [second_maps second_base].
    eapply carrier_field_cone_ones; [exact (parallel_field_base _ _ _ second_maps second_base)|].
    eapply carrier_field_cone_ones; [exact (parallel_field_base _ _ _ first_maps first_base)|].
    now apply IH.
Qed.

Local Lemma parallel_fields_length g k C : length (entries (parallel_sg g k C)) = S (2*k).
Proof.
  induction k as [|k IH]; [reflexivity|].
  rewrite absolute_parallel_entries_step. cbn [length]. lia.
Qed.

Local Lemma parallel_fields_suffix g m k C :
  k <= m ->
  exists newer, length newer = 2*(m-k) /\
    entries (parallel_sg g m C) = fields newer ++ entries (parallel_sg g k C).
Proof.
  revert k. induction m as [|m IH]; intros k bound.
  - assert (k=0) by lia. subst. exists []. now split.
  - destruct (Nat.eq_dec (S m) k) as [<-|smaller].
    + exists []. split; [cbn; lia|reflexivity].
    + destruct (IH k ltac:(lia)) as [newer [width shape]].
      exists (absolute_parallel_second_ty g m C :: absolute_parallel_first_ty g m C :: newer).
      split; [cbn [length]; lia|].
      rewrite absolute_parallel_entries_step,shape. reflexivity.
Qed.

Local Lemma parallel_gen_prefix g m k C :
  k <= m ->
  length (skipn (2*(m-k)) (gens (parallel_sg g m C))) = 1+2*k.
Proof.
  intro bound. rewrite length_skipn. unfold gens.
  rewrite length_map,length_rev,length_seq,AbsoluteParallelTyping.parallel_size. lia.
Qed.

Lemma parallel_generated_prefix_type g m k C :
  k <= m ->
  (absolute_parallel_first_ty g k C)[^skipn (2*(m-k)) (gens (parallel_sg g m C))] =
  level_ty g k (absolute_parallel_apex g m C) C
    (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j)).
Proof.
  intro bound.
  set (P := parallel_sg g m C).
  set (s := skipn (2*(m-k)) (gens P)).
  assert (width : length s = 1+2*k) by now apply parallel_gen_prefix.
  rewrite AbsolutePositiveDelta.parallel_first_instance by exact width.
  assert (lookup : forall i, i < length s -> at_ s i = gen P (2*m-(2*(m-k)+i))).
  { intros i inside.
    transitivity (nth i s (var 0)); [unfold at_; now apply nth_indep|].
    unfold s. rewrite nth_skipn.
    transitivity (at_ (gens P) (2*(m-k)+i)).
    - unfold at_. apply nth_indep. unfold gens.
      rewrite length_map,length_rev,length_seq. unfold P.
      rewrite AbsoluteParallelTyping.parallel_size. lia.
    - rewrite AbsoluteParallelTyping.nth_gens by (unfold P; rewrite AbsoluteParallelTyping.parallel_size; lia).
      unfold P. rewrite AbsoluteParallelTyping.parallel_size.
      f_equal; lia. }
  assert (apex : at_ s (2*k) = absolute_parallel_apex g m C).
  { rewrite lookup by lia. unfold absolute_parallel_apex. fold P.
    now replace (2*m-(2*(m-k)+2*k)) with 0 by lia. }
  rewrite apex. apply AbsoluteParallelSyntax.absolute_parallel_level_ext.
  intros j inside. rewrite !lookup by lia.
  replace (2*m-(2*(m-k)+(2*k-1-2*j))) with (2*j+1) by lia.
  replace (2*m-(2*(m-k)+(2*k-2-2*j))) with (2*j+2) by lia.
  reflexivity.
Qed.

Local Lemma parallel_field_total_mor g k C :
  sg_mor (parallel_sg g k C) = S (2*k).
Proof. apply AbsolutePositiveDiagonalComparison.absolute_parallel_mor_width. Qed.

Local Lemma lift_prefix_last P args i :
  0 < i -> last (lifts P args i) (var 0) = lft P args 0.
Proof.
  intro positive.
  assert (len : length (lifts P args i) = S (i-1)).
  { rewrite LiftRenaming.lifts_length. lia. }
  rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ len).
  unfold lifts. rewrite (nth_indep _ _ (lft P args 0)) by (rewrite length_map,length_rev,length_seq; lia).
  rewrite map_nth,rev_nth by (rewrite length_seq; lia).
  rewrite length_seq,seq_nth by lia. f_equal; lia.
Qed.

Local Lemma list_split_slot (s : list tm) N :
  N < length s ->
  s = firstn N s ++ nth N s (var 0) :: skipn (S N) s.
Proof.
  revert N. induction s as [|a s IH]; intros [|N] inside; cbn [length] in *; try lia; [reflexivity|].
  change (a :: s = a :: (firstn N s ++ nth N s (var 0) :: skipn (S N) s)).
  f_equal. apply IH. lia.
Qed.

Definition parallel_field_number (first : bool) k :=
  if first then S (2*k) else S (S (2*k)).

Definition absolute_parallel_carried g m k C args first :=
  let P := parallel_sg g m C in
  let i := parallel_field_number first k in
  let tail := skipn (sg_size P-i) (gens P) in
  carried_ (part_at P args i) (lifts P args i ++ tail).

Definition absolute_parallel_precomposed_cell g m k C args first :=
  let P := parallel_sg g m C in
  let i := parallel_field_number first k in
  let H := view (level_ty g k (absolute_parallel_apex g m C) C
    (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j))) in
  pre (last args (var 0)) (lft P args 0) (Cel H (gen P i)).

Local Lemma parallel_field_split g m k C (first : bool) :
  k < m ->
  let P := parallel_sg g m C in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  let i := parallel_field_number first k in
  exists newer later Z,
    P = Sg Last (fields newer ++ field A [Some 1] :: later ++ [carrier]) /\
    length newer = sg_size P-i-1 /\
    length (later ++ [carrier]) = i /\
    total mor_size (later ++ [carrier]) = i /\
    total entry_size (later ++ [carrier]) = i /\
    base_of (view A) = Some ([var (total entry_size later)],Z) /\
    (forall s, length s = i ->
      cone_ones (later ++ [carrier]) s = one_mor Last (later ++ [carrier]) s).
Proof.
  intros inside P A i.
  destruct (parallel_fields_suffix g m (S k) C ltac:(lia)) as [newer [new_width split]].
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g k C) as [later [tail [tail_width plain]]].
  assert (len : length (later ++ [carrier]) = S (2*k)) by (rewrite <- tail; apply parallel_fields_length).
  assert (mor_len : total mor_size (later ++ [carrier]) = S (2*k)).
  { rewrite <- tail. apply parallel_field_total_mor. }
  assert (entry_len : total entry_size (later ++ [carrier]) = S (2*k)).
  { rewrite <- tail. apply AbsoluteParallelTyping.parallel_size. }
  assert (ones : forall s, length s = S (2*k) ->
    cone_ones (later ++ [carrier]) s = one_mor Last (later ++ [carrier]) s).
  { intros s width. rewrite <- tail. apply absolute_parallel_cone_ones.
    now rewrite AbsoluteParallelTyping.parallel_size. }
  assert (sz : sg_size P = S (2*m)) by apply AbsoluteParallelTyping.parallel_size.
  rewrite absolute_parallel_entries_step,tail in split. fold P in split.
  destruct (absolute_parallel_first_base g k C) as [first_maps first_shape].
  destruct (absolute_parallel_second_base g k C) as [second_maps second_shape].
  pose proof (parallel_field_base _ _ _ first_maps first_shape) as first_base.
  pose proof (parallel_field_base _ _ _ second_maps second_shape) as second_base.
  destruct first.
  - exists (newer ++ [absolute_parallel_second_ty g k C]), later, (wk (1+2*k) C).
    cbv [A i parallel_field_number].
    assert (syntax : P = Sg Last (fields (newer ++ [absolute_parallel_second_ty g k C]) ++
      field (absolute_parallel_first_ty g k C) [Some 1] :: later ++ [carrier])).
    { unfold fields, CarrierConeLiftReadout.fields. rewrite map_app. cbn [map]. rewrite <- app_assoc.
      exact (f_equal (Sg Last) split). }
    repeat split; try assumption.
    + rewrite sz,length_app,new_width. cbn [length]. lia.
    + now rewrite tail_width.
  - exists newer, (field (absolute_parallel_first_ty g k C) [Some 1] :: later), (wk (2+2*k) C).
    cbv [A i parallel_field_number].
    assert (syntax : P = Sg Last (fields newer ++ field (absolute_parallel_second_ty g k C) [Some 1] ::
      (field (absolute_parallel_first_ty g k C) [Some 1] :: later) ++ [carrier])) by
      exact (f_equal (Sg Last) split).
    repeat split; try assumption.
    + rewrite sz,new_width. lia.
    + change (S (length (later ++ [carrier])) = S (S (2*k))). lia.
    + change (S (total mor_size (later ++ [carrier])) = S (S (2*k))). lia.
    + change (S (total entry_size (later ++ [carrier])) = S (S (2*k))). lia.
    + cbn [total entry_size]. now rewrite tail_width.
    + intros [|x s] width; [discriminate|].
      eapply carrier_field_cone_ones; [exact first_base|].
      apply ones. cbn [length] in width. lia.
Qed.

Lemma absolute_parallel_lift_component_type g m k C args first :
  k < m -> length args = sg_size (parallel_sg g m C) ->
  let P := parallel_sg g m C in let i := parallel_field_number first k in
  let out := absolute_parallel_precomposed_cell g m k C args first in
  lift_result_type P args i =
    eqT (ty_of (hom_of out)) (absolute_parallel_carried g m k C args first) (term out).
Proof.
  intros inside width P i out.
  set (A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C).
  destruct (parallel_field_split g m k C first inside)
    as (newer & later & Z & syntax & nw & ilen & imor & ientry & base & ones).
  fold P A i in syntax,nw,ilen,imor,ientry,base,ones.
  fold P in width.
  assert (size : sg_size P = S (2*m)) by apply AbsoluteParallelTyping.parallel_size.
  assert (positive : 0 < i) by (unfold i,parallel_field_number; destruct first; lia).
  assert (bound : i < sg_size P).
  { unfold i,parallel_field_number. rewrite size. destruct first; lia. }
  set (N := sg_size P-i-1).
  set (sigma := skipn (S N) args).
  set (tau := skipn (S N) (gens P)).
  assert (gen_width : length (gens P) = sg_size P) by (unfold gens; now rewrite length_map,length_rev,length_seq).
  assert (N_inside : N < sg_size P) by (unfold N; lia).
  assert (gen_slot : nth N (gens P) (var 0) = gen P i).
  { transitivity (at_ (gens P) N); [unfold at_; apply nth_indep; lia|].
    rewrite AbsoluteParallelTyping.nth_gens by lia. f_equal. unfold N. lia. }
  assert (target : gens P = firstn N (gens P) ++ gen P i :: tau).
  { unfold tau. rewrite <- gen_slot. apply list_split_slot. lia. }
  assert (source : args = firstn N args ++ nth N args (var 0) :: sigma)
    by (unfold sigma; apply list_split_slot; lia).
  assert (slen : length sigma = i).
  { unfold sigma. rewrite length_skipn,width. unfold N. lia. }
  assert (slen' : length sigma = S (total entry_size later)).
  { rewrite slen, <- ientry, CarrierSourceFormation.total_app. cbn [total entry_size]. lia. }
  pose proof (carrier_field_lift_component_shape newer A later Z (firstn N args) (nth N args (var 0))
    sigma (firstn N (gens P)) (gen P i) tau i
    ltac:(rewrite length_firstn,width,nw; unfold N; lia)
    ltac:(rewrite length_firstn,gen_width,nw; unfold N; lia)
    (ones sigma slen) base slen' ltac:(symmetry; exact imor)) as readout.
  rewrite <- source, <- syntax in readout.
  specialize (readout target). cbv zeta in readout. rewrite ilen in readout.
  rewrite lift_prefix_last in readout by exact positive.
  assert (same_source : last sigma (var 0) = last args (var 0)).
  { assert (expanded : args = (firstn N args ++ [nth N args (var 0)]) ++ sigma).
    { rewrite <- app_assoc. exact source. }
    rewrite expanded.
    symmetry. apply ConePartsSubstitution.last_app_nonempty.
    intro nil. rewrite nil in slen. cbn [length] in slen. lia. }
  rewrite same_source in readout.
  assert (target_type : A[^tau] = level_ty g k (absolute_parallel_apex g m C) C
      (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j))).
  { unfold A. destruct first.
    - unfold tau,N,i,parallel_field_number. rewrite size.
      replace (S (S (2*m)-S (2*k)-1)) with (2*(m-k)) by lia.
      exact (parallel_generated_prefix_type g m k C ltac:(lia)).
    - unfold tau,N,i,parallel_field_number. rewrite size.
      replace (S (S (2*m)-S (S (2*k))-1)) with (2*(m-k)-1) by lia.
      rewrite absolute_parallel_second_level.
      replace (2*(m-k)) with (S (2*(m-k)-1)) by lia.
      set (b := 2*(m-k)-1).
      replace (S b-1) with b by lia.
      destruct (skipn b (gens P)) as [|u tail] eqn:skip.
      + exfalso. subst b. apply (f_equal (@length tm)) in skip.
        rewrite length_skipn,gen_width,size in skip. cbn [length] in skip. lia.
      + change ((wk_ty (length [u]) (absolute_parallel_first_ty g k C))[^ [u]++tail] =
          level_ty g k (absolute_parallel_apex g m C) C
            (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j))).
        rewrite ContractionReflexivityTyping.reflexivity_substitute_outer.
        assert (shifted : tail = skipn (S b) (gens P)).
        { replace (S b) with (1+b) by lia. rewrite <- skipn_skipn. rewrite skip. reflexivity. }
        rewrite shifted. subst b. replace (S (2*(m-k)-1)) with (2*(m-k)) by lia.
        exact (parallel_generated_prefix_type g m k C ltac:(lia)). }
  rewrite target_type in readout.
  assert (tau_eq : tau = skipn (sg_size P-i) (gens P)) by (unfold tau,N; f_equal; lia).
  rewrite tau_eq in readout. exact readout.
Qed.

Theorem absolute_parallel_lift_component_typed Sigma Gamma g m k C args first :
  definitions_ok Sigma -> g <= 1 -> k < m -> derivable Sigma (j_tm Gamma C star) ->
  let P := parallel_sg g m C in
  derivable Sigma (j_args Gamma args (sg_ctx (entries P))) ->
  let out := absolute_parallel_precomposed_cell g m k C args first in
  derivable Sigma (j_tm Gamma (lft P args (parallel_field_number first k))
    (eqT (ty_of (hom_of out)) (absolute_parallel_carried g m k C args first) (term out))).
Proof.
  intros checked gap inside Ct P model out.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g m C checked gap Ct) as formed.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & entries_shape & _).
  assert (shape : P = Sg Last (later ++ [carrier])) by exact (f_equal (Sg Last) entries_shape).
  rewrite entries_shape in formed.
  fold P in entries_shape. pose proof model as model'.
  rewrite entries_shape in model'.
  pose proof (carrier_tail_lift_typed Sigma Gamma later args formed model') as ht.
  rewrite <- shape in ht.
  assert (slot : parallel_field_number first k < sg_mor P).
  { unfold P,parallel_field_number. rewrite parallel_field_total_mor. destruct first; lia. }
  pose proof (lift_component_from_carrier_typed Sigma Gamma P args _ _ slot ht) as component.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width.
  change (length args = sg_size P) in width.
  pose proof (absolute_parallel_lift_component_type g m k C args first inside width) as shape_type.
  cbv zeta in shape_type. fold P out in shape_type. rewrite shape_type in component.
  exact component.
Qed.
