(* Map bases and source arities of the ordinary morphism components. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import ArrowMoveScope MorphismAtomScope RenamingSyntax
  SignatureScope SourceSubstitution.
Import ListNotations.

Definition map_base_arity (A : ty) (count : nat) :=
  exists Xs Z, base_of (view A) = Some (Xs, Z) /\ length Xs = count.

Lemma eqT_base A t u :
  base_of (view (eqT A t u)) = base_of (view A).
Proof.
  unfold eqT, eq_. cbn [view base_of].
  rewrite ArrowMoveScope.view_ty_of_base.
  unfold last_gap. now destruct (faces (view A)).
Qed.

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

Local Lemma eqT_arity A t u count :
  map_base_arity A count -> map_base_arity (eqT A t u) count.
Proof. unfold map_base_arity. now rewrite eqT_base. Qed.

Local Lemma rename_arity f A count :
  map_base_arity A count -> map_base_arity (ren_ty f A) count.
Proof.
  intros (Xs & Z & base & width).
  exists (map (ren f) Xs), (ren f Z). split.
  - now rewrite renamed_hom_base, base.
  - now rewrite length_map.
Qed.

Local Lemma substitute_arity f A count :
  map_base_arity A count -> map_base_arity (sub_ty f A) count.
Proof.
  intros (Xs & Z & base & width).
  exists (map (sub f) Xs), (sub f Z). split.
  - now rewrite substituted_hom_base, base.
  - now rewrite length_map.
Qed.

Local Lemma eq_snd_over_arity a b count :
  map_base_arity (pS b) count -> map_base_arity (eq_snd_over a b) count.
Proof.
  intros based. unfold eq_snd_over, eq_snd. apply eqT_arity.
  apply substitute_arity. cbn [wk_pair pS]. now apply rename_arity.
Qed.

Local Lemma star_boundary_arities T S_ bs :
  map_base_arity T 1 -> map_base_arity S_ 1 ->
  map_base_arity (fst (star_boundary_types T S_ bs)) 1 /\
  map_base_arity (snd (star_boundary_types T S_ bs)) 1.
Proof.
  revert bs T S_. fix IH 1.
  intros [|a [|b bs]] T S_ first second; try now split.
  cbn [star_boundary_types].
  apply IH; [unfold eq_fst; now apply eqT_arity|now apply eq_snd_over_arity].
Qed.

Local Lemma star_types_arities F G bs :
  map_base_arity (fst (star_types F G bs)) 1 /\
  map_base_arity (snd (star_types F G bs)) 1.
Proof.
  unfold star_types. destruct (star_ends F G) as [start finish].
  apply star_boundary_arities.
  - now exists [val_total start], (val_total finish).
  - apply eqT_arity. now exists [val_total (wkv 1 start)], (val_source (wkv 1 start)).
Qed.

Local Lemma ordered_star_first_arity F G bs :
  map_base_arity (star_first_type F G bs) 1.
Proof.
  unfold star_first_type. destruct (star_ends F G) as [start finish].
  assert (base : map_base_arity (maps [val_total start] (val_total finish)) 1)
    by now exists [val_total start], (val_total finish).
  revert base. generalize (maps [val_total start] (val_total finish)) as A.
  induction bs as [|[t u] bs IH]; intros A base; [exact base|].
  cbn [fold_left]. apply IH. now apply eqT_arity.
Qed.

Local Lemma comma_pair_arities F S X k t u r :
  map_base_arity (pT (comma_pair F S X k t u r)) 1 /\
  map_base_arity (pS (comma_pair F S X k t u r)) 1.
Proof.
  split.
  - eexists [_], _. now split.
  - cbn [comma_pair pS]. apply eqT_arity. eexists [_], _. now split.
Qed.

Local Lemma transport_arities n F H r :
  n = dim H -> 0 < n ->
  map_base_arity (pT (transport n F H r)) 1 /\
  map_base_arity (pS (transport n F H r)) 1.
Proof.
  revert F H r.
  induction n as [|n IH]; intros F H r depth positive; [lia|].
  cbn [transport].
  pose proof (length_rev (faces H)) as faces_width.
  unfold dim in depth. rewrite <- depth in faces_width.
  destruct (rev (faces H)) as [|[[k a] b] [|face tail]] eqn:face_order;
    cbn [length] in faces_width; [discriminate| |].
  - destruct F as [[|] s G|w]; apply comma_pair_arities.
  - assert (smaller : n = dim (upto n H)).
    { unfold dim, upto. cbn [faces]. rewrite length_firstn, <- depth. lia. }
    assert (nonzero : 0 < n) by lia.
    destruct (IH F (upto n H) a smaller nonzero) as [first _].
    destruct (IH F (upto n H) b smaller nonzero) as [_ second].
    split.
    + unfold eq_fst. now apply eqT_arity.
    + now apply eq_snd_over_arity.
Qed.

Local Lemma cell_transport_arities es k g A a b :
  fst (fst (declared es)) = cell k g A a b ->
  map_base_arity (pT (cell_transport es)) 1 /\ map_base_arity (pS (cell_transport es)) 1.
Proof.
  unfold cell_transport.
  destruct (declared es) as [[B records] j]. cbn [fst].
  intros same. subst B.
  apply transport_arities; [reflexivity|].
  unfold dim. cbn [view faces]. rewrite length_app. cbn [length]. lia.
Qed.

Local Lemma postc_same_inputs H t B p :
  base_of (hom_of (postc (Cel H t) B p)) = Some (inputs H, B).
Proof.
  unfold postc, whisk. cbn [hom_of].
  generalize (dim H) as fuel. intro fuel.
  destruct H as [domain gap [|face tail]].
  - cbn [length Nat.add whisk_ trivial forallb andb hom_of term faces left_ins right_ins new_out
      post_map app repeat plug_obs plug_maps whisk_hom inputs output base_of flat_ins].
    now rewrite ?app_nil_r.
  - cbn [length Nat.add whisk_ trivial forallb andb hom_of term faces left_ins right_ins new_out
      post_map app plug_obs plug_maps whisk_hom inputs base_of].
    destruct domain as [[Xs Z]|]; [|reflexivity].
    destruct Xs as [|x xs]; cbn [flat_ins]; now rewrite ?app_nil_r.
Qed.

Lemma map_type_base A :
  of_maps A -> base_of (view A) = Some (base_type A).
Proof. induction A; cbn [of_maps base_type view base_of]; tauto. Qed.

Local Lemma recorded_sources_length Xs r :
  length (with_records Xs r) <= length Xs.
Proof. unfold with_records. rewrite length_map, length_combine. lia. Qed.

Local Lemma arity_with_record_sources A B Xs r Z :
  base_of (view A) = Some (Xs, Z) ->
  map_base_arity B (length Xs) ->
  exists Ys Y, base_of (view B) = Some (Ys,Y) /\ length (with_records (inputs (view A)) r) <= length Ys.
Proof.
  intros base (Ys & Y & based & width).
  exists Ys, Y. split; [exact based|].
  unfold inputs. rewrite base, width. apply recorded_sources_length.
Qed.

Local Lemma length_with_single_record Xs r : length (with_records Xs [r]) <= 1.
Proof. destruct Xs; cbn [with_records combine map length]; [lia|]. destruct Xs; cbn; lia. Qed.

Local Lemma unary_source_arity A (sources : list source) :
  map_base_arity A 1 -> length sources <= 1 ->
  exists Xs Z, base_of (view A) = Some (Xs,Z) /\ length sources <= length Xs.
Proof.
  intros (Xs & Z & base & width) sources_width.
  exists Xs,Z. now rewrite width.
Qed.

Theorem part_sources_base m es e j {bz} :
  all_entries m [] [] bz (e :: es) ->
  j < mor_size e ->
  match e with carrier | el _ _ => False | _ => True end ->
  exists Xs Z, base_of (view (part_ty es e j)) = Some (Xs,Z) /\
    length (part_sources es e j) <= length Xs.
Proof.
  intros placements within ordinary.
  inversion placements as [|? ? ? ? ? ? tail head]; subst.
  destruct head; try contradiction.
  - apply unary_source_arity; [|reflexivity].
    now exists [var 0], B.
  - cbn [part_ty part_sources].
    pose proof (map_type_base A H0) as based.
    destruct (base_type A) as [Xs Z].
    eapply arity_with_record_sources; [exact based|now exists Xs,Z].
  - assert (A_maps : of_maps A).
    { inversion tail as [|? ? ? ? ? ? _ field_ok]; subst. now inversion field_ok. }
    pose proof (map_type_base A A_maps) as based.
    destruct (base_type A) as [Xs Z].
    assert (extended : base_of (view (wk_ty 1 A)) = Some (map (wk 1) Xs, wk 1 Z)).
    { unfold wk_ty, wk. now rewrite renamed_hom_base, based. }
    pose proof (SignatureScope.projection_shift A r es H0) as projection.
    cbn [part_ty declared part_sources].
    destruct (proj_of (field A r :: es) (target_of (wk_ty 1 A))) as [[p B]|] eqn:found; [|contradiction].
    eapply arity_with_record_sources; [exact extended|].
    apply eqT_arity.
    exists (map (wk 1) Xs), B. split; [|reflexivity].
    rewrite ArrowMoveScope.view_ty_of_base, postc_same_inputs.
    now unfold inputs; rewrite extended.
  - apply unary_source_arity; [|reflexivity].
    destruct j as [|[|j]]; cbn [mor_size] in within; try lia.
    + cbn [part_ty]. destruct (declared es) as [[A records] o]. eexists [_], _. now split.
    + cbn [part_ty]. destruct (declared es) as [[A records] o]. apply eqT_arity. eexists [_], _. now split.
  - apply unary_source_arity; [|cbn [part_sources]; apply length_with_single_record].
    destruct (cell_transport_arities _ _ _ _ _ _ H2) as [first second].
    destruct j; cbn [part_ty cell_over].
    + unfold eq_fst. now apply eqT_arity.
    + now apply eq_snd_over_arity.
  - apply unary_source_arity; [|reflexivity].
    destruct (star_types_arities F G bs) as [first second].
    destruct j as [|[|j]]; cbn [mor_size] in within; try lia.
    all: cbn [part_ty]; destruct (star_types F G bs), (star_ends F G); assumption.
  - apply unary_source_arity; [|reflexivity].
    cbn [part_ty]. destruct (declared es) as [[A records] o]. eexists [_], _. now split.
  - apply unary_source_arity; [|cbn [part_sources]; apply length_with_single_record].
    destruct (cell_transport_arities _ _ _ _ _ _ H1) as [first _].
    cbn [part_ty]. now apply eqT_arity.
  - apply unary_source_arity; [apply ordered_star_first_arity|reflexivity].
Qed.
