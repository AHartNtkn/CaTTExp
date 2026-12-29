(* Recover fixed raw signature fields from their displayed types and checked
   auxiliary premises. The original placement gives the field shapes. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import PlacesAmbientNaturality PlacesAmbientProjectionSupport PlacesAmbientSyntax
  RenamingSyntax RuleWidths SignatureContextSubstitution SignaturePartsSubstitution SignatureScope SourceSubstitution
  StructurePairSubstitution StructureSourceWeakening.
Import ListNotations.

Definition fixed_typing_fields f J := match J with
  | j_tm _ t A => sub f t = t /\ sub_ty f A = A
  | _ => True
  end.

Local Lemma family_fields_fixed f Γ N v s G :
  length G = fib_size ->
  Forall (fixed_typing_fields f) (families_ok Γ [Fibration N v s G]) ->
  sub f N = N /\ sub_fam f (Fam v s G) = Fam v s G.
Proof.
  intros width evidence.
  unfold families_ok in evidence. cbn [flat_map data variance its_side base] in evidence.
  rewrite app_nil_r, Forall_forall in evidence.
  assert (part : forall i, i < fib_size ->
    fixed_typing_fields f (j_tm Γ (part_of G i) (fib_ty_at v s N G i))).
  { intros i bound. apply evidence, in_map_iff. exists i. split; [reflexivity|apply in_seq; lia]. }
  split.
  - pose proof (Logic.proj2 (part 1 ltac:(unfold fib_size; lia))) as last.
    change (maps [sub f (part_of G 0)] (sub f N) = maps [part_of G 0] N) in last.
    now injection last.
  - change (Fam v s (map (sub f) G) = Fam v s G). f_equal.
    rewrite <- (map_id G) at 2. apply map_ext_in. intros t occurs.
    apply (In_nth G t (var 0)) in occurs as (i & inside & <-).
    assert (size : fib_size = 8) by reflexivity.
    pose proof (Logic.proj1 (part (7 - i) ltac:(lia))) as fixed.
    unfold part_of in fixed. now replace (7 - (7 - i)) with i in fixed by lia.
Qed.

Local Lemma structure_parameter_fixed f Z P :
  over_core Z (entries P) -> sub_sg f P = P -> sub f Z = Z.
Proof.
  intros core_here fixed.
  pose proof (over_core_substituted_entries f Z (entries P) core_here) as core_after.
  rewrite <- substitute_entries_direction, fixed in core_after.
  apply StructureSourceWeakening.over_core_projection in core_here, core_after.
  assert (same_core : core (sub f Z) = core Z).
  { rewrite core_here in core_after.
    pose proof (f_equal (fun p => unwk 1 (match p with Some t => t | None => var 0 end)) core_after) as same.
    change (unwk 1 (wk 1 (core Z)) = unwk 1 (wk 1 (core (sub f Z)))) in same.
    rewrite !unwk_wk in same. exact (eq_sym same). }
  change (gen (core_sg (sub f Z)) 0 = gen (core_sg Z) 0) in same_core.
  pose proof (f_equal (fun t => StructureSourceWeakening.signature_projection
    (match t with gen P _ => P | _ => Sg First [] end)) same_core) as same.
  change (StructureSourceWeakening.signature_projection (core_sg (sub f Z)) =
    StructureSourceWeakening.signature_projection (core_sg Z)) in same.
  rewrite !StructureSourceWeakening.projection_of_core in same.
  injection same as same. apply (f_equal (unwk 1)) in same. now rewrite !unwk_wk in same.
Qed.

Local Definition pull_square t := match t with
  | gen P _ => hd star (sg_ctx (entries P)) | _ => star end.

Local Lemma pull_map_fixed f E S N p t :
  sub f (pull E S N p t) = pull E S N p t -> sub f S = S /\ sub f t = t.
Proof.
  unfold pull. rewrite subst_pull_part. intro same.
  split.
  - apply (f_equal PlacesAmbientProjectionSupport.pull_base) in same.
    rewrite !PlacesAmbientProjectionSupport.pull_displayed_base in same. now injection same.
  - apply (f_equal pull_square) in same.
    change (eqT (maps [var 2] (wk 3 (sub f N)))
      (thenm (var 2) (wk 3 (sub f E)) (wk 3 (sub f N)) (var 1) (wk 3 (sub f p)))
      (thenm (var 2) (wk 3 (sub f S)) (wk 3 (sub f N)) (var 0) (wk 3 (sub f t))) =
      eqT (maps [var 2] (wk 3 N))
      (thenm (var 2) (wk 3 E) (wk 3 N) (var 1) (wk 3 p))
      (thenm (var 2) (wk 3 S) (wk 3 N) (var 0) (wk 3 t))) in same.
    apply (f_equal (fun A => match A with cell _ _ _ _ r => r | _ => var 0 end)) in same.
    apply (f_equal (fun t => hd (var 0) (PlacesAmbientProjectionSupport.coherence_args t))) in same.
    change (wk 3 (sub f t) = wk 3 t) in same.
    apply (f_equal (unwk 3)) in same. now rewrite !unwk_wk in same.
Qed.

Local Definition pull_left_base t :=
  match t with
  | gen P _ => match nth_error (entries P) 2 with
      | Some (field (maps _ E) _) => E
      | _ => var 0
      end
  | _ => var 0
  end.

Local Lemma pull_left_fixed f E S N p t :
  sub f (pull E S N p t) = pull E S N p t -> sub f E = E.
Proof.
  unfold pull. rewrite subst_pull_part. intro same.
  apply (f_equal pull_left_base) in same.
  change (wk 1 (sub f E) = wk 1 E) in same.
  apply (f_equal (unwk 1)) in same. now rewrite !unwk_wk in same.
Qed.

Local Lemma value_shape_fixed f Γ w :
  value_shape w ->
  sub f (val_total w) = val_total w ->
  Forall (fixed_typing_fields f) (families_ok Γ (value_families w)) ->
  sub_value f w = w.
Proof.
  revert w. fix IH 1. intros [S t N F|N F|Z P] shape total premises.
  - change (sub f (pull (fam_total F) S N (fam_map F) t) =
      pull (fam_total F) S N (fam_map F) t) in total.
    destruct (pull_map_fixed _ _ _ _ _ _ total) as [source map].
    destruct F as [v s G|w].
    + destruct (family_fields_fixed f Γ N v s G shape premises) as [base family].
      change (pulled (sub f S) (sub f t) (sub f N) (sub_fam f (Fam v s G)) =
        pulled S t N (Fam v s G)).
      now rewrite source, map, base, family.
    + destruct shape as [shape ->].
      pose proof (IH w shape (pull_left_fixed _ _ _ _ _ _ total) premises) as child.
      change (pulled (sub f S) (sub f t) (sub f (val_source w)) (Val (sub_value f w)) =
        pulled S t (val_source w) (Val w)).
      now rewrite source, map, <- (value_shape_source_substitution f w shape), child.
  - destruct F as [v s G|w].
    + destruct (family_fields_fixed f Γ N v s G shape premises) as [base family].
      change (itself (sub f N) (sub_fam f (Fam v s G)) = itself N (Fam v s G)).
      now rewrite base, family.
    + destruct shape as [shape ->].
      pose proof (IH w shape total premises) as child.
      change (itself (sub f (val_source w)) (Val (sub_value f w)) =
        itself (val_source w) (Val w)).
      now rewrite <- (value_shape_source_substitution f w shape), child.
  - change (gen (sub_sg f P) 0 = gen P 0) in total.
    injection total as fixed. pose proof (structure_parameter_fixed _ _ _ shape fixed) as base.
    change (structure (sub f Z) (sub_sg f P) = structure Z P).
    now rewrite base, fixed.
Qed.

Local Lemma ordinary_value_fixed f Γ vis w {bz} :
  star_term vis [] bz w ->
  sub f (val_total w) = val_total w ->
  Forall (fixed_typing_fields f) (families_ok Γ (value_families w)) ->
  sub_value f w = w.
Proof.
  intros placed. exact (value_shape_fixed f Γ w (star_term_value_shape _ _ _ _ placed)).
Qed.

Local Lemma motive_value_fields_fixed f Γ vis S F :
  motive_value_ok vis S F ->
  sub f (motive_total S F) = motive_total S F ->
  Forall (fixed_typing_fields f) (families_ok Γ (value_families (motive_value_term F))) ->
  sub_motive_value f F = F.
Proof.
  destruct F as [w|w q]; intros [shape _] total families.
  - change (motive_direct (sub_value f w) = motive_direct w).
    f_equal. eapply (ordinary_value_fixed f Γ vis); eassumption.
  - cbn [motive_total] in total.
    pose proof (pull_left_fixed _ _ _ _ _ _ total) as fixed_total.
    pose proof (Logic.proj2 (pull_map_fixed _ _ _ _ _ _ total)) as fixed_map.
    change (motive_after (sub_value f w) (sub f q) = motive_after w q).
    now rewrite (ordinary_value_fixed f Γ vis w shape fixed_total families), fixed_map.
Qed.

Lemma natural_data_fields_fixed f Γ P C D :
  displayed_natural P C D -> Forall (fixed_typing_fields f) (natural_data_ok Γ D) ->
  sub_natural_data f D = D.
Proof.
  intros valid fixed.
  destruct valid as
    [vis maps sources target|sources d F G vis g h S source left right same vF vG boundary].
  - reflexivity.
  - cbn [natural_data_ok] in fixed.
    apply Forall_app in fixed as [families sources_and_totals].
    apply Forall_app in sources_and_totals as [source_terms totals].
    unfold families_ok in families. cbn [natural_families] in families. rewrite flat_map_app in families.
    apply Forall_app in families as [first second].
    assert (fixed_sources : sub_args f sources = sources).
    {
      unfold sub_args. rewrite <- (map_id sources) at 2. apply map_ext_in.
      rewrite Forall_map, Forall_forall in source_terms.
      intros X member. exact (Logic.proj1 (source_terms X member)).
    }
    pose proof (Logic.proj1 (Forall_inv totals)) as fixed_left.
    pose proof (Logic.proj1 (Forall_inv (Forall_inv_tail totals))) as fixed_right.
    cbn [sub_natural_data].
    now rewrite fixed_sources, (motive_value_fields_fixed f Γ vis S F left fixed_left first),
      (motive_value_fields_fixed f Γ vis S G right fixed_right second).
Qed.

(* An omission changes the terms of a type while preserving its gap labels. *)
Local Lemma normalized_type_fixed f g A :
  sub_ty f (ty_of (set_gap g (view A))) = ty_of (set_gap g (view A)) ->
  sub_ty f A = A.
Proof.
  induction A as [|Xs Z|k h A IH t u]; try exact (fun same => same).
  unfold ty_of, set_gap in *. cbn [view faces base_of gap_of] in *.
  rewrite fold_left_app. cbn [fold_left]. intro same.
  cbn [sub_ty tr_ty] in same.
  injection same as base left right.
  change (cell k h (sub_ty f A) (sub f t) (sub f u) = cell k h A t u).
  change (sub f t = t) in left. change (sub f u = u) in right.
  now rewrite (IH base), left, right.
Qed.

Local Lemma equality_fields_fixed f A t u :
  sub_ty f (eqT A t u) = eqT A t u ->
  sub_ty f A = A /\ sub f t = t /\ sub f u = u.
Proof.
  unfold eqT, eq_. intro same.
  cbn [sub_ty tr_ty] in same.
  injection same as base left right.
  split; [|now split].
  apply (normalized_type_fixed f (gap_of (last_gap (view A)))).
  unfold last_gap. destruct (view A) as [B g [|a fs]]; exact base.
Qed.

Local Lemma rename_type_injective f g A B :
  (forall i, g (f i) = i) -> ren_ty f A = ren_ty f B -> A = B.
Proof.
  intros inverse same.
  apply (f_equal (ren_ty g)) in same.
  rewrite !(ren_ty_ren f g (fun i => i) inverse) in same.
  now rewrite !ren_ty_id in same.
Qed.

Local Lemma over_comparison_fields_fixed f T U E F t u s v :
  sub_ty (up_sub 1 f) (eq_snd_over (Pair T E t s) (Pair U F u v)) =
    eq_snd_over (Pair T E t s) (Pair U F u v) ->
  sub_ty (up_sub 1 f) E = E /\ sub f s = s /\ sub f v = v.
Proof.
  rewrite eq_snd_over_substitution. unfold sub_pair.
  intro same.
  pose proof (f_equal (fun A =>
    match A with cell _ _ _ (con _ C a _) b => (C, a, b) | _ => (star, var 0, var 0) end) same) as fields.
  change ((under1 (ren_ty (wk_in 1 1) (sub_ty (up_sub 1 f) E)), wk 1 (sub f s), wk 1 (sub f v)) =
    (under1 (ren_ty (wk_in 1 1) E), wk 1 s, wk 1 v)) in fields.
  injection fields as annotation left right.
  apply (f_equal (unwk 1)) in left, right. rewrite !unwk_wk in left, right.
  split; [|now split]. unfold under1 in annotation.
  apply (rename_type_injective _ (fun i => match i with 0 | 1 => 0 | S (S i) => S i end)) in annotation;
    [|intros [|i]; [reflexivity|]; replace (i + 2) with (S (S i)) by lia; reflexivity].
  apply (rename_type_injective _ (fun i => match i with 0 => 0 | S i => i end)) in annotation;
    [exact annotation|].
  intros [|i]; [reflexivity|].
  unfold wk_in. change (match up_ren 1 (Nat.add 1) (1 + i) with 0 => 0 | S j => j end = S i).
  now rewrite shift_lookup.
Qed.

Local Lemma star_boundaries_fixed f bs T S :
  Nat.even (length bs) = true ->
  sub_ty f (fst (star_boundary_types T S bs)) = fst (star_boundary_types T S bs) ->
  sub_ty (up_sub 1 f) (snd (star_boundary_types T S bs)) = snd (star_boundary_types T S bs) ->
  sub_ty f T = T /\ sub_ty (up_sub 1 f) S = S /\
  SignaturePartsSubstitution.sub_boundary f bs = bs.
Proof.
  revert bs T S. fix IH 1. intros [|[a c] [|[b d] bs]] T S even first second.
  - exact (conj first (conj second eq_refl)).
  - discriminate.
  - cbn [star_boundary_types] in first, second.
    destruct (IH bs _ _ even first second) as (first_layer & second_layer & tail).
    change (sub_ty f (eqT T a b) = eqT T a b) in first_layer.
    apply equality_fields_fixed in first_layer as (type & fixed_a & fixed_b).
    apply over_comparison_fields_fixed in second_layer as (display & left & right).
    split; [exact type|]. split; [exact display|].
    change (sub f c = c) in left. change (sub f d = d) in right.
    change ((sub f a, sub f c) :: (sub f b, sub f d) ::
      SignaturePartsSubstitution.sub_boundary f bs = (a,c) :: (b,d) :: bs).
    now rewrite fixed_a, fixed_b, left, right, tail.
Qed.

Local Lemma star_first_boundaries_fixed f bs T :
  sub_ty f (fold_left (fun A ab => eqT A (fst ab) (snd ab)) bs T) =
    fold_left (fun A ab => eqT A (fst ab) (snd ab)) bs T ->
  sub_ty f T = T /\ SignaturePartsSubstitution.sub_boundary f bs = bs.
Proof.
  revert T. induction bs as [|[a b] bs IH]; intros T same.
  - exact (conj same eq_refl).
  - apply IH in same as (head & tail).
    apply equality_fields_fixed in head as (type & first & second).
    split; [exact type|].
    change (sub f a = a) in first. change (sub f b = b) in second.
    change ((sub f a, sub f b) :: SignaturePartsSubstitution.sub_boundary f bs = (a,b) :: bs).
    now rewrite first, second, tail.
Qed.

Local Lemma star_totals_fixed f F G :
  sub_ty f (let '(a,b) := star_ends F G in maps [val_total a] (val_total b)) =
    (let '(a,b) := star_ends F G in maps [val_total a] (val_total b)) ->
  sub f (val_total F) = val_total F /\ sub f (val_total G) = val_total G.
Proof.
  unfold star_ends. destruct (star_sign F G); intro same.
  - change (maps [sub f (val_total F)] (sub f (val_total G)) =
      maps [val_total F] (val_total G)) in same.
    injection same as left right. exact (conj left right).
  - change (maps [sub f (val_total G)] (sub f (val_total F)) =
      maps [val_total G] (val_total F)) in same.
    injection same as left right. exact (conj right left).
Qed.

Local Lemma first_map_input_fixed f t u :
  sub_ty f (maps [t] u) = maps [t] u -> sub f t = t.
Proof.
  change (maps [sub f t] (sub f u) = maps [t] u -> sub f t = t).
  now injection 1.
Qed.

Local Lemma inverse_fields_fixed f Γ es w c args r :
  length args = 0 \/ length args = 2 ->
  Forall (fixed_typing_fields f) (inverse_ok Γ es (over_cell w c args r)) ->
  sub_args f args = args.
Proof.
  destruct args as [|b [|a [|extra rest]]]; try (cbn [length]; lia).
  - reflexivity.
  - cbn [inverse_ok]. destruct (value_map es w c) as [[P Q] h].
    intros _ checked.
    pose proof (Logic.proj1 (Forall_inv checked)) as first.
    pose proof (Logic.proj1 (Forall_inv (Forall_inv_tail checked))) as second.
    cbn [sub_args map]. now rewrite first, second.
Qed.

Local Lemma ordinary_family_values_fixed f Γ es F G {bz} :
  star_term (es ++ []) [] bz F -> star_term (es ++ []) [] bz G ->
  sub f (val_total F) = val_total F -> sub f (val_total G) = val_total G ->
  Forall (fixed_typing_fields f) (families_ok Γ (value_families F ++ value_families G)) ->
  sub_value f F = F /\ sub_value f G = G.
Proof.
  intros shape_F shape_G total_F total_G checked.
  unfold families_ok in checked. rewrite flat_map_app in checked.
  apply Forall_app in checked as [family_F family_G].
  split; eapply ordinary_value_fixed; eassumption.
Qed.

Lemma displayed_entry_fields_fixed f m Γ es e {bz} :
  entry_ok m [] [] bz es e ->
  (forall j, j < entry_size e ->
    sub_ty (up_sub j f) (part_ty es e j) = part_ty es e j) ->
  Forall (fixed_typing_fields f) (families_ok Γ (entry_families e)) ->
  Forall (fixed_typing_fields f) (inverse_ok Γ es e) ->
  sub_entry f e = e.
Proof.
  intros placed parts families inverse.
  assert (first : sub_ty f (part_ty es e 0) = part_ty es e 0).
  { rewrite <- (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero f)).
    apply (parts 0). destruct e; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia. }
  destruct e as [|B|v s|A records|w|w r|w c ins r|k F G r bs|w r|w r|F G r bs];
    try reflexivity.
  - change (proj (sub f B) = proj B).
    change (maps [sub f (var 0)] (sub f B) = maps [var 0] B) in first.
    now injection first as _ ->.
  - change (field (sub_ty f A) records = field A records).
    change (sub_ty f A = A) in first. now rewrite first.
  - change (over (sub f w) = over w).
    inversion placed; subst. cbn [part_ty declared] in first.
    pose proof (projection_shift A r es0 ltac:(assumption)) as projection.
    destruct (proj_of (field A r :: es0) (target_of (wk_ty 1 A))) as [[p C]|] eqn:found;
      [|contradiction].
    apply equality_fields_fixed in first as (_ & _ & stable). now rewrite stable.
  - change (over_value (sub_value f w) r = over_value w r).
    inversion placed; subst. cbn [part_ty] in first.
    destruct (declared es) as [[A records] o].
    rewrite wk_value_zero in first.
    pose proof (first_map_input_fixed _ _ _ first) as total.
    now rewrite (ordinary_value_fixed _ _ _ _ ltac:(eassumption) total families).
  - change (over_cell (sub f w) (sub f c) (sub_args f ins) r = over_cell w c ins r).
    inversion placed; subst.
    pose proof (parts 1 ltac:(cbn [entry_size]; lia)) as second.
    change (sub_ty f (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w) =
      eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w) in first.
    change (sub_ty (up_sub 1 f)
      (eq_snd_over (cell_transport es) (Pair (pT (cell_transport es)) (pS (cell_transport es)) w c)) =
      eq_snd_over (cell_transport es) (Pair (pT (cell_transport es)) (pS (cell_transport es)) w c)) in second.
    apply equality_fields_fixed in first as (_ & _ & w_fixed).
    destruct (cell_transport es) as [T S point coherence].
    apply over_comparison_fields_fixed in second as (_ & _ & c_fixed).
    assert (data : sub_args f ins = ins).
    { apply (inverse_fields_fixed f Γ es w c ins r); [|exact inverse].
      destruct k,A; auto. }
    now rewrite w_fixed, c_fixed, data.
  - change (star_cell k (sub_value f F) (sub_value f G) r
      (SignaturePartsSubstitution.sub_boundary f bs) = star_cell k F G r bs).
    inversion placed; subst.
    pose proof (parts 1 ltac:(destruct k, bs; cbn [entry_size]; lia)) as second.
    assert (even : Nat.even (length bs) = true).
    { destruct bs; [reflexivity|].
      apply Nat.even_spec.
      match goal with consistent : _ -> k = Eq /\ Nat.Even _ |- _ =>
        exact (Logic.proj2 (consistent ltac:(discriminate)))
      end. }
    cbn [part_ty] in first, second.
    assert (fields : sub_ty f (fst (star_types F G bs)) = fst (star_types F G bs) /\
      sub_ty (up_sub 1 f) (snd (star_types F G bs)) = snd (star_types F G bs)).
    { now destruct (star_types F G bs), (star_ends F G). }
    unfold star_types in fields. destruct (star_ends F G) as [a b] eqn:ends.
    destruct fields as [head next].
    destruct (star_boundaries_fixed f bs _ _ even head next) as (total & _ & boundary).
    assert (totals : sub_ty f (let '(a,b) := star_ends F G in maps [val_total a] (val_total b)) =
      (let '(a,b) := star_ends F G in maps [val_total a] (val_total b))) by now rewrite ends.
    apply star_totals_fixed in totals as [F_names G_names].
    destruct (ordinary_family_values_fixed f Γ es F G ltac:(eassumption) ltac:(eassumption)
      F_names G_names families) as [F_fixed G_fixed].
    rewrite F_fixed, G_fixed. exact (f_equal (fun bs => star_cell k F G r bs) boundary).
  - change (over_value_first (sub_value f w) r = over_value_first w r).
    inversion placed; subst. cbn [part_ty] in first.
    destruct (declared es) as [[A records] o]. rewrite wk_value_zero in first.
    pose proof (first_map_input_fixed _ _ _ first) as total.
    now rewrite (ordinary_value_fixed _ _ _ _ ltac:(eassumption) total families).
  - change (over_cell_first (sub f w) r = over_cell_first w r).
    apply equality_fields_fixed in first as (_ & _ & stable). now rewrite stable.
  - change (star_cell_first (sub_value f F) (sub_value f G) r
      (SignaturePartsSubstitution.sub_boundary f bs) = star_cell_first F G r bs).
    inversion placed; subst.
    change (sub_ty f (star_first_type F G bs) = star_first_type F G bs) in first.
    unfold star_first_type in first. destruct (star_ends F G) as [a b] eqn:ends.
    apply star_first_boundaries_fixed in first as [total boundary].
    assert (totals : sub_ty f (let '(a,b) := star_ends F G in maps [val_total a] (val_total b)) =
      (let '(a,b) := star_ends F G in maps [val_total a] (val_total b))) by now rewrite ends.
    apply star_totals_fixed in totals as [F_names G_names].
    destruct (ordinary_family_values_fixed f Γ es F G ltac:(eassumption) ltac:(eassumption)
      F_names G_names families) as [F_fixed G_fixed].
    rewrite F_fixed, G_fixed. exact (f_equal (fun bs => star_cell_first F G r bs) boundary).
Qed.

Definition fixed_ambient_fields n f J :=
  match J with
  | j_tm Ω _ _ => fixed_typing_fields (up_sub (length Ω - n) f) J
  | _ => True
  end.

Lemma entry_auxiliary_context Γ es e J :
  In J (families_ok Γ (entry_families e) ++ inverse_ok Γ es e) ->
  exists t A, J = j_tm Γ t A.
Proof.
  intros member. apply in_app_or in member as [family|inverse].
  - unfold families_ok in family.
    apply in_flat_map in family as (F & _ & part).
    apply in_map_iff in part as (i & <- & _). eauto.
  - destruct e as [|B|v s|A r|w|w r|w c i r|k F G r bs|w r|w r|F G r bs];
      try contradiction.
    destruct i as [|u [|v [|extra rest]]]; try contradiction.
    cbn [inverse_ok] in inverse. destruct (value_map es w c) as [[P Q] h].
    destruct inverse as [<-|[<-|[]]]; eauto.
Qed.

Local Lemma fixed_typing_fields_at_context f Γ Δ es e :
  Forall (fixed_ambient_fields (length Γ) f)
    (families_ok (Δ ++ Γ) (entry_families e) ++ inverse_ok (Δ ++ Γ) es e) ->
  Forall (fixed_typing_fields (up_sub (length Δ) f))
    (families_ok (Δ ++ Γ) (entry_families e) ++ inverse_ok (Δ ++ Γ) es e).
Proof.
  rewrite !Forall_forall. intros all J member.
  destruct (entry_auxiliary_context _ _ _ _ member) as (t & A & ->).
  pose proof (all _ member) as evidence.
  unfold fixed_ambient_fields in evidence.
  rewrite length_app, Nat.add_sub in evidence. exact evidence.
Qed.

Local Lemma equal_app_at_same_length {A : Type} (T T' U U' : list A) :
  length T = length T' -> T ++ U = T' ++ U' -> T = T' /\ U = U'.
Proof.
  revert T'. induction T as [|a T IH]; intros [|b T'] width same; try discriminate.
  - exact (conj eq_refl same).
  - simpl in width, same. injection same as heads tails.
    destruct (IH T' ltac:(lia) tails) as [left right].
    subst. now split.
Qed.

Local Lemma map_equality_at {A B : Type} (f g : A -> B) xs :
  map f xs = map g xs -> forall x, In x xs -> f x = g x.
Proof.
  induction xs as [|x xs IH]; intros equation y present; [contradiction|].
  cbn [map] in equation. injection equation as head tail.
  destruct present as [<-|rest]; [exact head|exact (IH tail _ rest)].
Qed.

Local Lemma numbered_part_fields_fixed f (A : nat -> ty) k :
  sub_ctx f (map A (rev (seq 0 k))) = map A (rev (seq 0 k)) ->
  forall j, j < k -> sub_ty (up_sub j f) (A j) = A j.
Proof.
  rewrite SignatureContextSubstitution.sub_ctx_numbered_parts.
  intros indexed j bound.
  assert (member : In j (rev (seq 0 k))).
  { apply (Logic.proj1 (in_rev (seq 0 k) j)). apply in_seq. lia. }
  exact (map_equality_at _ _ _ indexed j member).
Qed.

Lemma signature_fields_fixed f m Γ es {bz} :
  all_entries m [] [] bz es ->
  sub_ctx f (sg_ctx es) = sg_ctx es ->
  Forall (fixed_ambient_fields (length Γ) f) (entry_premises Γ es) ->
  substitute_entries f es = es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  intros placed ctx evidence.
  inversion placed as [|? ? ? ? ? ? tail head]; subst.
  cbn [sg_ctx] in ctx. rewrite sub_ctx_app in ctx.
  destruct (equal_app_at_same_length _ _ _ _ (sub_ctx_length _ _) ctx) as [parts stable_tail].
  cbn [entry_premises] in evidence.
  rewrite app_assoc in evidence. apply Forall_app in evidence as [auxiliary previous].
  apply (fixed_typing_fields_at_context f Γ (sg_ctx es) es e) in auxiliary.
  apply Forall_app in auxiliary as [families inverse].
  rewrite substitute_entries_cons, (IH tail stable_tail previous).
  rewrite <- sg_ctx_length. f_equal.
  eapply displayed_entry_fields_fixed; [exact head| |exact families|exact inverse].
  now apply numbered_part_fields_fixed.
Qed.
