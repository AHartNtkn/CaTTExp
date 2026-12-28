(* The raw [sliced] relation admits a cone with a malformed structure value.
   Its ambient substitution changes the base but preserves the putative
   projection, which stands under the eight parts of the oldest El. *)
From CaTTExp.Kernel Require Import Places Rules.
From CaTTExp.Facts Require Import SignatureScope SourceSubstitution StructureSourceWeakening.

Local Definition old_base := op 42 [var 0; var 1].
Local Definition new_base := op 42 [var 0; var 2].
Local Definition cone_family :=
  structure (var 0) (Sg First [proj (wk 1 (core old_base)); el Cocart After]).
Local Definition bad_cone := star_cell To cone_family cone_family None [].

Local Definition initial_target t :=
  match t with
  | gen P _ => match rev (entries P) with
      | carrier :: field (maps _ B) _ :: _ => Some B
      | _ => None
      end
  | _ => None
  end.

Local Lemma initial_target_core Z :
  initial_target (core Z) = Some (wk 1 Z).
Proof. reflexivity. Qed.

Local Lemma core_base_injective Z Z' : core Z = core Z' -> Z = Z'.
Proof.
  intros same. apply (f_equal initial_target) in same.
  rewrite !initial_target_core in same. injection same as same.
  apply (f_equal (unwk 1)) in same. now rewrite !unwk_wk in same.
Qed.

Local Lemma old_core_mentions_carrier : ~ over_ctx 1 (core old_base).
Proof.
  intro fixed.
  pose proof (StructureSourceWeakening.core_weakening_reflection 1 old_base fixed) as same.
  discriminate same.
Qed.

Local Lemma old_core_not_over_core Z :
  ~ over_core Z (entries (core_sg old_base)).
Proof.
  change (maps [var 0] (wk 1 old_base) = maps [var 0] (wk 1 (core Z)) -> False).
  intros same. injection same as same.
  apply (f_equal (unwk 1)) in same. rewrite !unwk_wk in same.
  discriminate same.
Qed.

Local Definition generated_arity t :=
  match t with gen P _ => length (entries P) | _ => 0 end.

Local Lemma old_core_not_total vis hid bz w :
  star_term vis hid bz w -> vis = [] -> hid = [carrier] -> val_total w <> core old_base.
Proof.
  revert vis hid bz w.
  fix Values 5 with (Families (vis hid : list entry) (bz : option tm) (N : tm) (F : family)
    (valid : family_ok vis hid bz N F) {struct valid} :
    vis = [] -> hid = [carrier] -> fam_total F <> core old_base).
  - intros vis hid bz w valid. destruct valid as
      [vis hid bz So t N F family | vis hid bz N F family | vis hid bz Z P m].
    + intros _ _ same. apply (f_equal generated_arity) in same. discriminate same.
    + apply (Families _ _ _ _ _ family).
    + intros _ _ same. change (gen P 0 = gen (core_sg old_base) 0) in same.
      injection same as ->.
      match goal with
      | over : over_core ?Z (entries (core_sg old_base)) |- _ =>
        exact (old_core_not_over_core Z over)
      end.
  - intros vis hid bz N F valid. destruct valid as
      [vis hid bz N v s G base data width | vis hid bz i F family | vis hid bz w some valid].
    + intros -> -> same. apply old_core_mentions_carrier.
      change (part_of G 0 = core old_base) in same. rewrite <- same.
      apply Forall_forall with (x := part_of G 0) in data.
      * exact data.
      * unfold part_of. apply nth_In. rewrite width. unfold fib_size. lia.
    + intros -> -> _. destruct i as [|[|i]]; discriminate family.
    + intros -> ->. cbn [total] in *. change (val_total (wkv 0 w) <> core old_base).
      rewrite wk_value_zero. exact (Values _ _ _ _ valid eq_refl eq_refl).
Qed.

Local Lemma old_core_not_over_new_base hid Z vis S q :
  lies_over hid Z vis S q ->
  hid = [carrier] -> Z = new_base -> vis = [] -> S <> core old_base.
Proof.
  intros valid. destruct valid as
    [hid Z vis
    |hid Z vis i A carrier found type
    |hid Z vis i F q family child
    |hid Z vis w term base
    |hid Z vis flip S k q child
    |hid Z vis P over slice
    |hid Z vis flip g N X P n x q child side
    |hid Z vis flip N X F x M G r q child fixed].
  - intros _ -> -> same. change (wk 0 (core new_base) = core old_base) in same.
    rewrite wk_zero in same. apply core_base_injective in same. discriminate same.
  - intros _ _ _ same. discriminate same.
  - intros _ _ -> _. discriminate family.
  - intros -> _ -> same. cbn [total] in same. rewrite wk_zero in same.
    exact (old_core_not_total _ _ _ _ term eq_refl eq_refl same).
  - intros _ _ _ same. destruct flip; apply (f_equal generated_arity) in same; discriminate same.
  - intros _ _ -> same. change (gen P 0 = gen (core_sg old_base) 0) in same.
    injection same as ->. rewrite wk_zero in over. exact (old_core_not_over_core _ over).
  - intros _ _ _ same. destruct flip; apply (f_equal generated_arity) in same; discriminate same.
  - intros _ _ _ same. destruct flip; apply (f_equal generated_arity) in same; discriminate same.
Qed.

Theorem raw_sliced_ambient_substitution_fails :
  let f i := var (S i) in
  sliced [carrier] old_base [] [bad_cone] /\
  ~ sliced [carrier] (sub (up_sub 1 f) old_base) [] [sub_entry (up_sub 1 f) bad_cone].
Proof.
  intros f. split.
  - unfold bad_cone.
    eapply sliced_cone with (q := id_ob (core_at [] old_base)); [constructor|].
    change (lies_over [carrier] old_base [] (unwk 1 (wk 1 (core old_base))) (id_ob (core_at [] old_base))).
    rewrite unwk_wk. pose proof (lies_core [carrier] old_base []) as core_projection.
    change (lies_over [carrier] old_base [] (wk 0 (core old_base)) (id_ob (core_at [] old_base))) in core_projection.
    exact (eq_ind _ (fun T => lies_over [carrier] old_base [] T (id_ob (core_at [] old_base)))
      core_projection _ (wk_zero (core old_base))).
  - assert (unchanged : sub_value (up_sub 1 f) cone_family = cone_family).
    { change (structure (var 0)
        (Sg First [proj (sub (up_sub (1 + 7) (up_sub 1 f)) (wk 1 (core old_base))); el Cocart After]) =
        structure (var 0) (Sg First [proj (wk 1 (core old_base)); el Cocart After])).
      now rewrite (sub_wk_across 1 7), StructureSourceWeakening.core_substitution. }
    change (~ sliced [carrier] new_base []
      [star_cell To (sub_value (up_sub 1 f) cone_family) (sub_value (up_sub 1 f) cone_family) None []]).
    rewrite unchanged.

    intros valid. inversion valid; subst; try contradiction.
    match goal with
    | over : lies_over [carrier] new_base _ (val_source cone_family) ?projection |- False =>
      change (lies_over [carrier] new_base [] (unwk 1 (wk 1 (core old_base))) projection) in over;
      rewrite unwk_wk in over;
      exact (old_core_not_over_new_base _ _ _ _ _ over eq_refl eq_refl eq_refl eq_refl)
    end.
Qed.

Theorem raw_slice_counterexample_violates_placement m vis hid bz :
  ~ all_entries m vis hid bz [bad_cone].
Proof.
  intros valid. inversion valid as [|? ? ? ? ? ? _ head]; subst.
  unfold bad_cone in head. inversion head; subst.
  match goal with
  | H : star_term _ _ _ cone_family |- _ =>
    unfold cone_family in H; inversion H; subst; contradiction
  end.
Qed.

(* The raw witness in [lies_value] can insert fibration data which no
   enclosing typing premise sees. Here even the projection is unbound. *)
Theorem raw_lies_over_allows_an_unbound_projection :
  lies_over [] top [] top (var 0) /\
  ~ derivable [] (j_tm [] (var 0) (maps [top] (core top))).
Proof.
  split.
  - apply (lies_value [] top [] (itself (core top)
      (Fam Cocart After [top; top; top; top; top; top; var 0; top]))).
    + apply itself_ok, family_over.
      * exists (core top). apply wk_zero.
      * assert (fixed : forall t, over_ctx 0 t) by (intros t; exists t; apply wk_zero).
        repeat constructor; apply fixed.
      * reflexivity.
    + reflexivity.
  - intros typed. inversion typed as [? ? row _]; subst.
    inversion row; subst.
    match goal with H : rule_tm _ [] (var 0) = Some _ |- _ => discriminate H end.
Qed.
