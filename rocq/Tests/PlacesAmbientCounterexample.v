(* A projection for a cone source does not suffice when the cone value is
   malformed. Ambient substitution changes the base but preserves the
   value, whose projection stands under the eight parts of the oldest El. *)
From CaTTExp.Checker Require Import Check.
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
    |hid Z vis P over placed slice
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

Local Lemma malformed_cone_value vis hid bz :
  ~ star_term vis hid bz cone_family.
Proof.
  unfold cone_family. intro valid. inversion valid; subst; contradiction.
Qed.

Local Lemma malformed_cone_rejected hid Z :
  ~ sliced hid Z [] [bad_cone].
Proof.
  unfold bad_cone. intro valid. inversion valid; subst; try contradiction.
  eapply malformed_cone_value; eassumption.
Qed.

Local Lemma core_projection_without_visible_entries hid Z :
  lies_over hid Z [] (core Z) (id_ob (core_at [] Z)).
Proof.
  pose proof (lies_core hid Z []) as projected.
  change (lies_over hid Z [] (wk 0 (core Z)) (id_ob (core_at [] Z))) in projected.
  now rewrite wk_zero in projected.
Qed.

Theorem malformed_cone_source_has_original_projection :
  lies_over [carrier] old_base [] (val_source cone_family) (id_ob (core_at [] old_base)).
Proof.
  change (lies_over [carrier] old_base [] (unwk 1 (wk 1 (core old_base))) (id_ob (core_at [] old_base))).
  rewrite unwk_wk. apply core_projection_without_visible_entries.
Qed.

Local Definition shift i := var (S i).

Local Lemma malformed_cone_unchanged :
  sub_value (up_sub 1 shift) cone_family = cone_family.
Proof.
  change (structure (var 0)
    (Sg First [proj (sub (up_sub (1 + 7) (up_sub 1 shift)) (wk 1 (core old_base))); el Cocart After]) =
    structure (var 0) (Sg First [proj (wk 1 (core old_base)); el Cocart After])).
  now rewrite (sub_wk_across 1 7), StructureSourceWeakening.core_substitution.
Qed.

Theorem malformed_cone_source_has_no_substituted_projection q :
  ~ lies_over [carrier] new_base [] (val_source (sub_value (up_sub 1 shift) cone_family)) q.
Proof.
  rewrite malformed_cone_unchanged.
  change (~ lies_over [carrier] new_base [] (unwk 1 (wk 1 (core old_base))) q).
  rewrite unwk_wk. intros projected.
  exact (old_core_not_over_new_base _ _ _ _ _ projected eq_refl eq_refl eq_refl eq_refl).
Qed.

Theorem malformed_cone_cannot_slice_before_or_after_substitution :
  ~ sliced [carrier] old_base [] [bad_cone] /\
  ~ sliced [carrier] (sub (up_sub 1 shift) old_base) [] [sub_entry (up_sub 1 shift) bad_cone].
Proof.
  split; [apply malformed_cone_rejected|].
  change (~ sliced [carrier] new_base []
    [star_cell To (sub_value (up_sub 1 shift) cone_family) (sub_value (up_sub 1 shift) cone_family) None []]).
  rewrite malformed_cone_unchanged. apply malformed_cone_rejected.
Qed.

Example malformed_cone_slice_checker_rejects :
  sliced_b 8 [carrier] old_base [] [bad_cone] = false.
Proof. vm_compute. reflexivity. Qed.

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

Local Definition core_field := field (maps [var 0] (wk 1 (core top))) [Some 1].
Local Definition good_nested := Sg Last [core_field; carrier].
Local Definition bad_nested := Sg Last [el Cocart After; core_field; carrier].

Local Lemma good_nested_placement bz : placed LastOnly [] [] bz good_nested.
Proof.
  apply placed_sg.
  - change (all_entries LastOnly [] [] bz [core_field; carrier]).
    apply more_entries.
    + apply more_entries; [constructor|constructor; exact I].
    + unfold core_field. apply ok_field; [exact I|exact I| | |intros impossible; exfalso; apply impossible; reflexivity].
      * constructor; [|constructor].
        split; [exact (Nat.le_refl 1)|].
        exists (var 0). reflexivity.
      * apply (between_last _ _ _ _ _ [] (var 0) []).
        -- reflexivity.
        -- constructor.
        -- apply from_X. exact (carrier_at_prefix [] []).
        -- constructor.
        -- apply cov_fixed, fixed_over. exists (core top). reflexivity.
        -- exact I.
  - repeat constructor.
  - now split.
Qed.

Local Lemma good_nested_slice : sliced [] top [] (entries good_nested).
Proof.
  change (sliced [] top [] [core_field; carrier]).
  apply sliced_carrier; [constructor|]. right. now exists [Some 1].
Qed.

Example nested_last_structure_has_projection :
  lies_over [] top [] (gen good_nested 0) (gen good_nested 1).
Proof.
  apply lies_structure.
  - reflexivity.
  - apply good_nested_placement.
  - exact good_nested_slice.
Qed.

Example nested_last_structure_checker_accepts :
  lies_b 8 [] top [] (gen good_nested 0) = Some (gen good_nested 1).
Proof. vm_compute. reflexivity. Qed.

Local Lemma placement_entries m vis hid bz P :
  placed m vis hid bz P -> all_entries m vis hid bz (entries P).
Proof. now destruct 1. Qed.

Example nested_last_structure_with_el_slices_but_fails_placement :
  sliced [] top [] (entries bad_nested) /\
  ~ placed (mode_of bad_nested) [] [] (Some top) bad_nested.
Proof.
  split.
  - change (sliced [] top [] (el Cocart After :: entries good_nested)).
    apply sliced_star; [exact I|exact good_nested_slice].
  - intros valid. apply placement_entries in valid.
    change (all_entries LastOnly [] [] (Some top) [el Cocart After; core_field; carrier]) in valid.
    rename valid into members.
    inversion members as [|? ? ? ? ? ? _ head]; subst.
    inversion head. contradiction.
Qed.

Example nested_last_structure_with_el_checker_rejects :
  sliced_b 8 [] top [] (entries bad_nested) = true /\
  lies_b 8 [] top [] (gen bad_nested 0) = None.
Proof. vm_compute. auto. Qed.

Local Definition good_cone_value := structure top good_nested.
Local Definition good_cone := star_cell To good_cone_value good_cone_value None [].

Example legitimate_cone_slices : sliced [] top [] [good_cone].
Proof.
  unfold good_cone.
  eapply sliced_cone with (q := id_ob (core_at [] top)).
  - constructor.
  - unfold good_cone_value. apply structure_ok with (m := LastOnly).
    + reflexivity.
    + now right.
    + apply good_nested_placement.
    + reflexivity.
    + exact good_nested_slice.
  - change (lies_over [] top [] (unwk 1 (wk 1 (core top))) (id_ob (core_at [] top))).
    rewrite unwk_wk. apply core_projection_without_visible_entries.
Qed.

Example legitimate_cone_slice_checker_accepts :
  sliced_b 8 [] top [] [good_cone] = true.
Proof. vm_compute. reflexivity. Qed.

(* The source of the inner operation is the surrounding carrier X. Its
   projection is the surrounding companion qX, weakened under the inner
   carrier Y and its own companion. *)
Local Definition surrounding := [proj (wk 1 (core top)); carrier].
Local Definition inner_prefix := [proj (core_at (carrier :: surrounding) top); carrier].
Local Lemma inner_carrier : carrier_at inner_prefix 1.
Proof. exact (carrier_at_prefix [proj (core_at (carrier :: surrounding) top)] []). Qed.

Local Definition inner_operation := maps [var 3] (var 1).
Local Definition relative_nested :=
  Sg First (over (var 3) :: field inner_operation [Some 0] :: inner_prefix).

Local Lemma relative_nested_placement :
  placed FirstOnly surrounding [] (Some top) relative_nested.
Proof.
  apply placed_sg.
  - change (all_entries FirstOnly surrounding [] (Some top)
      (over (var 3) :: field inner_operation [Some 0] :: inner_prefix)).
    apply more_entries.
    + apply more_entries.
      * unfold inner_prefix. apply more_entries.
        -- apply more_entries; [constructor|constructor; exact I].
        -- apply ok_proj; [discriminate|apply fixed_core].
      * unfold inner_operation. apply ok_field.
        -- exact I.
        -- exact I.
        -- constructor; [|constructor]. split; [apply Nat.le_0_l|].
           exists (var 1). reflexivity.
        -- apply between_first; [reflexivity| |exact inner_carrier].
           constructor; [|constructor]. apply cov_carrier. discriminate.
        -- intros impossible. exfalso. apply impossible. reflexivity.
    + apply ok_over; discriminate.
  - repeat constructor.
  - reflexivity.
Qed.

Local Lemma relative_nested_slice :
  sliced [] top surrounding (entries relative_nested).
Proof.
  change (sliced [] top surrounding
    (over (var 3) :: field inner_operation [Some 0] :: inner_prefix)).
  apply sliced_first with (Xs := [var 3]) (i := 1) (q := var 2) (q' := var 0).
  - unfold inner_prefix. apply sliced_carrier; [constructor|now left].
  - reflexivity.
  - exact inner_carrier.
  - apply over_one.
    refine (lies_carrier [] top (inner_prefix ++ surrounding) 2
      (maps [var 0] (wk 1 (core top)))
      (carrier_at_prefix [proj (core_at (carrier :: surrounding) top); carrier; proj (wk 1 (core top))] [])
      eq_refl _).
    change (maps [var 3] (wk 3 (wk 1 (core top))) = maps [var 3] (wk 4 (core top))).
    now rewrite wk_add.
  - refine (lies_carrier [] top (inner_prefix ++ surrounding) 0
      (maps [var 0] (core_at (carrier :: surrounding) top))
      (carrier_at_prefix [proj (core_at (carrier :: surrounding) top)] surrounding) eq_refl _).
    change (maps [var 1] (wk 1 (wk 3 (core top))) = maps [var 1] (wk 4 (core top))).
    now rewrite wk_add.
  - reflexivity.
Qed.

Example nested_structure_can_use_the_surrounding_carrier :
  lies_over [] top surrounding (gen relative_nested 0) (gen relative_nested 1).
Proof.
  apply lies_structure; [|exact relative_nested_placement|exact relative_nested_slice].
  change (wk 3 (core top) = wk 1 (core (wk 2 top))).
  now rewrite <- StructureSourceWeakening.core_weakening, wk_add.
Qed.

Example relative_nested_structure_checker_accepts :
  lies_b 12 [] top surrounding (gen relative_nested 0) = Some (gen relative_nested 1).
Proof. vm_compute. reflexivity. Qed.
