(* Assembly of component scope from checked source records at the cut. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import IdentityComponentScope MorphismCheckedAtomScope
  MorphismComponentTypesScope MorphismScope ScopeTraversal SignaturePrefixes StructureSourceScope.

Definition ordinary_component_sources_scope :=
  forall n m d es e j bz,
    e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
    all_entries m [] [] bz (e :: es) ->
    scoped_sg n (Sg d (e :: es)) -> scoped_ctx n (sg_ctx (e :: es)) ->
    exists Xs Z,
      base_of (view (part_ty es e j)) = Some (Xs, Z) /\
      length (part_sources es e j) <= length Xs /\
      Forall (scoped_recorded_source n (cut e j es)) (part_sources es e j).

Lemma morphism_component_scope_from_sources
    (source_parts : ordinary_component_sources_scope)
    (self_scope : forall n E Y q, scoped_tm n E -> scoped_tm n Y -> scoped_tm n q ->
      scoped_tm n (fst (self_pull E Y q))) :
  morphism_component_scope.
Proof.
  intros n m d es e j σ τ h ones bz index placed signature context σ_width σ_scope
    τ_width τ_scope h_width h_scope ones_width ones_scope.
  destruct (Nat.le_gt_cases (mor_size e) 2) as [ordinary|fibration].
  2: {
    assert (exists v s, e = el v s) as [v [s ->]]
      by (destruct e; cbn [mor_size] in fibration; try lia; eauto).
    eapply el_component_type_scope; eassumption.
  }
  assert (e = carrier \/ e <> carrier) as [->|noncarrier] by (destruct e; auto; right; discriminate).
  { apply carrier_component_type_scope; assumption. }
  destruct (source_parts n m d es e j bz noncarrier ordinary index placed signature context)
    as [Xs [Z [base [arity source_scope]]]].
  destruct (cut_width es e j ordinary index) as [cut_types cut_components].
  assert (part_index : j < entry_size e).
  { destruct e; try (destruct k, bs); cbn [mor_size entry_size] in *; try lia; contradiction. }
  assert (part_scope : scoped_ty (total entry_size (cut e j es)+n) (part_ty es e j)).
  {
    rewrite cut_types.
    exact (signature_part_scope n es e j context part_index).
  }
  set (k := entry_size e-j).
  assert (σ'_width : length (skipn k σ) = total entry_size (cut e j es)).
  { rewrite length_skipn, σ_width, cut_types. cbn [total]. unfold k. lia. }
  assert (τ'_width : length (skipn k τ) = total entry_size (cut e j es)).
  { rewrite length_skipn, τ_width, cut_types. cbn [total]. unfold k. lia. }
  assert (σx : scoped_tm n (nth (k-1) σ (var 0))).
  { apply scoped_args_nth_default; [exact σ_scope|cbn [total] in σ_width; unfold k; lia]. }
  assert (τy : scoped_tm n (nth (k-1) τ (var 0))).
  { apply scoped_args_nth_default; [exact τ_scope|cbn [total] in τ_width; unfold k; lia]. }
  assert (regular : comp_ty d es e j σ τ h ones =
    comp_at self_pull d (cut e j es) (Atom (part_ty es e j) (part_sources es e j))
      (skipn k σ) (skipn k τ) h ones (nth (k-1) σ (var 0)) (nth (k-1) τ (var 0))).
  { destruct e; try contradiction; cbn [mor_size] in ordinary; try lia; reflexivity. }
  rewrite regular.
  eapply (comp_at_scope_from_records n self_pull d (cut e j es)
    (Atom (part_ty es e j) (part_sources es e j))
    (skipn k σ) (skipn k τ) h ones _ _ Xs Z);
    try eassumption; try (rewrite cut_components; lia); try now apply scoped_args_skipn.
  now apply cut_scoped.
Qed.

Lemma identity_component_scope_from_sources
    (source_parts : ordinary_component_sources_scope)
    (self_scope : self_pull_display_scope) :
  identity_component_scope.
Proof.
  intros n m d es e j σ ones bz index placed signature context σ_width σ_scope
    ones_width ones_scope.
  destruct (Nat.le_gt_cases (mor_size e) 2) as [ordinary|fibration].
  2: {
    assert (exists v s, e = el v s) as [v [s ->]]
      by (destruct e; cbn [mor_size] in fibration; try lia; eauto).
    eapply identity_el_scope; eassumption.
  }
  assert (e = carrier \/ e <> carrier) as [->|noncarrier] by (destruct e; auto; right; discriminate).
  { apply identity_carrier_scope; assumption. }
  destruct (source_parts n m d es e j bz noncarrier ordinary index placed signature context)
    as [Xs [Z [base [arity source_scope]]]].
  destruct (cut_width es e j ordinary index) as [cut_types cut_components].
  assert (part_index : j < entry_size e).
  { destruct e; try (destruct k, bs); cbn [mor_size entry_size] in *; try lia; contradiction. }
  assert (part_scope : scoped_ty (total entry_size (cut e j es)+n) (part_ty es e j)).
  { rewrite cut_types. exact (signature_part_scope n es e j context part_index). }
  set (k := entry_size e-j).
  assert (σ'_width : length (skipn k σ) = total entry_size (cut e j es)).
  { rewrite length_skipn, σ_width, cut_types. cbn [total]. unfold k. lia. }
  assert (σx : scoped_tm n (nth (k-1) σ (var 0))).
  { apply scoped_args_nth_default; [exact σ_scope|cbn [total] in σ_width; unfold k; lia]. }
  assert (regular : one_comp d es e j σ ones =
    one_at self_pull d (cut e j es) (Atom (part_ty es e j) (part_sources es e j))
      (skipn k σ) ones (nth (k-1) σ (var 0))).
  { destruct e; try contradiction; cbn [mor_size] in ordinary; try lia; reflexivity. }
  rewrite regular.
  eapply (one_at_scope_from_records n self_pull d (cut e j es)
    (Atom (part_ty es e j) (part_sources es e j)) (skipn k σ) ones _ Xs Z);
    try eassumption; try (rewrite cut_components; lia); try now apply scoped_args_skipn.
  - intros n' E Y q E_scope Y_scope q_scope.
    exact (Logic.proj1 (self_scope n' E Y q E_scope Y_scope q_scope)).
  - now apply cut_scoped.
Qed.
