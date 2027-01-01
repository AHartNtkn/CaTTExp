(* Typed boundaries of recorded structured values at the initial component. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import NamedScope BasedOrdinaryFormation LastCommaCovariance StructureSourceSubstitution StructuredValueProjectionTyping
  RecordedSourceActions CheckedSignaturePrefixes MorphismPrefixFormation PartSourceArity
  PlacesAmbientSyntax Presupposition RecordedSignatureSyntax RuleWidths SignaturePrefixes
  SignatureProjectionTyping SignatureScope Substitution SourceSubstitution StructureSourceWeakening TypedRenaming WeakeningReflection.
Import ListNotations.

Local Lemma boundary_first_base bs A B Xs X :
  base_of (view A) = Some (Xs, X) ->
  base_of (view (fst (star_boundary_types A B bs))) = Some (Xs, X).
Proof.
  revert bs A B. fix IH 1.
  intros [|a [|b bs]] A B base; try exact base.
  cbn [star_boundary_types]. apply IH.
  unfold eq_fst. now rewrite eqT_base.
Qed.

Local Lemma star_first_part_base F G bs :
  let '(start, finish) := star_ends F G in
  base_of (view (fst (star_types F G bs))) = Some ([val_total start], val_total finish).
Proof.
  unfold star_types. destruct (star_ends F G).
  now apply boundary_first_base.
Qed.

Local Lemma initial_component_context Σ Γ es e :
  0 < entry_size e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es e 0)).
Proof.
  intros positive formed.
  assert (suffix : skipn (entry_size e - 1) (sg_ctx (e :: es)) = part_ty es e 0 :: sg_ctx es).
  {
    destruct (entry_size e) as [|n] eqn:width; [lia|].
    replace (S n - 1) with n by lia.
    cbn [sg_ctx]. rewrite width. cbn [seq].
    change (rev (0 :: seq 1 n)) with (rev (seq 1 n) ++ [0]).
    rewrite map_app, <- app_assoc, skipn_app, length_map, length_rev, length_seq, Nat.sub_diag.
    now rewrite skipn_all2 by now rewrite length_map, length_rev, length_seq.
  }
  pose proof (context_suffix Σ (firstn (entry_size e - 1) (sg_ctx (e :: es)))
    (skipn (entry_size e - 1) (sg_ctx (e :: es)) ++ Γ)) as formed_tail.
  apply TypedRenaming.context_head.
  change (derivable Σ (j_ctx ((part_ty es e 0 :: sg_ctx es) ++ Γ))).
  rewrite <- suffix. apply formed_tail. now rewrite app_assoc, firstn_skipn.
Qed.

Definition value_entry (e : entry) : Prop :=
  match e with
  | over_value _ _ | over_value_first _ _ | star_cell _ _ _ _ _ | star_cell_first _ _ _ _ => True
  | _ => False
  end.

Local Lemma value_entry_initial_base_for_value es e u r :
  value_entry e -> part_sources es e 0 = [of_value u r] ->
  exists Y, base_of (view (part_ty es e 0)) = Some ([val_total u], Y).
Proof.
  destruct e as [|B|v s|A R|t|w q|t t' inverses q|k F G q bs|w q|t q|F G q bs];
    cbn [value_entry]; try contradiction; intros _ sources;
    cbn [part_sources] in sources; rewrite wk_value_zero in sources.
  - injection sources as initial _. subst w.
    cbn [part_ty]. destruct (declared es) as [[A R] i]. rewrite wk_value_zero.
    eexists; reflexivity.
  - injection sources as initial _.
    cbn [part_ty]. pose proof (star_first_part_base F G bs) as base.
    destruct (star_ends F G) as [start finish], (star_types F G bs) as [A B].
    cbn [fst] in initial, base. subst start. eexists; exact base.
  - injection sources as initial _. subst w.
    cbn [part_ty]. destruct (declared es) as [[A R] i]. rewrite wk_value_zero.
    eexists; reflexivity.
  - injection sources as initial _.
    cbn [part_ty]. unfold star_first_type. destruct (star_ends F G) as [start finish].
    cbn [fst] in initial. subst start.
    exists (val_total finish).
    change (base_of (view (fold_left (fun T ab => eqT T (fst ab) (snd ab)) bs
      (maps [val_total u] (val_total finish)))) = Some ([val_total u], val_total finish)).
    assert (base : base_of (view (maps [val_total u] (val_total finish))) =
      Some ([val_total u], val_total finish)) by reflexivity.
    revert base. generalize (maps [val_total u] (val_total finish)) as A.
    induction bs as [|[t q'] bs IH]; intros A base; [exact base|].
    cbn [fold_left]. apply IH. now rewrite eqT_base.
Qed.

Local Lemma value_entry_initial_base es e Z P r :
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  exists Y, base_of (view (part_ty es e 0)) = Some ([gen P 0], Y).
Proof. exact (value_entry_initial_base_for_value es e (structure Z P) (Some r)). Qed.

Theorem checked_initial_value_total Σ Γ d es e w r :
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  value_entry e -> part_sources es e 0 = [of_value w r] ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star).
Proof.
  intros premises shape sources.
  destruct (value_entry_initial_base_for_value es e w r shape sources) as (Y & base).
  set (A := part_ty es e 0) in *.
  assert (based : of_maps A).
  { clear -base. induction A; cbn [view base_of of_maps] in *; try discriminate; auto. }
  rewrite map_type_base in base by exact based. injection base as base.
  assert (positive : 0 < entry_size e).
  {
    clear -shape. destruct e as [|B|v s|A R|u|u q|t u bs q|k F G q bs|u q|t q|F G q bs];
      cbn [value_entry entry_size] in *; try contradiction; try lia.
    destruct k, bs; cbn; lia.
  }
  pose proof (initial_component_context Σ Γ es e positive (Forall_inv premises)) as formed.
  pose proof (displayed_map_objects_typed Σ (sg_ctx es ++ Γ) A based formed) as objects.
  rewrite base in objects. exact (Forall_inv (Forall_inv_tail objects)).
Qed.

Local Lemma placed_initial_structured_value bz es e Z P r :
  value_entry e -> entry_ok AnySignature [] [] bz es e ->
  part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  star_term es [] bz (structure Z P) /\ recorded es (gen P 0) (Some r).
Proof.
  intros shape placed sources.
  inversion placed; subst; cbn [value_entry part_sources] in *; try contradiction;
    rewrite wk_value_zero in sources.
  all: rewrite app_nil_r in *.
  - injection sources as initial selected. subst. now split.
  - injection sources as initial selected. subst. split.
    + rewrite <- initial. unfold star_ends. now destruct (star_sign F G).
    + change (recorded es (val_total (structure Z P)) (Some r)). now rewrite <- initial.
  - injection sources as initial selected. subst. now split.
  - injection sources as initial selected. subst. split.
    + rewrite <- initial. unfold star_ends. now destruct (star_sign F G).
    + change (recorded es (val_total (structure Z P)) (Some r)). now rewrite <- initial.
Qed.

(* The outer Core is ambient at a top-level prefix. The structured
   value retains its own placement and slice when used in a motive. *)
Lemma structured_value_without_outer_base es bz Z P :
  star_term es [] bz (structure Z P) -> star_term es [] None (structure Z P).
Proof.
  intro value. inversion value as [| |? ? ? ? ? m mode base placed projection slice]; subst.
  eapply structure_ok; [reflexivity| |exact placed|exact projection|exact slice].
  left. destruct base as [covariant|own].
  - now apply (covariance_without_base es bz).
  - destruct bz as [B|]; cbn in own; [|discriminate].
    injection own as <-. apply cov_fixed, fixed_over.
    rewrite app_nil_r. now exists B.
Qed.

Theorem checked_initial_structured_value Σ Γ d es e Z P r :
  any_signature (Sg d (e :: es)) -> Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  recorded es (gen P 0) (Some r) /\ over_core Z (entries P) /\
  derivable Σ (j_tm (sg_ctx es ++ Γ) (gen P 0) star).
Proof.
  intros any premises shape sources.
  destruct (any_signature_entries _ any) as [bz entries_ok].
  assert (placed : entry_ok AnySignature [] [] bz es e) by now inversion entries_ok.
  destruct (placed_initial_structured_value bz es e Z P r shape placed sources) as [value record].
  assert (core : over_core Z (entries P)) by now inversion value.
  split; [exact record|]. split; [exact core|].
  exact (checked_initial_value_total Σ Γ d es e (structure Z P) (Some r) premises shape sources).
Qed.

Theorem checked_recorded_structure_at_cut Σ Γ es Z P r :
  definitions_ok Σ -> recorded es (gen P 0) (Some r) -> over_core Z (entries P) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (gen P 0) star) ->
  let cut := source_earlier es r in
  let a := total entry_size (source_later es r) in
  exists Z0 P0,
    structure Z P = wk_value a (structure Z0 P0) /\ over_core Z0 (entries P0) /\
    derivable Σ (j_tm (sg_ctx cut ++ Γ) (gen P0 0) star) /\
    derivable Σ (j_tm (sg_ctx cut ++ Γ) (core Z0) star) /\
    derivable Σ (j_tm (sg_ctx cut ++ Γ) (gen P0 1) (maps [gen P0 0] (core Z0))).
Proof.
  intros checked record core total_typed earlier a.
  destruct (recorded_structure_weakening es Z P r record core) as (Z0 & P0 & image & core0).
  fold a in image. exists Z0, P0. split; [exact image|]. split; [exact core0|].
  assert (target : gen P 0 = wk a (gen P0 0)).
  { exact (f_equal val_total image). }
  assert (layout : source_later es r ++ earlier = es) by apply firstn_skipn.
  assert (typed : derivable Σ (j_tm (sg_ctx earlier ++ Γ) (gen P0 0) star)).
  {
    set (front := firstn a (sg_ctx es)).
    assert (prefix_width : length front = a).
    {
      unfold front. rewrite length_firstn, sg_ctx_length, <- layout at 1.
      rewrite total_entry_size_app. lia.
    }
    assert (suffix : skipn a (sg_ctx es) = sg_ctx earlier).
    { unfold a. pose proof (signature_context_suffix (source_later es r) earlier) as cut. now rewrite layout in cut. }
    assert (contexts : front ++ sg_ctx earlier = sg_ctx es).
    { unfold front. now rewrite <- suffix, firstn_skipn. }
    apply (strengthen_weakened_term Σ front (sg_ctx earlier ++ Γ) _ _ checked).
    rewrite app_assoc, contexts, prefix_width, <- target. exact total_typed.
  }
  split; [exact typed|].
  pose proof (StructuredValueProjectionTyping.structured_value_projection_typed Σ
    (sg_ctx earlier ++ Γ) Z0 P0 checked core0 typed) as boundary.
  rewrite LastCommaCovariance.structure_source_is_core in boundary by exact core0.
  exact boundary.
Qed.

Theorem checked_initial_structure_at_record Σ Γ d es e Z P r :
  definitions_ok Σ -> any_signature (Sg d (e :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  value_entry e -> part_sources es e 0 = [of_value (structure Z P) (Some r)] ->
  let cut := source_earlier es r in
  let a := total entry_size (source_later es r) in
  exists Z0 P0,
    structure Z P = wk_value a (structure Z0 P0) /\ over_core Z0 (entries P0) /\
    derivable Σ (j_tm (sg_ctx cut ++ Γ) (gen P0 0) star) /\
    derivable Σ (j_tm (sg_ctx cut ++ Γ) (core Z0) star) /\
    derivable Σ (j_tm (sg_ctx cut ++ Γ) (gen P0 1) (maps [gen P0 0] (core Z0))).
Proof.
  intros checked any premises shape sources.
  destruct (checked_initial_structured_value Σ Γ d es e Z P r any premises shape sources)
    as (record & core & total_typed).
  exact (checked_recorded_structure_at_cut Σ Γ es Z P r checked record core total_typed).
Qed.

Theorem instantiate_checked_structure_boundary Σ Γ Δ σ Z P :
  definitions_ok Σ -> over_core Z (entries P) ->
  derivable Σ (j_tm (Δ ++ Γ) (gen P 0) star) -> derivable Σ (j_args Γ σ Δ) ->
  let w := sub_value (at_ σ) (structure Z P) in
  derivable Σ (j_tm Γ (val_total w) star) /\
  derivable Σ (j_tm Γ (val_source w) star) /\
  derivable Σ (j_tm Γ (val_map w) (maps [val_total w] (val_source w))).
Proof.
  intros checked core typed args w.
  destruct (StructuredValueProjectionTyping.structured_value_projection_typed Σ
    (Δ ++ Γ) Z P checked core typed) as [source projection].
  pose proof (substitute_relative_term Σ Γ Δ σ (gen P 0) star checked args typed) as total.
  split; [exact total|].
  assert (source_image : val_source w = sub (at_ σ) (val_source (structure Z P))).
  { unfold w. now apply StructureSourceSubstitution.structure_source_substitution. }
  rewrite source_image.
  split.
  - exact (substitute_relative_term Σ Γ Δ σ _ star checked args source).
  - exact (substitute_relative_term Σ Γ Δ σ _ _ checked args projection).
Qed.

(* Both components use the same prefix action. The first part contributes
   one synthetic argument to each list, outside the recorded prefix. *)
Theorem structured_source_after_first_part d es head Z P r σ τ h ones x y f u :
  entry_size head = 1 -> mor_size head = 1 ->
  recorded es (gen P 0) (Some r) -> over_core Z (entries P) ->
  source_map self_pull d (head :: es) (x :: σ) (y :: τ) (f :: h) (u :: ones)
    (of_value (wk_value 1 (structure Z P)) (Some r)) =
  source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some r)).
Proof.
  intros head_width morphism_width record core.
  destruct (recorded_structure_weakening es Z P r record core) as (Z0 & P0 & shape & _).
  destruct record as [bound _].
  set (newer := length es - r).
  set (a := total entry_size (firstn newer es)).
  set (w := structure Z0 P0).
  change (structure Z P = wk_value a w) in shape. rewrite shape.
  assert (weaken : wk_value 1 (wk_value a w) = wk_value (S a) w).
  {
    unfold wk_value. rewrite !ren_value_as_sub.
    apply StructureSourceSubstitution.sub_value_comp. intros i.
    reflexivity.
  }
  rewrite weaken.
  assert (newer_head : length (head :: es) - r = S newer) by (unfold newer; cbn [length]; lia).
  change (source_map self_pull d (head :: es) (x :: σ) (y :: τ) (f :: h) (u :: ones)
    (of_value (structure (wk (S a) Z0) (wk_sg (S a) P0)) (Some r)) =
    source_map self_pull d es σ τ h ones
      (of_value (structure (wk a Z0) (wk_sg a P0)) (Some r))).
  cbv beta iota zeta delta [source_map]. rewrite newer_head. fold newer.
  cbn [firstn skipn total]. rewrite head_width, morphism_width. fold a.
  cbn [Nat.add skipn]. now rewrite !lower_weakened_structure.
Qed.
