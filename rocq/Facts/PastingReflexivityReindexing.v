(* A canonical reflexivity coherence stores its point, its output, and
   its inputs in newest-first order. Reflecting the inputs reindexes
   those bound object names and permutes their actual arguments. *)
From CaTTExp.Kernel Require Import Coherence Equal Rules.
From CaTTExp.Facts Require Import ContractionJoining ContractionReflexivityTyping Equality NamedScope
  PastingDuality PastingOrientedContractions PastingVariableAnnotations ReflexivityDirected ReflexivityTemplate
  RenamingSyntax.
Import ListNotations.

Definition multimap_reflexivity_levels n :=
  repeat star (S n) ++ [maps (vs 0 n) (var n)].

Definition multimap_reflexivity_context n := tel_ctx (multimap_reflexivity_levels n).

Definition multimap_reflexivity_result n g :=
  lower_ty (length (multimap_reflexivity_levels n))
    (cell Eq g (maps (vs 0 n) (var n)) (var (S n)) (var (S n))).

Lemma refl_at_multimap_template g xs Z point :
  refl_at g (maps xs Z) point =
  coh (multimap_reflexivity_context (length xs)) (multimap_reflexivity_result (length xs) g)
    (point :: Z :: rev xs).
Proof.
  unfold refl_at, refl, over_generic, generic, generic_ctx, generic_faces, shape_args,
    face_args, shape_size, dim, eq_, ty_of, gencoh; cbn [view faces set_gap inputs base_of
      gap_of length seq combine map flat_map fold_left base_ty].
  rewrite !app_nil_r, Nat.add_0_r. cbn [Nat.add].
  rewrite !rev_app_distr. reflexivity.
Qed.

Local Lemma multimap_reflexivity_context_length n :
  length (multimap_reflexivity_context n) = S (S n).
Proof.
  unfold multimap_reflexivity_context, multimap_reflexivity_levels.
  rewrite tel_ctx_length, length_app, repeat_length. cbn [length]. lia.
Qed.

Local Lemma multimap_reflexivity_reflected_gap n g :
  exists B l r,
    orient_free_ty Mirror (multimap_reflexivity_result n g) =
    cell Eq (n - g) B l r.
Proof.
  set (width := length (multimap_reflexivity_levels n)).
  set (B := lower_ty width (maps (vs 0 n) (var n))).
  set (x := lower width (var (S n))).
  change (exists C left right,
    cell Eq (declaration_arity B - g) (orient_free_ty Mirror B)
      (if orient_exchanges Mirror B then orient_free_tm Mirror x else orient_free_tm Mirror x)
      (if orient_exchanges Mirror B then orient_free_tm Mirror x else orient_free_tm Mirror x) =
    cell Eq (n - g) C left right).
  assert (arity : declaration_arity B = n).
  { unfold B, lower_ty.
    pose proof (Logic.proj1 (PastingDuality.traversal_orient_declaration _
      (fun f i => var (f i)) up_ren (fun i => width - 1 - i) Mirror
      (maps (vs 0 n) (var n)))) as width'.
    change (declaration_arity B = length (vs 0 n)) in width'.
    unfold vs in width'. now rewrite length_map, length_seq in width'. }
  rewrite arity. do 3 eexists. reflexivity.
Qed.

Definition reflect_reflexivity_args {A} (xs : list A) :=
  match xs with point :: output :: inputs => point :: output :: rev inputs | _ => xs end.

(* This comparison uses only data bound by the coherence. Unrelated
   templates retain their already oriented declarations and arguments. *)
Definition reindex_reflexivity_template sym D A D' A' (s : list tm) :=
  match sym, A with
  | Mirror, cell Eq g _ _ _ =>
      let n := length D - 2 in
      if leqb eqty D (map (orient_free_ty Mirror) (multimap_reflexivity_context n)) &&
         eqty A (orient_free_ty Mirror (multimap_reflexivity_result n (n - g)))
      then coh (multimap_reflexivity_context n) (multimap_reflexivity_result n g)
               (reflect_reflexivity_args s)
      else coh D' A' s
  | _, _ => coh D' A' s
  end.

Fixpoint reindex_reflexivity_tm sym t :=
  match t with
  | coh D A s => reindex_reflexivity_template sym D A
      (map (reindex_reflexivity_ty sym) D) (reindex_reflexivity_ty sym A)
      (map (reindex_reflexivity_tm sym) s)
  | _ => t
  end
with reindex_reflexivity_ty sym A :=
  match A with
  | star => star
  | maps xs Z => maps (map (reindex_reflexivity_tm sym) xs) (reindex_reflexivity_tm sym Z)
  | cell k g B x y => cell k g (reindex_reflexivity_ty sym B)
      (reindex_reflexivity_tm sym x) (reindex_reflexivity_tm sym y)
  end.

Definition orient_reindexed_tm sym t := reindex_reflexivity_tm sym (orient_free_tm sym t).
Definition orient_reindexed_ty sym A := reindex_reflexivity_ty sym (orient_free_ty sym A).

Local Lemma reindex_mirrored_reflexivity_template n g s :
  g <= n ->
  reindex_reflexivity_tm Mirror
    (coh (map (orient_free_ty Mirror) (multimap_reflexivity_context n))
      (orient_free_ty Mirror (multimap_reflexivity_result n g)) s) =
  coh (multimap_reflexivity_context n) (multimap_reflexivity_result n (n - g))
    (reflect_reflexivity_args (map (reindex_reflexivity_tm Mirror) s)).
Proof.
  intros bounded. cbn [reindex_reflexivity_tm].
  set (A := orient_free_ty Mirror (multimap_reflexivity_result n g)).
  destruct (multimap_reflexivity_reflected_gap n g) as (B & x & y & annotation).
  change (A = cell Eq (n - g) B x y) in annotation.
  unfold reindex_reflexivity_template. rewrite annotation.
  rewrite length_map, multimap_reflexivity_context_length.
  replace (S (S n) - 2) with n by lia.
  replace (n - (n - g)) with g by lia.
  rewrite <- annotation.
  rewrite (Logic.proj2 (leqb_eq eqty eqty_eq _ _) eq_refl),
    (Logic.proj2 (eqty_eq _ _) eq_refl).
  reflexivity.
Qed.

Lemma reindex_reflexivity_input_map {A B} (f : A -> B) xs :
  reflect_reflexivity_args (map f xs) = map f (reflect_reflexivity_args xs).
Proof.
  destruct xs as [|point [|output inputs]]; [reflexivity|reflexivity|].
  cbn [map reflect_reflexivity_args]. now rewrite map_rev.
Qed.

Theorem mirror_reindexed_multimap_reflexivity g xs Z point :
  g <= length xs ->
  orient_reindexed_tm Mirror (refl_at g (maps xs Z) point) =
  refl_at (length xs - g) (orient_reindexed_ty Mirror (maps xs Z))
    (orient_reindexed_tm Mirror point).
Proof.
  intros bounded. rewrite refl_at_multimap_template.
  unfold orient_reindexed_tm at 1. cbn [orient_free_tm map].
  rewrite reindex_mirrored_reflexivity_template by exact bounded.
  unfold orient_reindexed_ty. cbn [orient_free_ty orient_inputs reindex_reflexivity_ty].
  rewrite refl_at_multimap_template, length_map, length_rev, length_map.
  cbn [reflect_reflexivity_args map].
  rewrite !map_rev, !map_map. reflexivity.
Qed.

Local Lemma reindex_template_substitution sym D A D' A' s f :
  reindex_reflexivity_template sym D A D' A' (map (sub f) s) =
  sub f (reindex_reflexivity_template sym D A D' A' s).
Proof.
  destruct sym, A as [|Xs Y|[|] g B x y]; try reflexivity.
  cbn [reindex_reflexivity_template].
  destruct (leqb _ _ _ && eqty _ _); [|reflexivity].
  now rewrite reindex_reflexivity_input_map.
Qed.

Section ReindexSubstitution.
Context (sym : pasting_symmetry) (f : nat -> tm).

Local Fixpoint reindex_tm_substitution t (free : operation_free t) {struct free} :
  reindex_reflexivity_tm sym (sub f t) =
  sub (fun x => reindex_reflexivity_tm sym (f x)) (reindex_reflexivity_tm sym t)
with reindex_ty_substitution A (free : operation_free_ty A) {struct free} :
  reindex_reflexivity_ty sym (sub_ty f A) =
  sub_ty (fun x => reindex_reflexivity_tm sym (f x)) (reindex_reflexivity_ty sym A).
Proof.
  - destruct free as [x|D A s _ _ args]; [reflexivity|].
    cbn [sub tr_tm reindex_reflexivity_tm]. rewrite <- reindex_template_substitution.
    f_equal. induction args as [|t s free _ tail]; [reflexivity|].
    cbn [map]. now rewrite (reindex_tm_substitution t free), tail.
  - destruct free as [|Xs Y args target|k g B x y base source target]; [reflexivity| |].
    + change (maps (map (reindex_reflexivity_tm sym) (map (sub f) Xs))
        (reindex_reflexivity_tm sym (sub f Y)) =
        maps (map (sub (fun x => reindex_reflexivity_tm sym (f x)))
          (map (reindex_reflexivity_tm sym) Xs))
          (sub (fun x => reindex_reflexivity_tm sym (f x)) (reindex_reflexivity_tm sym Y))).
      rewrite (reindex_tm_substitution Y target). f_equal.
      induction args as [|t s free _ tail]; cbn [map]; [reflexivity|].
      now rewrite (reindex_tm_substitution t free), tail.
    + change
        (cell k g (reindex_reflexivity_ty sym (sub_ty f B))
          (reindex_reflexivity_tm sym (sub f x)) (reindex_reflexivity_tm sym (sub f y)) =
         cell k g (sub_ty (fun i => reindex_reflexivity_tm sym (f i)) (reindex_reflexivity_ty sym B))
           (sub (fun i => reindex_reflexivity_tm sym (f i)) (reindex_reflexivity_tm sym x))
           (sub (fun i => reindex_reflexivity_tm sym (f i)) (reindex_reflexivity_tm sym y))).
      now rewrite (reindex_ty_substitution B base), (reindex_tm_substitution x source),
        (reindex_tm_substitution y target).
Qed.
End ReindexSubstitution.

Local Lemma orient_inputs_forall {A} sym (P : A -> Prop) xs :
  Forall P xs -> Forall P (orient_inputs sym xs).
Proof. destruct sym; cbn [orient_inputs]; [tauto|apply Forall_rev]. Qed.

Section OrientationFree.
Context (sym : pasting_symmetry).

Local Fixpoint oriented_free_term t (free : operation_free t) {struct free} :
  operation_free (orient_free_tm sym t)
with oriented_free_type A (free : operation_free_ty A) {struct free} :
  operation_free_ty (orient_free_ty sym A).
Proof.
  - destruct free as [x|D A s declarations annotation args]; [constructor|].
    cbn [orient_free_tm]. constructor.
    + induction declarations; cbn [map]; constructor.
      * now apply oriented_free_type.
      * exact IHdeclarations.
    + now apply oriented_free_type.
    + induction args; cbn [map]; constructor.
      * now apply oriented_free_term.
      * exact IHargs.
  - destruct free as [|Xs Y args target|k g A x y base source target]; [constructor| |].
    + cbn [orient_free_ty]. constructor.
      * apply orient_inputs_forall. induction args; cbn [map]; constructor.
        -- now apply oriented_free_term.
        -- exact IHargs.
      * now apply oriented_free_term.
    + cbn [orient_free_ty]. destruct (orient_exchanges sym A);
        constructor; auto using oriented_free_type, oriented_free_term.
Qed.
End OrientationFree.

Theorem orient_reindexed_term_substitution sym f t :
  operation_free t ->
  orient_reindexed_tm sym (sub f t) =
  sub (fun x => orient_reindexed_tm sym (f x)) (orient_reindexed_tm sym t).
Proof.
  intros free. unfold orient_reindexed_tm.
  rewrite orient_free_term_substitution by exact free.
  apply reindex_tm_substitution, oriented_free_term, free.
Qed.

Theorem orient_reindexed_type_substitution sym f A :
  operation_free_ty A ->
  orient_reindexed_ty sym (sub_ty f A) =
  sub_ty (fun x => orient_reindexed_tm sym (f x)) (orient_reindexed_ty sym A).
Proof.
  intros free. unfold orient_reindexed_ty, orient_reindexed_tm.
  rewrite orient_free_type_substitution by exact free.
  apply reindex_ty_substitution, oriented_free_type, free.
Qed.

Local Lemma reindexed_variable sym x : orient_reindexed_tm sym (var x) = var x.
Proof. reflexivity. Qed.

Local Lemma reindexed_variable_inversion sym t x :
  orient_reindexed_tm sym t = var x -> t = var x.
Proof.
  destruct t; unfold orient_reindexed_tm; cbn [orient_free_tm reindex_reflexivity_tm];
    try discriminate; [now intros ->|].
  unfold reindex_reflexivity_template.
  lazymatch goal with |- context [match orient_free_ty sym ?A with _ => _ end] =>
    destruct sym, (orient_free_ty Mirror A) as [|xs Z|[|] g B l r]; try discriminate
  end.
  destruct (_ && _); discriminate.
Qed.

Local Lemma reindex_variable_annotation sym A :
  variable_annotation A ->
  reindex_reflexivity_ty sym (orient_declaration sym A) = orient_declaration sym A.
Proof.
  induction A as [|xs Z|k g B IH x y]; [reflexivity| |].
  - intros (inputs & output & -> & ->).
    cbn [orient_declaration reindex_reflexivity_ty].
    rewrite PastingOrientedContractions.orient_inputs_map, map_map. reflexivity.
  - destruct x, y; try contradiction. intros [_ annotated].
    specialize (IH annotated).
    assert (cell_vars : forall j C a b,
      reindex_reflexivity_ty sym (cell k j C (var a) (var b)) =
      cell k j (reindex_reflexivity_ty sym C) (var a) (var b)) by reflexivity.
    destruct B as [|xs Z|q h B t u]; [reflexivity| |].
    + rewrite PastingDuality.orient_declaration_cell by discriminate.
      destruct (exchange_faces sym (levels (maps xs Z))); now rewrite cell_vars, IH.
    + rewrite PastingDuality.orient_declaration_cell by discriminate.
      destruct (exchange_faces sym (levels (cell q h B t u))); now rewrite cell_vars, IH.
Qed.

Local Lemma reindexed_variable_annotation sym A :
  variable_annotation A -> orient_reindexed_ty sym A = orient_declaration sym A.
Proof.
  intros annotated. unfold orient_reindexed_ty.
  rewrite PastingOrientedContractions.orient_variable_annotation by exact annotated.
  now apply reindex_variable_annotation.
Qed.

Local Lemma reindexed_dimension sym A :
  contraction_dimension (orient_reindexed_ty sym A) = contraction_dimension A.
Proof.
  assert (reindex_dimension : forall B, contraction_dimension (reindex_reflexivity_ty sym B) =
        contraction_dimension B).
  { induction B; cbn [reindex_reflexivity_ty contraction_dimension]; congruence. }
  unfold orient_reindexed_ty.
  now rewrite reindex_dimension, PastingOrientedContractions.orient_free_dimension.
Qed.

Local Lemma reindexed_is_eq sym A :
  is_eq (orient_reindexed_ty sym A) <-> is_eq A.
Proof. now destruct A. Qed.

Theorem orient_reindexed_object_reflexivity sym g u :
  orient_reindexed_tm sym (refl_at g star u) =
  refl_at (orient_gap sym 0 g) star (orient_reindexed_tm sym u).
Proof.
  unfold orient_reindexed_tm.
  rewrite orient_object_reflexivity. destruct sym; reflexivity.
Qed.

Local Lemma multimap_reflexivity_context_cons n :
  multimap_reflexivity_context n =
  lower_ty (S n) (maps (vs 0 n) (var n)) :: repeat star (S n).
Proof.
  unfold multimap_reflexivity_context, multimap_reflexivity_levels.
  rewrite tel_ctx_app, repeat_length. cbn [tel_ctx_from].
  unfold tel_ctx. rewrite ContractionReflexivityTyping.reflexivity_tel_stars, app_nil_r.
  reflexivity.
Qed.

Local Lemma total_dual_varlist_renaming j n :
  orient_reindexed_ty TotalDual (lower_ty j (maps (vs 0 n) (var n))) =
  lower_ty j (maps (vs 0 n) (var n)).
Proof.
  unfold orient_reindexed_ty, lower_ty, vs.
  change (reindex_reflexivity_ty TotalDual
    (orient_free_ty TotalDual (maps (map (ren (fun i => j - 1 - i)) (map var (seq 0 n)))
      (var (j - 1 - n)))) =
    maps (map (ren (fun i => j - 1 - i)) (map var (seq 0 n))) (var (j - 1 - n))).
  rewrite map_map. cbn [orient_free_ty orient_inputs reindex_reflexivity_ty].
  rewrite !map_map. reflexivity.
Qed.

Local Lemma total_dual_reflexivity_context n :
  map (orient_reindexed_ty TotalDual) (multimap_reflexivity_context n) =
  multimap_reflexivity_context n.
Proof.
  rewrite multimap_reflexivity_context_cons. cbn [map].
  rewrite total_dual_varlist_renaming, map_repeat. reflexivity.
Qed.

Local Lemma total_dual_reflexivity_result n g :
  orient_reindexed_ty TotalDual (multimap_reflexivity_result n g) =
  multimap_reflexivity_result n g.
Proof.
  unfold multimap_reflexivity_result.
  set (j := length (multimap_reflexivity_levels n)).
  change
    (orient_reindexed_ty TotalDual
      (cell Eq g (lower_ty j (maps (vs 0 n) (var n)))
        (var (j - 1 - S n)) (var (j - 1 - S n))) =
    cell Eq g (lower_ty j (maps (vs 0 n) (var n)))
      (var (j - 1 - S n)) (var (j - 1 - S n))).
  change
    (cell Eq g (orient_reindexed_ty TotalDual (lower_ty j (maps (vs 0 n) (var n))))
      (var (j - 1 - S n)) (var (j - 1 - S n)) =
    cell Eq g (lower_ty j (maps (vs 0 n) (var n))) (var (j - 1 - S n)) (var (j - 1 - S n))).
  now rewrite total_dual_varlist_renaming.
Qed.

Theorem orient_reindexed_multimap_reflexivity sym g xs Z point :
  g <= length xs ->
  orient_reindexed_tm sym (refl_at g (maps xs Z) point) =
  refl_at (orient_gap sym (length xs) g) (orient_reindexed_ty sym (maps xs Z))
    (orient_reindexed_tm sym point).
Proof.
  intros bound. destruct sym; [|exact (mirror_reindexed_multimap_reflexivity g xs Z point bound)].
  rewrite refl_at_multimap_template.
  change (coh (map (reindex_reflexivity_ty TotalDual)
        (map (orient_free_ty TotalDual) (multimap_reflexivity_context (length xs))))
      (orient_reindexed_ty TotalDual (multimap_reflexivity_result (length xs) g))
      (map (reindex_reflexivity_tm TotalDual)
        (map (orient_free_tm TotalDual) (point :: Z :: rev xs))) =
    refl_at g (maps (map (reindex_reflexivity_tm TotalDual)
      (map (orient_free_tm TotalDual) xs)) (orient_reindexed_tm TotalDual Z))
      (orient_reindexed_tm TotalDual point)).
  rewrite !map_map. fold (orient_reindexed_ty TotalDual) (orient_reindexed_tm TotalDual).
  rewrite total_dual_reflexivity_context, total_dual_reflexivity_result.
  rewrite refl_at_multimap_template, length_map. cbn [map]. rewrite map_rev. reflexivity.
Qed.

Definition reindexed_equality_base g B : Prop :=
  match B with
  | star => True
  | maps xs _ => g <= length xs
  | _ => False
  end.

Definition reindexed_equality_declaration A :=
  match A with cell Eq g B _ _ => reindexed_equality_base g B | _ => True end.

Definition reindexed_contraction_orientation sym : contraction_orientation sym.
Proof.
  refine {| contraction_term := orient_reindexed_tm sym;
    contraction_type := orient_reindexed_ty sym;
    contraction_allows := reindexed_equality_base |}.
  - apply reindexed_variable.
  - apply reindexed_variable_inversion.
  - reflexivity.
  - intros g B x y. unfold orient_reindexed_ty, orient_reindexed_tm.
    cbn [orient_free_ty reindex_reflexivity_ty].
    now destruct (orient_exchanges sym B).
  - apply reindexed_dimension.
  - apply reindexed_is_eq.
  - apply orient_reindexed_term_substitution.
  - apply orient_reindexed_type_substitution.
  - apply reindexed_variable_annotation.
  - intros g B u allowed. destruct B as [|xs Z|]; [apply orient_reindexed_object_reflexivity| |contradiction].
    apply orient_reindexed_multimap_reflexivity. exact allowed.
Defined.

Local Lemma reindexed_equality_substitution f A :
  reindexed_equality_declaration A -> reindexed_equality_declaration (sub_ty f A).
Proof.
  destruct A as [|Xs Y|[|] g B x y]; try (intros _; exact I).
  destruct B as [|Xs Z|]; [intros _; exact I| |contradiction].
  change (g <= length Xs -> g <= length (map (sub f) Xs)).
  now rewrite length_map.
Qed.

Local Lemma reindexed_equality_now D :
  Forall reindexed_equality_declaration D ->
  forall st c g B l r, now D st c = cell Eq g B l r -> reindexed_equality_base g B.
Proof.
  intros declarations st c g B l r equality_shape.
  assert (declared : reindexed_equality_declaration (tyat D c)).
  { unfold tyat. destruct (nth_error D c) as [A|] eqn:found; [|exact I].
    unfold wk_ty. rewrite ren_ty_as_sub. apply reindexed_equality_substitution.
    exact (Logic.proj1 (Forall_forall _ _) declarations A (nth_error_In _ _ found)). }
  assert (current : reindexed_equality_declaration (now D st c))
    by (unfold now; now apply reindexed_equality_substitution).
  now rewrite equality_shape in current.
Qed.

Definition reindexed_contraction_state sym :=
  contraction_state_image (reindexed_contraction_orientation sym).

Theorem orient_reindexed_step sym D st end_st st' :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D ->
  (forall x, operation_free (kappa st x)) -> reindexed_contraction_state sym st st' ->
  step D st end_st ->
  (forall x, operation_free (kappa end_st x)) /\
  exists end_st', step (map (orient_reindexed_ty sym) D) st' end_st' /\
    reindexed_contraction_state sym end_st end_st'.
Proof.
  intros free supported.
  apply (contraction_action_step (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

Theorem orient_reindexed_steps sym D st end_st :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D ->
  steps D st end_st ->
  forall st', (forall x, operation_free (kappa st x)) -> reindexed_contraction_state sym st st' ->
  exists end_st', steps (map (orient_reindexed_ty sym) D) st' end_st' /\
    reindexed_contraction_state sym end_st end_st'.
Proof.
  intros free supported.
  apply (contraction_action_steps (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

Theorem orient_reindexed_contraction sym D st :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D -> contracts D st ->
  exists st', contracts (map (orient_reindexed_ty sym) D) st' /\
    reindexed_contraction_state sym st st'.
Proof.
  intros free supported.
  apply (contraction_action_contracts (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

Theorem orient_reindexed_contraction_pasting sym D st :
  Forall operation_free_ty D -> Forall reindexed_equality_declaration D -> ct D st ->
  exists st', ct (map (orient_reindexed_ty sym) D) st' /\
    reindexed_contraction_state sym st st'.
Proof.
  intros free supported.
  apply (contraction_action_pasting (reindexed_contraction_orientation sym)); [exact free|].
  exact (reindexed_equality_now D supported).
Qed.

(* Formed declarations already supply the required gap bounds. *)
Theorem reindexed_equality_declarations_formed Σ D :
  derivable Σ (j_ctx D) ->
  (forall g B l r, In (cell Eq g B l r) D ->
    B = star \/ exists xs Z, B = maps xs Z) ->
  Forall reindexed_equality_declaration D.
Proof.
  intros formed base_shapes. apply Forall_forall. intros A declared.
  destruct A as [|xs Z|[|] g B l r]; try exact I.
  specialize (base_shapes g B l r declared) as [->|(xs & Z & ->)]; [exact I|].
  apply In_nth_error in declared as [c at_c].
  pose proof (typed_declaration_suffix Σ D c _ formed at_c) as checked.
  exact (reflexivity_view_gap_bound Σ _ Eq g (maps xs Z) l r checked).
Qed.
