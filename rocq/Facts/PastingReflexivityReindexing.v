(* A canonical reflexivity coherence stores its point, its output, and
   its inputs in newest-first order. Reflecting the inputs reindexes
   those bound object names and permutes their actual arguments. *)
From CaTTExp.Kernel Require Import Coherence Equal.
From CaTTExp.Facts Require Import Equality NamedScope PastingDuality PastingOrientedContractions.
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
