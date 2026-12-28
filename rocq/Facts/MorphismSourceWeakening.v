(* Insertion of ambient variables preserves recorded prefixes. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import ScopeTraversal SourceSubstitution StructureSourceScope StructureSourceWeakening Substitution.

Local Lemma weakened_prefix_size measure P k width :
  (forall f e, measure (tr_entry (nat -> nat) (fun f i => var (f i)) up_ren f e) = measure e) ->
  total measure (firstn k (entries (wk_sg width P))) = total measure (firstn k (entries P)).
Proof.
  intros invariant. destruct P as [d es]. revert k.
  induction es as [|e es IH]; intros [|k]; try reflexivity.
  change (measure (tr_entry (nat -> nat) (fun f i => var (f i)) up_ren
      (up_ren (total entry_size es) (Nat.add width)) e)
    + total measure (firstn k (entries (wk_sg width (Sg d es)))) =
    measure e + total measure (firstn k es)).
  now rewrite invariant, IH.
Qed.

Local Lemma weakened_signature_length P width :
  length (entries (wk_sg width P)) = length (entries P).
Proof.
  destruct P as [d es]. induction es as [|e es IH]; [reflexivity|].
  change (S (length (entries (wk_sg width (Sg d es)))) = S (length es)).
  now rewrite IH.
Qed.

Local Lemma weakening_after_prefix a N k t :
  a <= N -> ren (wk_in N k) (wk a t) = wk a (ren (wk_in (N-a) k) t).
Proof.
  intros cut.
  unfold wk.
  transitivity (ren (fun i => a + wk_in (N-a) k i) t).
  - apply ren_ren. intro i. unfold wk_in, up_ren.
    destruct (i <? N-a) eqn:inside.
    + apply Nat.ltb_lt in inside.
      rewrite (Logic.proj2 (Nat.ltb_lt (a+i) N) ltac:(lia)). reflexivity.
    + apply Nat.ltb_ge in inside.
      rewrite (Logic.proj2 (Nat.ltb_ge (a+i) N) ltac:(lia)). lia.
  - symmetry. now apply ren_ren.
Qed.

Lemma recorded_object_weakening d es r k t :
  recorded es t (Some r) ->
  recorded (entries (wk_sg k (Sg d es))) (ren (wk_in (total entry_size es) k) t) (Some r).
Proof.
  intros [record_bound [u <-]].
  cbn [recorded].
  rewrite weakened_signature_length.
  split; [exact record_bound|].
  rewrite weakened_prefix_size by apply entry_size_tr.
  set (a := total entry_size (firstn (length es-r) es)).
  assert (a <= total entry_size es) by
    (unfold a; pose proof (total_split entry_size (length es-r) es); lia).
  exists (ren (wk_in (total entry_size es-a) k) u).
  symmetry. now apply weakening_after_prefix.
Qed.

Lemma weakened_signature_size d es k :
  total entry_size (entries (wk_sg k (Sg d es))) = total entry_size es.
Proof. unfold wk_sg. apply total_tr, entry_size_tr. Qed.

Lemma weakened_signature_mor_size d es k :
  total mor_size (entries (wk_sg k (Sg d es))) = total mor_size es.
Proof. unfold wk_sg. apply total_tr, mor_size_tr. Qed.

Local Lemma ambient_slot_scope N n k i :
  i < N+n -> wk_in N k i < N+(k+n).
Proof.
  intros bound. unfold wk_in, up_ren.
  destruct (i <? N) eqn:inside.
  - apply Nat.ltb_lt in inside. lia.
  - apply Nat.ltb_ge in inside. lia.
Qed.

Lemma value_families_renaming_width f w :
  Forall (fun F => length (data F) = fib_size) (value_families w) ->
  Forall (fun F => length (data F) = fib_size)
    (value_families (tr_value (nat -> nat) (fun f i => var (f i)) up_ren f w)).
Proof.
  revert w. fix recurse 1. intros [X t N [v s G|w]|N [v s G|w]|Z P] widths.
  - cbn [tr_value tr_fam value_families family_data data] in *.
    rewrite !Forall_cons_iff in *. cbn [data] in *. now rewrite length_map.
  - exact (recurse w widths).
  - cbn [tr_value tr_fam value_families family_data data] in *.
    rewrite !Forall_cons_iff in *. cbn [data] in *. now rewrite length_map.
  - exact (recurse w widths).
  - constructor.
Qed.

Lemma value_total_renaming f w :
  Forall (fun F => length (data F) = fib_size) (value_families w) ->
  val_total (tr_value (nat -> nat) (fun f i => var (f i)) up_ren f w) = ren f (val_total w).
Proof.
  intro widths.
  rewrite ren_value_as_sub.
  pose proof (ren_ty_as_sub f (maps [] (val_total w))) as total.
  injection total as total.
  change (ren f (val_total w) = sub (fun i => var (f i)) (val_total w)) in total.
  rewrite total.
  exact (Logic.proj1 (value_projections_substitution _ w widths)).
Qed.

Lemma scoped_recorded_object_weakening n d es k t r :
  scoped_recorded_source n es (of_ty t r) ->
  scoped_recorded_source (k+n) (entries (wk_sg k (Sg d es)))
    (of_ty (ren (wk_in (total entry_size es) k) t) r).
Proof.
  destruct r as [r|]; [|intros;exact I].
  intros [term_scope record]. split.
  - rewrite weakened_signature_size.
    exact (rename_tm_scope _ _ _ _ (ambient_slot_scope _ _ _) term_scope).
  - now apply recorded_object_weakening.
Qed.

Lemma scoped_recorded_value_weakening n d es k w r :
  scoped_recorded_source n es (of_value w r) ->
  scoped_recorded_source (k+n) (entries (wk_sg k (Sg d es)))
    (of_value (tr_value (nat -> nat) (fun f i => var (f i)) up_ren (wk_in (total entry_size es) k) w) r).
Proof.
  destruct r as [r|]; [|intros;exact I].
  intros [value_scope [record evidence]]. split.
  - rewrite weakened_signature_size.
    exact (rename_value_scope _ _ _ _ (ambient_slot_scope _ _ _) value_scope).
  - destruct w as [X t N F|N F|Z P].
    + split.
      * rewrite value_total_renaming by exact evidence. now apply recorded_object_weakening.
      * now apply value_families_renaming_width.
    + split.
      * rewrite value_total_renaming by exact evidence. now apply recorded_object_weakening.
      * now apply value_families_renaming_width.
    + split.
      * change (recorded (entries (wk_sg k (Sg d es)))
          (ren (wk_in (total entry_size es) k) (gen P 0)) (Some r)).
        now apply recorded_object_weakening.
      * now apply over_core_renaming.
Qed.

Lemma scoped_recorded_atom_sources_weakening n d es k a :
  Forall (scoped_recorded_source n es) (sources a) ->
  Forall (scoped_recorded_source (k+n) (entries (wk_sg k (Sg d es))))
    (sources (wk_atom (total entry_size es) k a)).
Proof.
  cbn [wk_atom sources]. intros scoped.
  rewrite Forall_map. eapply Forall_impl; [|exact scoped].
  intros [t record|w record] scope.
  - now apply scoped_recorded_object_weakening.
  - now apply scoped_recorded_value_weakening.
Qed.
