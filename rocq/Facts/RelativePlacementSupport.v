(* Observe whether a syntactic piece only mentions variables retained by a
   replacement. The test changes the index of each variable erased by f. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientSyntax RelativePlacementFrame RelativePlacementViews
  SourceSubstitution StructureSourceSubstitution StructureSourceWeakening Substitution.
Import ListNotations.

Definition observation_substitution (f : nat -> tm) i :=
  match f i with var _ => var i | _ => var (S i) end.

Definition observed_term f t := sub (observation_substitution f) t = t.
Definition observed_signature f P := sub_sg (observation_substitution f) P = P.
Definition observed_type f A := sub_ty (observation_substitution f) A = A.
Definition observed_value f w := sub_value (observation_substitution f) w = w.

Definition observed_family f F := sub_fam (observation_substitution f) F = F.
Definition observed_entries f es := substitute_entries (observation_substitution f) es = es.
Definition observed_entry f e := sub_entry (observation_substitution f) e = e.

Lemma observation_substitution_under n f i :
  observation_substitution (up_sub n f) i = up_sub n (observation_substitution f) i.
Proof.
  destruct (Nat.lt_ge_cases i n) as [inside|past].
  - unfold observation_substitution at 1.
    now rewrite !up_sub_keeps by exact inside.
  - set (j := i - n). replace i with (n + j) by (unfold j; lia).
    unfold observation_substitution. rewrite !up_sub_shift.
    destruct (f j); cbn [wk ren tr_tm]; try reflexivity; now rewrite Nat.add_succ_r.
Qed.

Lemma observed_var_retained f i :
  observed_term f (var i) -> exists j, f i = var j.
Proof.
  intro same. change (observation_substitution f i = var i) in same.
  unfold observation_substitution in same. destruct (f i); try (injection same; lia).
  now eexists.
Qed.

Lemma observation_shift f g a a' :
  (forall i, f (a + i) = wk a' (g i)) ->
  forall i, observation_substitution f (a + i) = wk a (observation_substitution g i).
Proof.
  intros shift i. unfold observation_substitution. rewrite shift.
  destruct (g i); cbn [wk ren tr_tm]; try reflexivity; now rewrite Nat.add_succ_r.
Qed.

Lemma observed_term_lowered f g a a' t :
  (forall i, f (a + i) = wk a' (g i)) ->
  observed_term f (wk a t) <-> observed_term g t.
Proof.
  intro shift. unfold observed_term.
  rewrite weaken_through_replacement with (g := observation_substitution g) (a' := a)
    by now apply observation_shift with (a' := a').
  split; [intro same; apply (f_equal (unwk a)) in same; now rewrite !unwk_wk in same|now intros ->].
Qed.

Local Lemma lower_weakened_value a w :
  sub_value (fun i => var (i - a)) (wk_value a w) = w.
Proof.
  unfold wk_value. rewrite ren_value_as_sub.
  rewrite (StructureSourceSubstitution.sub_value_comp w _ _ var)
    by (intro i; change (var (a + i - a) = var i); f_equal; lia).
  destruct traverse_identity as (_ & _ & _ & _ & _ & value_identity & _).
  exact (value_identity w var (fun _ => eq_refl)).
Qed.

Lemma observed_value_lowered f g a a' w :
  (forall i, f (a + i) = wk a' (g i)) ->
  observed_value f (wk_value a w) <-> observed_value g w.
Proof.
  intro shift. unfold observed_value.
  rewrite weaken_value_through_replacement with (g := observation_substitution g) (a' := a)
    by now apply observation_shift with (a' := a').
  split; [|now intros ->].
  intro same. apply (f_equal (sub_value (fun i => var (i - a)))) in same.
  now rewrite !lower_weakened_value in same.
Qed.

Lemma weakened_term_observed removed pad t :
  observed_term (replace_variables removed pad) (wk (total entry_size removed) t).
Proof.
  unfold observed_term.
  rewrite weaken_through_replacement with (g := var) (a' := total entry_size removed).
  - now rewrite (sub_tm_identity t var (fun _ => eq_refl)).
  - intro i. unfold observation_substitution. now rewrite replace_variables_at_suffix.
Qed.

Lemma observed_generated_signature f P i :
  observed_term f (gen P i) <-> observed_signature f P.
Proof.
  unfold observed_term, observed_signature.
  change (gen (sub_sg (observation_substitution f) P) i = gen P i <->
    sub_sg (observation_substitution f) P = P).
  split; congruence.
Qed.

Local Lemma wk_core_injective n B C :
  wk n (core B) = wk n (core C) -> B = C.
Proof.
  intro same. apply (f_equal (unwk n)) in same. rewrite !unwk_wk in same.
  pose proof (f_equal (fun t => match t with gen P _ => StructureSourceWeakening.signature_projection P
    | _ => None end) same) as signatures.
  change (StructureSourceWeakening.signature_projection (core_sg B) =
    StructureSourceWeakening.signature_projection (core_sg C)) in signatures.
  rewrite !StructureSourceWeakening.projection_of_core in signatures.
  injection signatures as under. apply (f_equal (unwk 1)) in under.
  now rewrite !unwk_wk in under.
Qed.

Lemma observed_structure_base f Z P :
  over_core Z (entries P) -> observed_term f (gen P 0) -> observed_term f Z.
Proof.
  intros over observed. apply observed_generated_signature in observed.
  pose proof (over_core_substituted_entries (observation_substitution f) Z (entries P) over) as image.
  unfold observed_signature in observed. rewrite <- substitute_entries_direction, observed in image.
  apply StructureSourceWeakening.over_core_projection in image, over.
  rewrite over in image.
  apply (f_equal (fun result => match result with Some t => t | None => var 0 end)) in image.
  change (wk 1 (core Z) = wk 1 (core (sub (observation_substitution f) Z))) in image.
  unfold observed_term. apply wk_core_injective with (n := 1). now symmetry.
Qed.

Local Lemma observed_substituted_list f Xs :
  sub_args (observation_substitution f) Xs = Xs -> Forall (observed_term f) Xs.
Proof.
  induction Xs as [|X Xs IH]; [constructor|].
  cbn [sub_args map]. intro same. injection same as one rest.
  constructor; [exact one|now apply IH].
Qed.

Lemma observed_map_boundaries f A :
  of_maps A -> observed_type f A ->
  Forall (observed_term f) (fst (base_type A)) /\ observed_term f (snd (base_type A)).
Proof.
  intros based same. unfold observed_type in same.
  apply (f_equal base_type) in same. rewrite base_type_substitution in same by exact based.
  destruct (base_type A) as [Xs Z] in *. injection same as inputs output.
  split; [now apply observed_substituted_list|exact output].
Qed.

Local Lemma pull_signature_arguments_injective E S N p q E' S' N' p' q' :
  pull_sg E S N p q = pull_sg E' S' N' p' q' ->
  E = E' /\ S = S' /\ N = N' /\ p = p' /\ q = q'.
Proof.
  intro same. apply (f_equal entries) in same.
  apply (f_equal (fun es =>
    match es with
    | field (cell _ _ (maps _ Z) (coh _ _ (m :: _)) (coh _ _ (n :: _))) _ ::
      field (maps _ Y) _ :: field (maps _ X) _ :: _ =>
        [unwk 1 X; unwk 2 Y; unwk 3 Z; unwk 3 m; unwk 3 n]
    | _ => []
    end)) in same.
  change ([unwk 1 (wk 1 E); unwk 2 (wk 2 S); unwk 3 (wk 3 N); unwk 3 (wk 3 p); unwk 3 (wk 3 q)] =
    [unwk 1 (wk 1 E'); unwk 2 (wk 2 S'); unwk 3 (wk 3 N'); unwk 3 (wk 3 p'); unwk 3 (wk 3 q')]) in same.
  rewrite !unwk_wk in same. injection same as E_eq S_eq N_eq p_eq q_eq. now repeat split.
Qed.

Lemma observed_pull_arguments f E S N p q j :
  observed_term f (gen (pull_sg E S N p q) j) ->
  observed_term f E /\ observed_term f S /\ observed_term f N /\
  observed_term f p /\ observed_term f q.
Proof.
  unfold observed_term. rewrite subst_pull_part.
  intro same.
  pose proof (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) same) as same_sg.
  now apply pull_signature_arguments_injective in same_sg.
Qed.

Lemma observed_entries_cons f e es :
  observed_entries f (e :: es) ->
  observed_entry (up_sub (total entry_size es) f) e /\ observed_entries f es.
Proof.
  unfold observed_entries, observed_entry. rewrite substitute_entries_cons.
  intro same. injection same as head tail. split; [|exact tail].
  transitivity (sub_entry (up_sub (total entry_size es) (observation_substitution f)) e); [|exact head].
  apply sub_entry_ext, observation_substitution_under.
Qed.

Lemma observed_signature_entries f P :
  observed_signature f P -> observed_entries f (entries P).
Proof.
  intro same. unfold observed_entries. rewrite <- substitute_entries_direction.
  now unfold observed_signature in same; rewrite same.
Qed.

Lemma observed_args_app_cons f left X right :
  Forall (observed_term f) (left ++ X :: right) ->
  Forall (observed_term f) left /\ observed_term f X /\ Forall (observed_term f) right.
Proof.
  intro all. apply Forall_app in all as [first rest].
  repeat split; [exact first|exact (Forall_inv rest)|exact (Forall_inv_tail rest)].
Qed.

Lemma observed_weakened_family_injective n F G :
  wk_fam n F = wk_fam n G -> F = G.
Proof.
  intro same. pose proof (f_equal (itself (wk n (var 0))) same) as values.
  change (wk_value n (itself (var 0) F) = wk_value n (itself (var 0) G)) in values.
  apply (f_equal (sub_value (fun i => var (i-n)))) in values.
  rewrite !lower_weakened_value in values. now injection values.
Qed.

Lemma weakened_value_observed removed pad w :
  observed_value (replace_variables removed pad) (wk_value (total entry_size removed) w).
Proof.
  apply (Logic.proj2 (observed_value_lowered _ var _ _ _ (replace_variables_at_suffix removed pad))).
  unfold observed_value.
  destruct traverse_identity as (_ & _ & _ & _ & _ & value_identity & _).
  exact (value_identity w (observation_substitution var) (fun _ => eq_refl)).
Qed.
