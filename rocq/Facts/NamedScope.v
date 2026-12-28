(* Scope of types and coherences written with names and levels. *)
From CaTTExp.Kernel Require Import Limits Scope.
From CaTTExp.Facts Require Import ScopeTraversal Substitution.
Import ListNotations.

Lemma scoped_all_app {A} (P : A -> Prop) xs ys :
  scoped_all P (xs ++ ys) <-> scoped_all P xs /\ scoped_all P ys.
Proof. induction xs; cbn [app scoped_all]; [tauto|rewrite IHxs; tauto]. Qed.

Lemma scoped_all_map {A B} (P : B -> Prop) (f : A -> B) xs :
  scoped_all P (map f xs) <-> scoped_all (fun x => P (f x)) xs.
Proof. induction xs; cbn [map scoped_all]; [reflexivity|now rewrite IHxs]. Qed.

Lemma scoped_ty_weaken_depth n m A : n <= m -> scoped_ty n A -> scoped_ty m A.
Proof.
  intros smaller scoped.
  assert (same : sub_ty var A = A) by (apply sub_ty_identity; intro i; reflexivity).
  rewrite <- same. apply (substitute_ty_scope A n m var); [|exact scoped]. cbn [scoped_tm]. lia.
Qed.

Definition scoped_hom n H :=
  scoped_ty n (base_ty (base_of H)) /\
  scoped_all (fun '(_,t,u) => scoped_tm n t /\ scoped_tm n u) (faces H).

Lemma scoped_ty_of_faces n g faces A :
  scoped_ty n (fold_left (fun A '(k,t,u) => cell k g A t u) faces A) <->
  scoped_ty n A /\ scoped_all (fun '(_,t,u) => scoped_tm n t /\ scoped_tm n u) faces.
Proof.
  revert A. induction faces as [|[[k t] u] faces IH]; intro A; cbn [fold_left scoped_all].
  - tauto.
  - rewrite IH. cbn [scoped_ty]. tauto.
Qed.

Lemma ty_of_scope n H : scoped_ty n (ty_of H) <-> scoped_hom n H.
Proof. apply scoped_ty_of_faces. Qed.

Lemma view_scope n A : scoped_ty n A -> scoped_hom n (view A).
Proof.
  induction A as [|Xs Z|k g A IH t u].
  - intros _. split; exact I.
  - intros scope. split; [exact scope|exact I].
  - intros [base [left right]]. destruct (IH base) as [base_scope face_scope].
    unfold scoped_hom. cbn [view base_of faces].
    rewrite scoped_all_app. cbn [scoped_all]. tauto.
Qed.

Lemma scoped_view_unchanged_gap n H g :
  scoped_hom n H -> scoped_hom n (set_gap g H).
Proof. now destruct H. Qed.

Lemma eqT_scope n A t u :
  scoped_ty n A -> scoped_tm n t -> scoped_tm n u -> scoped_ty n (eqT A t u).
Proof.
  intros base left right. change (scoped_ty n (ty_of (last_gap (view A))) /\
    scoped_tm n t /\ scoped_tm n u).
  split; [|now split]. apply ty_of_scope.
  pose proof (view_scope n A base) as scope.
  unfold last_gap. destruct (faces (view A)); [now apply scoped_view_unchanged_gap|exact scope].
Qed.

Definition levels_scope n D :=
  forall i A, nth_error D i = Some A -> scoped_ty (n + i) A.

Local Lemma tel_ctx_from_scope n D acc :
  length acc = n -> scoped_ctx 0 acc -> levels_scope n D ->
  scoped_ctx 0 (tel_ctx_from n D acc).
Proof.
  revert n acc. induction D as [|A D IH]; intros n acc width acc_scope entries; [exact acc_scope|].
  cbn [tel_ctx_from]. apply IH.
  - cbn [length]. now rewrite width.
  - split; [|exact acc_scope]. rewrite width, Nat.add_0_r.
    apply (rename_ty_scope A n n (fun i => n - 1 - i)); [lia|].
    pose proof (entries 0 A eq_refl) as scope. now rewrite Nat.add_0_r in scope.
  - intros i B declared. replace (S n + i) with (n + S i) by lia.
    exact (entries (S i) B declared).
Qed.

Local Lemma tel_ctx_from_length n D acc : length (tel_ctx_from n D acc) = length D + length acc.
Proof.
  revert n acc. induction D as [|A D IH]; intros n acc; [reflexivity|].
  cbn [tel_ctx_from length]. rewrite IH. cbn [length]. lia.
Qed.

Lemma tel_ctx_length D : length (tel_ctx D) = length D.
Proof. unfold tel_ctx. now rewrite tel_ctx_from_length, Nat.add_0_r. Qed.

Lemma gencoh_scope n D A s :
  levels_scope 0 D -> scoped_ty (length D) A -> scoped_args n s ->
  scoped_tm n (gencoh D A s).
Proof.
  intros entries annotation args. unfold gencoh. split.
  - exact (tel_ctx_from_scope 0 D [] eq_refl I entries).
  - split.
    + rewrite tel_ctx_length. apply (rename_ty_scope A (length D) _ (fun i => length D - 1 - i));
        [lia|exact annotation].
    + apply scoped_all_iff_Forall, Forall_rev, scoped_all_iff_Forall. exact args.
Qed.
