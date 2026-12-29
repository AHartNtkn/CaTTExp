(* Renaming of expressions, arguments and context prefixes. *)
From CaTTExp.Kernel Require Export Renaming.
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Export Substitution.
From CaTTExp.Facts Require Import FiniteSubstitution.

Lemma ren_tm_as_sub ρ t : ren ρ t = sub (fun i => var (ρ i)) t.
Proof. exact (f_equal (fun A => match A with maps _ Z => Z | _ => t end)
  (ren_ty_as_sub ρ (maps [] t))). Qed.

Lemma ren_ty_ren f g h : (forall i, g (f i) = h i) ->
  forall A, ren_ty g (ren_ty f A) = ren_ty h A.
Proof.
  intros agree A. rewrite !ren_ty_as_sub.
  apply sub_ty_comp. intros i. cbn [sub tr_tm]. now rewrite agree.
Qed.

Lemma ren_ty_id A : ren_ty (fun i => i) A = A.
Proof. rewrite ren_ty_as_sub. apply sub_ty_identity. intros i. reflexivity. Qed.

Lemma ren_ty_ext f g : (forall i, f i = g i) -> forall A, ren_ty f A = ren_ty g A.
Proof.
  intros agree A. rewrite <- (ren_ty_id A) at 1. now apply ren_ty_ren.
Qed.

Lemma ren_tm_id t : ren (fun i => i) t = t.
Proof. rewrite ren_tm_as_sub. apply sub_tm_identity. intros i. reflexivity. Qed.

Lemma ren_tm_ext f g : (forall i, f i = g i) -> forall t, ren f t = ren g t.
Proof.
  intros agree t. rewrite <- (ren_tm_id t) at 1. now apply ren_ren.
Qed.

Lemma up_ren_below n ρ i : i < n -> up_ren n ρ i = i.
Proof.
  intros bound. apply Nat.ltb_lt in bound. unfold up_ren. now rewrite bound.
Qed.

Lemma up_ren_plus n m ρ i : up_ren n (up_ren m ρ) i = up_ren (n + m) ρ i.
Proof.
  destruct (Nat.lt_ge_cases i n) as [first | rest].
  - rewrite !up_ren_below by lia. reflexivity.
  - replace i with (n + (i - n)) at 1 by lia. rewrite shift_lookup.
    destruct (Nat.lt_ge_cases (i - n) m) as [second | ambient].
    + rewrite !up_ren_below by lia. lia.
    + replace (i - n) with (m + (i - (n + m))) at 1 by lia.
      rewrite shift_lookup. replace i with (n + m + (i - (n + m))) at 2 by lia.
      rewrite shift_lookup. lia.
Qed.

Lemma up_sub_ren_as_sub n ρ i :
  up_sub n (fun j => var (ρ j)) i = var (up_ren n ρ i).
Proof. unfold up_sub, up_ren; destruct (i <? n); reflexivity. Qed.

Lemma ren_ty_wk n ρ A :
  ren_ty (up_ren n ρ) (wk_ty n A) = wk_ty n (ren_ty ρ A).
Proof.
  unfold wk_ty. transitivity (ren_ty (fun i => n + ρ i) A).
  - apply ren_ty_ren, shift_lookup.
  - symmetry. apply ren_ty_ren. reflexivity.
Qed.

Lemma ren_tm_wk n ρ t :
  ren (up_ren n ρ) (wk n t) = wk n (ren ρ t).
Proof.
  unfold wk. transitivity (ren (fun i => n + ρ i) t).
  - apply ren_ren, shift_lookup.
  - symmetry. apply ren_ren. reflexivity.
Qed.

Lemma wk_ty_plus n m A : wk_ty n (wk_ty m A) = wk_ty (n + m) A.
Proof. apply ren_ty_ren. intros i. lia. Qed.

Lemma sub_ty_ext A f g : (forall i, f i = g i) -> sub_ty f A = sub_ty g A.
Proof.
  intros agree. transitivity (sub_ty var (sub_ty f A)).
  - symmetry. apply sub_ty_identity. intros i. reflexivity.
  - apply sub_ty_comp. intros i. rewrite agree.
    apply sub_tm_identity. intros j. reflexivity.
Qed.

Lemma ren_prefix_cons ρ A E :
  ren_prefix ρ (A :: E) = ren_ty (up_ren (length E) ρ) A :: ren_prefix ρ E.
Proof.
  unfold ren_prefix at 1. cbn [sub_ctx]. f_equal. rewrite ren_ty_as_sub.
  apply sub_ty_ext, up_sub_ren_as_sub.
Qed.

Lemma ren_prefix_length ρ E : length (ren_prefix ρ E) = length E.
Proof. apply sub_ctx_length. Qed.

Lemma ren_prefix_closed ρ E : scoped_ctx 0 E -> ren_prefix ρ E = E.
Proof.
  induction E as [|A E IH]; intros scope; [reflexivity|].
  change (scoped_ty (length E + 0) A /\ scoped_ctx 0 E) in scope.
  destruct scope as [head tail]. rewrite Nat.add_0_r in head.
  rewrite ren_prefix_cons, (IH tail). f_equal.
  rewrite ren_ty_as_sub. transitivity (sub_ty var A).
  - apply (sub_ty_agree _ _ _ _ head). intros i bound.
    now rewrite up_ren_below.
  - apply sub_ty_identity. intros i. reflexivity.
Qed.

Lemma ren_args_length ρ s : length (ren_args ρ s) = length s.
Proof. apply length_map. Qed.

Lemma at_ren_args_below ρ s i : i < length s ->
  at_ (ren_args ρ s) i = ren ρ (at_ s i).
Proof.
  revert i. induction s as [|t s IH]; intros [|i] bound; cbn [length] in bound; try lia; try reflexivity.
  apply IH. cbn [length] in bound. lia.
Qed.

Lemma at_ren_args_above ρ s i :
  at_ (ren_args ρ s) (length s + i) = var i.
Proof.
  unfold at_. rewrite ren_args_length, nth_overflow by (rewrite ?ren_args_length; lia).
  f_equal. lia.
Qed.

Local Lemma rename_at ρ s i :
  ren ρ (at_ s i) = at_ (ren_args ρ s) (up_ren (length s) ρ i).
Proof.
  destruct (Nat.lt_ge_cases i (length s)) as [bound | above].
  - rewrite up_ren_below by assumption. symmetry. now apply at_ren_args_below.
  - replace i with (length s + (i - length s)) at 2 by lia.
    rewrite shift_lookup, at_ren_args_above.
    unfold at_. rewrite nth_overflow by assumption. reflexivity.
Qed.

Lemma ren_ty_args ρ s A :
  ren_ty ρ (A[^ s]) =
  (ren_ty (up_ren (length s) ρ) A)[^ ren_args ρ s].
Proof.
  rewrite !ren_ty_as_sub.
  transitivity (sub_ty (fun i => ren ρ (at_ s i)) A).
  - apply sub_ty_comp. intros i. symmetry. apply ren_tm_as_sub.
  - symmetry. apply sub_ty_comp. intros i. symmetry. apply rename_at.
Qed.

Lemma ren_tm_args ρ s t :
  ren ρ (t[! s]) = (ren (up_ren (length s) ρ) t)[! ren_args ρ s].
Proof.
  rewrite !ren_tm_as_sub.
  transitivity (sub (fun i => ren ρ (at_ s i)) t).
  - apply sub_tm_comp. intros i. symmetry. apply ren_tm_as_sub.
  - symmetry. apply sub_tm_comp. intros i. symmetry. apply rename_at.
Qed.
