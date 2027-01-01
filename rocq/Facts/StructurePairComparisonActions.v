(* Weakening and first-slot instantiation for comparisons of dependent pairs. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution RenamingSyntax SourceSubstitution StructurePairInstantiation
  StructurePairSubstitution Substitution.
Import ListNotations.

Lemma weaken_pair_as_sub n a :
  wk_pair n a = sub_pair (fun i => var (n+i)) a.
Proof.
  destruct a as [T S_ t s]. unfold wk_pair, sub_pair. cbn [pT pS fst_ snd_].
  unfold wk_ty, wk_in. rewrite !ren_ty_as_sub, !wk_as_sub. f_equal.
  apply sub_ty_ext. intro i. symmetry. apply up_sub_ren_as_sub.
Qed.

Lemma weaken_pair_twice a :
  wk_pair 1 (wk_pair 1 a) = wk_pair 2 a.
Proof.
  destruct a as [T S_ t s]. unfold wk_pair. cbn [pT pS fst_ snd_].
  rewrite wk_ty_plus, !wk_add. f_equal. unfold wk_in.
  apply ren_ty_ren. intros [|i]; cbn [up_ren]; reflexivity.
Qed.

Lemma second_pair_variable_type a b :
  wk_ty 1 (eq_snd_over a b) = eq_snd (wk_pair 2 a) (wk_pair 2 b) (var 1).
Proof.
  unfold wk_ty, eq_snd_over. rewrite ren_ty_as_sub, eq_snd_substitution.
  rewrite <- !weaken_pair_as_sub, !weaken_pair_twice. reflexivity.
Qed.

Lemma raised_first_comparison n P Q :
  wk_ty n (eq_fst P Q) = eq_fst (wk_pair n P) (wk_pair n Q).
Proof. unfold wk_ty. now rewrite ren_ty_as_sub, eq_fst_substitution, <- !weaken_pair_as_sub. Qed.

Lemma sub_pair_empty p : sub_pair (at_ []) p = p.
Proof.
  assert (empty : forall i, at_ [] i = var i).
  { intro i. unfold at_. rewrite nth_overflow by (cbn; lia). now rewrite Nat.sub_0_r. }
  unfold sub_pair. destruct p as [A B l r]. cbn [pT pS fst_ snd_]. f_equal.
  - now apply sub_ty_identity.
  - apply sub_ty_identity. intros [|i]; [reflexivity|].
    change (up_sub 1 (at_ []) (1+i) = var (S i)). rewrite up_sub_shift, empty. reflexivity.
  - now apply sub_tm_identity.
  - now apply sub_tm_identity.
Qed.

Lemma instantiate_eq_snd_at_first z a b : ty_at (eq_snd_over a b) z = eq_snd a b z.
Proof.
  unfold ty_at.
  change (sub_ty (at_ (z :: [])) (eq_snd_over a b) = eq_snd a b z).
  now rewrite StructurePairInstantiation.instantiate_eq_snd_over, !sub_pair_empty.
Qed.

Lemma raised_pair_fiber n S_ t :
  wk_ty n (ty_at S_ t) = ty_at (ren_ty (wk_in 1 n) S_) (wk n t).
Proof.
  unfold ty_at, wk_ty. rewrite ren_ty_as_sub, subst_instantiated_type.
  change ((sub_ty (up_sub 1 (fun i => var (n+i))) S_)[^ [sub (fun i => var (n+i)) t]] =
    (ren_ty (wk_in 1 n) S_)[^ [wk n t]]).
  rewrite <- wk_as_sub. f_equal. rewrite ren_ty_as_sub.
  apply sub_ty_ext. intro i. apply up_sub_ren_as_sub.
Qed.
