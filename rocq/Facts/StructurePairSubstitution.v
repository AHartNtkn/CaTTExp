(* Substitution on the two parts of a cell over a family. *)
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import ConeSubstitution StructureSourceSubstitution
  InverseResidualSubstitution.

Definition sub_pair (f : nat -> tm) (a : pair) : pair :=
  Pair (sub_ty f (pT a)) (sub_ty (up_sub 1 f) (pS a))
    (sub f (fst_ a)) (sub f (snd_ a)).

Lemma under1_substitution f S_ :
  sub_ty (up_sub 2 f) (under1 S_) = under1 (sub_ty (up_sub 1 f) S_).
Proof.
  pose proof (ConeSubstitution.path_body_substitution f (inv false 0 S_ (var 0) (var 0) (var 0) (var 0) (var 0) (var 0) (var 0))) as same.
  exact (f_equal (fun t => match t with inv _ _ A _ _ _ _ _ _ _ => A | _ => star end) same).
Qed.

Lemma path_from_substitution f T t :
  sub_tel f (path_from T t) = path_from (sub_ty f T) (sub f t).
Proof. unfold path_from. now rewrite view_substitution, last_gap_substitution. Qed.

Lemma moved_substitution f T S_ t s t' o :
  sub f (moved T S_ t s t' o) =
  moved (sub_ty f T) (sub_ty (up_sub 1 f) S_)
    (sub f t) (sub f s) (sub f t') (sub f o).
Proof.
  change (con (sub_tel f (path_from T t)) (sub_ty (up_sub 2 f) (under1 S_))
    (sub f s) [sub f o; sub f t'] = moved (sub_ty f T) (sub_ty (up_sub 1 f) S_) (sub f t) (sub f s) (sub f t') (sub f o)).
  now rewrite path_from_substitution, under1_substitution.
Qed.

Lemma eq_fst_substitution f a b :
  sub_ty f (eq_fst a b) = eq_fst (sub_pair f a) (sub_pair f b).
Proof. apply subst_eqT. Qed.

Lemma eq_snd_substitution f a b o :
  sub_ty f (eq_snd a b o) = eq_snd (sub_pair f a) (sub_pair f b) (sub f o).
Proof.
  unfold eq_snd. rewrite subst_eqT, moved_substitution, subst_instantiated_type.
  reflexivity.
Qed.

Lemma wk_pair_substitution f n a :
  sub_pair (up_sub n f) (wk_pair n a) = wk_pair n (sub_pair f a).
Proof.
  destruct a as [T S_ t s]. unfold sub_pair, wk_pair. cbn [pT pS fst_ snd_].
  rewrite subst_wk_ty, !SourceSubstitution.sub_wk_ambient.
  f_equal. transitivity (sub_ty (up_sub (1 + n) f) (ren_ty (wk_in 1 n) S_)).
  - apply sub_ty_agree_globally, up_sub_nested.
  - apply subst_wk_in.
Qed.

Lemma eq_snd_over_substitution f a b :
  sub_ty (up_sub 1 f) (eq_snd_over a b) = eq_snd_over (sub_pair f a) (sub_pair f b).
Proof.
  unfold eq_snd_over. rewrite eq_snd_substitution, !wk_pair_substitution.
  reflexivity.
Qed.

Lemma inv1_substitution f X Y :
  sub_ty f (Inv1 X Y) = Inv1 (sub f X) (sub f Y).
Proof. apply subst_eqT. Qed.

Lemma inv2_substitution f X Y t c :
  sub_ty f (Inv2 X Y t c) = Inv2 (sub f X) (sub f Y) (sub f t) (sub f c).
Proof. unfold Inv2. now rewrite subst_eqT, InverseResidualSubstitution.subst_cong_T. Qed.
