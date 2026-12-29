(* Ambient substitution through the unary cells used in the image construction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompositeScope CompositionSubstitution ConeSubstitution
  NamedTermSubstitution PasteSubstitution PostcompositionSubstitution.
Import ListNotations.

Definition image_unary_cell c := exists W Z x y t, c = Hc W Z x y t.

Lemma image_Hc_unary W Z x y t : image_unary_cell (Hc W Z x y t).
Proof. now exists W, Z, x, y, t. Qed.

Lemma image_pre_unary W h c : image_unary_cell c -> image_unary_cell (pre W h c).
Proof.
  intros (X & Z & x & y & t & ->).
  exists W, Z, (thenm W X Z h x), (thenm W X Z h y), (term (pre W h (Hc X Z x y t))).
  reflexivity.
Qed.

Lemma image_post_unary c Z p : image_unary_cell c -> image_unary_cell (postc c Z p).
Proof.
  intros (W & X & x & y & t & ->).
  exists W, Z, (thenm W X Z x p), (thenm W X Z y p), (term (postc (Hc W X x y t) Z p)).
  reflexivity.
Qed.

Lemma image_Hc_substitution f W Z x y t :
  sub_cel f (Hc W Z x y t) = Hc (sub f W) (sub f Z) (sub f x) (sub f y) (sub f t).
Proof. reflexivity. Qed.

Lemma image_pre_substitution f W h c : image_unary_cell c ->
  sub_cel f (pre W h c) = pre (sub f W) (sub f h) (sub_cel f c).
Proof.
  intros (X & Z & x & y & t & ->). unfold Hc. apply subst_pre_unary; apply le_n.
Qed.

Lemma image_post_substitution f c Z p : image_unary_cell c ->
  sub_cel f (postc c Z p) = postc (sub_cel f c) (sub f Z) (sub f p).
Proof. intros (W & X & x & y & t & ->). apply postc_substitution. discriminate. Qed.

Lemma image_eqc_substitution f s t : sub_ty f (eqc s t) = eqc (sub_cel f s) (sub_cel f t).
Proof. apply subst_eq_. Qed.

Local Lemma image_seq_unary t u :
  image_unary_cell t -> image_unary_cell u -> image_unary_cell (seqc t u).
Proof.
  intros (W & Z & x & y & t' & ->) (V & U & a & b & u' & ->).
  exists W, Z, x, b, (term (seqc (Hc W Z x y t') (Hc V U a b u'))).
  reflexivity.
Qed.

Local Lemma image_seq_substitution f t u : image_unary_cell t -> image_unary_cell u ->
  sub_cel f (seqc t u) = seqc (sub_cel f t) (sub_cel f u).
Proof.
  intros (W & Z & x & y & t' & ->) (V & U & a & b & u' & ->).
  exact (cmp_substitution f 0 (Hc W Z x y t') (Hc V U a b u') (Nat.lt_0_succ 0) (Nat.lt_0_succ 0)).
Qed.

Lemma image_move_in_unary W Z x x' c y y' d z :
  image_unary_cell z -> image_unary_cell (move_in W Z x x' c y y' d z).
Proof. unfold move_in. auto using image_seq_unary, image_Hc_unary. Qed.

Lemma image_move_out_unary W Z x x' c y y' d z :
  image_unary_cell z -> image_unary_cell (move_out W Z x x' c y y' d z).
Proof. unfold move_out. auto using image_seq_unary, image_Hc_unary. Qed.

Local Lemma image_arrow_back_substitution f W Z x y c :
  sub f (arrow_back W Z x y c) = arrow_back (sub f W) (sub f Z) (sub f x) (sub f y) (sub f c).
Proof. reflexivity. Qed.

Local Lemma image_H1_substitution f W Z : sub_hom f (H1 W Z) = H1 (sub f W) (sub f Z).
Proof. reflexivity. Qed.

Lemma image_move_in_substitution f W Z x x' c y y' d z : image_unary_cell z ->
  sub_cel f (move_in W Z x x' c y y' d z) =
  move_in (sub f W) (sub f Z) (sub f x) (sub f x') (sub f c)
    (sub f y) (sub f y') (sub f d) (sub_cel f z).
Proof.
  intro unary. unfold move_in.
  rewrite !image_seq_substitution by auto using image_seq_unary, image_Hc_unary.
  now rewrite !image_Hc_substitution, subst_arrow_of, image_H1_substitution, image_arrow_back_substitution.
Qed.

Lemma image_move_out_substitution f W Z x x' c y y' d z : image_unary_cell z ->
  sub_cel f (move_out W Z x x' c y y' d z) =
  move_out (sub f W) (sub f Z) (sub f x) (sub f x') (sub f c)
    (sub f y) (sub f y') (sub f d) (sub_cel f z).
Proof.
  intro unary. unfold move_out.
  rewrite !image_seq_substitution by auto using image_seq_unary, image_Hc_unary.
  now rewrite !image_Hc_substitution, subst_arrow_of, image_H1_substitution, image_arrow_back_substitution.
Qed.

Lemma image_reassoc_in_unary W H X L h a b p z :
  image_unary_cell z -> image_unary_cell (reassoc move_in W H X L h a b p z).
Proof. unfold reassoc. apply image_move_in_unary. Qed.

Lemma image_reassoc_out_unary W H X L h a b p z :
  image_unary_cell z -> image_unary_cell (reassoc move_out W H X L h a b p z).
Proof. unfold reassoc. apply image_move_out_unary. Qed.

Local Lemma image_assoc_substitution f W X Y Z h a b :
  sub f (assoc W X Y Z h a b) = assoc (sub f W) (sub f X) (sub f Y) (sub f Z) (sub f h) (sub f a) (sub f b).
Proof. reflexivity. Qed.

Local Lemma image_comp3_substitution f W X Y Z h a b :
  sub f (comp3 W X Y Z h a b) = comp3 (sub f W) (sub f X) (sub f Y) (sub f Z) (sub f h) (sub f a) (sub f b).
Proof. reflexivity. Qed.

Lemma image_reassoc_in_substitution f W H X L h a b p z : image_unary_cell z ->
  sub_cel f (reassoc move_in W H X L h a b p z) =
  reassoc move_in (sub f W) (sub f H) (sub f X) (sub f L) (sub f h) (sub f a) (sub f b) (sub f p) (sub_cel f z).
Proof.
  intro unary. unfold reassoc. rewrite image_move_in_substitution by exact unary.
  now rewrite !image_assoc_substitution, !image_comp3_substitution, !PasteSubstitution.subst_thenm.
Qed.

Lemma image_reassoc_out_substitution f W H X L h a b p z : image_unary_cell z ->
  sub_cel f (reassoc move_out W H X L h a b p z) =
  reassoc move_out (sub f W) (sub f H) (sub f X) (sub f L) (sub f h) (sub f a) (sub f b) (sub f p) (sub_cel f z).
Proof.
  intro unary. unfold reassoc. rewrite image_move_out_substitution by exact unary.
  now rewrite !image_assoc_substitution, !image_comp3_substitution, !PasteSubstitution.subst_thenm.
Qed.
