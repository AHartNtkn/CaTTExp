(* Read the relative transport map and its projection at a supplied comma point (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution NamedTermSubstitution
  PasteSubstitution SignatureOverCellPartsSubstitution SourceSubstitution TransportCommaNaturality.
Import ListNotations.

Local Lemma transport_projection_substitution f W U E X l a p x y o b :
  sub f (transport_projection_cell W U E X l a p x y o b) =
  transport_projection_cell (sub f W) (sub f U) (sub f E) (sub f X) (sub f l)
    (sub f a) (sub f p) (sub f x) (sub f y) (sub f o) (sub f b).
Proof. unfold transport_projection_cell. apply subst_gencoh. Qed.

Theorem relative_comma_at_point v s E X p a o W u x arrow :
  let J := comma_sg v s E X p in let σ := [arrow;x;u;W] in
  let k := lft J σ 0 in
  (TransportCommaNaturality.total_map J E a)[! σ] = thenm W (gen J 0) E k a /\
  (TransportCommaNaturality.map_projection J E X p a o)[! σ] =
    transport_projection_cell W (gen J 0) E X k a p (gen J 2) x o (cone_beta J σ 2).
Proof.
  intros J σ k.
  assert (cancel : forall t, sub (at_ σ) (wk 4 t) = t).
  { intro t. exact (SourceSubstitution.subst_args_cancel_wk σ t). }
  assert (weakened : wk_sg 4 J = comma_sg v s (wk 4 E) (wk 4 X) (wk 4 p)).
  { unfold J. rewrite ConeSubstitution.wk_sg_as_sub, comma_sig_substitution.
    now rewrite <- !wk_as_sub. }
  assert (read_ids : sub_args (at_ σ) (ids 4) = σ) by reflexivity.
  assert (read_lift : (lft (wk_sg 4 J) (ids 4) 0)[! σ] = k).
  { rewrite weakened, SignatureOverCellPartsSubstitution.lft_comma_substitution,
      !cancel, read_ids. reflexivity. }
  assert (read_gen : forall i, (gen (wk_sg 4 J) i)[! σ] = gen J i).
  { intro i. rewrite weakened, SignatureOverCellPartsSubstitution.gen_comma_substitution, !cancel.
    reflexivity. }
  assert (read_beta : (cone_beta (wk_sg 4 J) (ids 4) 2)[! σ] = cone_beta J σ 2).
  { rewrite weakened, SignatureOverCellPartsSubstitution.comma_cone_beta_substitution by reflexivity.
    now rewrite !cancel, read_ids. }
  split.
  - unfold TransportCommaNaturality.total_map. cbv zeta.
    now rewrite subst_thenm, read_gen, read_lift, !cancel.
  - unfold TransportCommaNaturality.map_projection. cbv zeta.
    rewrite transport_projection_substitution.
    now rewrite !read_gen, read_lift, read_beta, !cancel.
Qed.
