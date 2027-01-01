From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import Def19FamilyBoundaryActions.
From CaTTExp.Tests Require Import OverStar Def19TensorShape.
From CaTTExp.Facts Require Import SourceSubstitution NamedTermSubstitution
  ConeSubstitution PasteSubstitution RelativePlaceLookup.
Import ListNotations.

Local Opaque thenm eqT pull_sg glue postc.

Local Definition d_boundary F X H a b m e :=
  let E := fam_total F in let p := fam_map F in
  let B := pull_sg E H X p b in let A := pull_sg E H X p a in
  let P := gen B 0 in let Q := gen A 0 in
  let q := gen A 1 in let qa := gen A 2 in let qb := gen B 2 in
  let wa := thenm P Q H m qa in let w := thenm P Q E m q in
  let qa_to_X := thenm Q H X qa a in let q_to_X := thenm Q E X q p in
  let c := glue (H1 P X)
    [thenm P E X w p; thenm P Q X m q_to_X; thenm P Q X m qa_to_X;
     thenm P H X wa a; thenm P H X qb a]
    [(1, 0, assoc P Q E X m q p);
     (1, 2, whisk_eq P Q X m q_to_X qa_to_X (gen A 3));
     (2, 3, assoc P Q H X m qa a);
     (3, 4, term (postc (Cel (view (eqT (maps [P] H) wa qb)) e) X a))]
    0 4 in
  (w, c).

Local Lemma d_boundary_exact n :
  let H := gen (wk_sg n fullness_arrows) in
  d_value_at n = d_boundary (fam Cart Before n) (var (fib_size + n))
    (H 0) (H 1) (H 2) (H 3) (H 4).
Proof. reflexivity. Qed.

Local Lemma d_boundary_substitution f v s G X H a b m e :
  length G = fib_size ->
  let F := Fam v s G in
  let '(g, square) := d_boundary F X H a b m e in
  (sub f g, sub f square) =
  d_boundary (sub_fam f F) (sub f X) (sub f H) (sub f a) (sub f b) (sub f m) (sub f e).
Proof.
  intro width. cbn zeta.
  destruct (filler_family_projections f v s G width) as [total map_].
  unfold d_boundary. cbn zeta. rewrite total, map_.
  rewrite subst_glue, filler_h1_substitution. cbn [sub_args map].
  rewrite filler_post_eqT_substitution, !filler_assoc_substitution, filler_whisk_eq_substitution.
  now rewrite !subst_thenm, !subst_pull_part.
Qed.

Lemma filler_wk_signature_as_sub a P :
  wk_sg a P = sub_sg (fun i => var (a + i)) P.
Proof.
  pose proof (SourceSubstitution.wk_as_sub a (gen P 0)) as shifted.
  now injection shifted.
Qed.

Lemma filler_d_value_weakening n :
  d_value_at n = let '(g, c) := d_value_at 0 in (wk n g, wk n c).
Proof.
  rewrite !d_boundary_exact.
  pose proof (d_boundary_substitution (fun i => var (n + i)) Cart Before
    (vs 0 8) (var fib_size)
    (gen (wk_sg 0 fullness_arrows) 0) (gen (wk_sg 0 fullness_arrows) 1)
    (gen (wk_sg 0 fullness_arrows) 2) (gen (wk_sg 0 fullness_arrows) 3)
    (gen (wk_sg 0 fullness_arrows) 4) eq_refl) as action.
  cbn zeta in action.
  replace (fib_size + 0) with fib_size by lia.
  change (Fam Cart Before (vs 0 8)) with (fam Cart Before 0) in action.
  destruct (d_boundary (fam Cart Before 0) (var fib_size)
    (gen (wk_sg 0 fullness_arrows) 0) (gen (wk_sg 0 fullness_arrows) 1)
    (gen (wk_sg 0 fullness_arrows) 2) (gen (wk_sg 0 fullness_arrows) 3)
    (gen (wk_sg 0 fullness_arrows) 4)) as [g c].
  cbn beta iota zeta. rewrite !wk_as_sub, action.
  assert (family : sub_fam (fun i => var (n+i)) (fam Cart Before 0) =
    fam Cart Before n).
  { transitivity (wk_fam n (Fam Cart Before (vs 0 8))).
    - reflexivity.
    - rewrite RelativePlaceLookup.wk_fam_variables. unfold fam. now rewrite Nat.add_0_r. }
  rewrite family.
  assert (gen_image : forall i, sub (fun j => var (n + j)) (gen (wk_sg 0 fullness_arrows) i) =
    gen (wk_sg n fullness_arrows) i).
  { intro i. rewrite <- wk_as_sub.
    change (wk n (wk 0 (gen fullness_arrows i)) = wk n (gen fullness_arrows i)).
    now rewrite wk_zero. }
  rewrite !gen_image. change (sub (fun i => var (n + i)) (var fib_size)) with (var (n + fib_size)). now rewrite (Nat.add_comm n fib_size).
Qed.
