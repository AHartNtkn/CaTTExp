(* The four declarations of fullness, written with their ambient parameters. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FillersOverFormation
  ImageCellSubstitution ImageOmegaSubstitution PostcompositionSubstitution.
Import ListNotations.

Definition image_lifting_arrow X L p :=
  let P := arrows_over X L p in
  cell To 1 (maps [gen P 0] X) (gen P 1) (gen P 2).

Definition image_arrow_over X L p d :=
  let P := arrows_over X L p in
  let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  eqc (postc (Hc H X a b d) L p)
      (Hc H L (thenm H X L a p) (thenm H X L b p) (gen P 3)).

Definition image_lifting_comparison X L p d :=
  let P := arrows_over X L p in
  let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in let h := gen Q 1 in
  eqc (pre W h (Hc H X a b d))
      (Hc W X (thenm W H X h a) (thenm W H X h b) (gen Q 2)).

Definition image_comparison_over X L p d od e :=
  let k := postc (Cel (view (image_lifting_comparison X L p d)) e) L p in
  eqT (ty_of (hom_of k)) (term k) (full_omega X L p d od).

Local Lemma arrows_over_generator_substitution f X L p i :
  sub f (gen (arrows_over X L p) i) =
  gen (arrows_over (sub f X) (sub f L) (sub f p)) i.
Proof.
  change (gen (sub_sg f (arrows_over X L p)) i =
    gen (arrows_over (sub f X) (sub f L) (sub f p)) i).
  now rewrite ArrowsOverFormation.arrows_over_substitution.
Qed.

Local Lemma fillers_over_generator_substitution f X L p i :
  sub f (gen (fillers_over X L p) i) =
  gen (fillers_over (sub f X) (sub f L) (sub f p)) i.
Proof.
  change (gen (sub_sg f (fillers_over X L p)) i =
    gen (fillers_over (sub f X) (sub f L) (sub f p)) i).
  now rewrite fillers_over_substitution.
Qed.

Local Lemma image_thenm_substitution f W X L p q :
  sub f (thenm W X L p q) = thenm (sub f W) (sub f X) (sub f L) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Lemma image_lifting_arrow_substitution f X L p :
  sub_ty f (image_lifting_arrow X L p) =
  image_lifting_arrow (sub f X) (sub f L) (sub f p).
Proof.
  unfold image_lifting_arrow.
  set (P := arrows_over X L p).
  change (cell To 1 (maps [sub f (gen P 0)] (sub f X)) (sub f (gen P 1)) (sub f (gen P 2)) =
    image_lifting_arrow (sub f X) (sub f L) (sub f p)).
  unfold P. now rewrite !arrows_over_generator_substitution.
Qed.

Lemma image_arrow_over_substitution f X L p d :
  sub_ty f (image_arrow_over X L p d) =
  image_arrow_over (sub f X) (sub f L) (sub f p) (sub f d).
Proof.
  unfold image_arrow_over.
  rewrite image_eqc_substitution, image_post_substitution by apply image_Hc_unary.
  now rewrite !image_Hc_substitution, !image_thenm_substitution, !arrows_over_generator_substitution.
Qed.

Lemma image_lifting_comparison_substitution f X L p d :
  sub_ty f (image_lifting_comparison X L p d) =
  image_lifting_comparison (sub f X) (sub f L) (sub f p) (sub f d).
Proof.
  unfold image_lifting_comparison.
  rewrite image_eqc_substitution, image_pre_substitution by apply image_Hc_unary.
  now rewrite !image_Hc_substitution, !image_thenm_substitution,
    !arrows_over_generator_substitution, !fillers_over_generator_substitution.
Qed.

Local Lemma image_comparison_cell_substitution f X L p d e :
  sub_cel f (postc (Cel (view (image_lifting_comparison X L p d)) e) L p) =
  postc (Cel (view (image_lifting_comparison (sub f X) (sub f L) (sub f p) (sub f d))) (sub f e))
    (sub f L) (sub f p).
Proof.
  rewrite postc_substitution by discriminate.
  now rewrite <- view_substitution, image_lifting_comparison_substitution.
Qed.

Local Lemma eqT_cel_substitution f c w :
  sub_ty f (eqT (ty_of (hom_of c)) (term c) w) =
  eqT (ty_of (hom_of (sub_cel f c))) (term (sub_cel f c)) (sub f w).
Proof.
  destruct c as [H t].
  rewrite subst_eqT.
  change (eqT (sub_ty f (ty_of H)) (sub f t) (sub f w) =
    eqT (ty_of (sub_hom f H)) (sub f t) (sub f w)).
  now rewrite ty_of_substitution.
Qed.

Lemma image_comparison_over_substitution f X L p d od e :
  sub_ty f (image_comparison_over X L p d od e) =
  image_comparison_over (sub f X) (sub f L) (sub f p) (sub f d) (sub f od) (sub f e).
Proof.
  unfold image_comparison_over.
  now rewrite eqT_cel_substitution, image_comparison_cell_substitution, full_omega_substitution.
Qed.
