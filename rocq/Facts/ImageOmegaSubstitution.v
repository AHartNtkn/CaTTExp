(* Substitution of the comparison cell in the full image. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowsOverFormation ConeSubstitution FillersOverFormation
  ImageCellSubstitution ImageOmegaTemplate NamedTermSubstitution PasteSubstitution SourceSubstitution.
Import ListNotations.

Local Lemma omega_eq_con_substitution f g A t B r e u :
  sub f (con (ePt true g A t) B r [e; u]) =
  con (ePt true g (sub_ty f A) (sub f t)) (sub_ty (up_sub 2 f) B) (sub f r) [sub f e; sub f u].
Proof. reflexivity. Qed.

Local Lemma omega_refl_substitution f H t : sub f (refl H t) = refl (sub_hom f H) (sub f t).
Proof.
  unfold refl, over_generic.
  rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution,
    shape_args_substitution, subst_gencoh, subst_args_app. reflexivity.
Qed.

Local Lemma omega_hom_projection f c : sub_hom f (hom_of c) = hom_of (sub_cel f c).
Proof. reflexivity. Qed.

Local Lemma omega_term_projection f c : sub f (term c) = term (sub_cel f c).
Proof. reflexivity. Qed.

Local Lemma omega_view_substitution f A : sub_hom f (view A) = view (sub_ty f A).
Proof. symmetry. apply view_substitution. Qed.

Local Lemma omega_lifted_var f : sub (up_sub 2 f) (var 1) = var 1.
Proof. reflexivity. Qed.

Local Ltac solve_image_unary :=
  lazymatch goal with
  | |- image_unary_cell (Hc _ _ _ _ _) => apply image_Hc_unary
  | |- image_unary_cell (pre _ _ _) => apply image_pre_unary; solve_image_unary
  | |- image_unary_cell (postc _ _ _) => apply image_post_unary; solve_image_unary
  | |- image_unary_cell (reassoc move_in _ _ _ _ _ _ _ _ _) => apply image_reassoc_in_unary; solve_image_unary
  | |- image_unary_cell (reassoc move_out _ _ _ _ _ _ _ _ _) => apply image_reassoc_out_unary; solve_image_unary
  end.

Lemma omega_body_substitution f W H X L h a b p d g r od k :
  sub f (omega_body W H X L h a b p d g r od k) =
  omega_body (sub f W) (sub f H) (sub f X) (sub f L) (sub f h) (sub f a) (sub f b)
    (sub f p) (sub f d) (sub f g) (sub f r) (sub f od) (sub f k).
Proof.
  unfold omega_body. cbn zeta. rewrite !wk_zero.
  rewrite subst_glue. cbn [sub_args map].
  rewrite !omega_eq_con_substitution, !subst_gencoh. cbn [sub_args map].
  rewrite !omega_refl_substitution, !subst_eq_, !omega_view_substitution, !subst_wk_ty.
  rewrite <- !ty_of_substitution.
  rewrite !sub_wk_ambient.
  rewrite !omega_hom_projection, !omega_term_projection.
  repeat lazymatch goal with
  | |- context [sub_cel ?σ (reassoc move_in ?W ?H ?X ?L ?h ?a ?b ?p ?z)] =>
      rewrite (image_reassoc_in_substitution σ W H X L h a b p z) by solve_image_unary
  | |- context [sub_cel ?σ (reassoc move_out ?W ?H ?X ?L ?h ?a ?b ?p ?z)] =>
      rewrite (image_reassoc_out_substitution σ W H X L h a b p z) by solve_image_unary
  | |- context [sub_cel ?σ (pre ?W ?h ?z)] =>
      rewrite (image_pre_substitution σ W h z) by solve_image_unary
  | |- context [sub_cel ?σ (postc ?z ?Z ?p)] =>
      rewrite (image_post_substitution σ z Z p) by solve_image_unary
  | |- context [sub_cel ?σ (Hc ?W ?Z ?x ?y ?t)] =>
      rewrite (image_Hc_substitution σ W Z x y t)
  end.
  now rewrite !sub_wk_ambient, !subst_thenm, !omega_lifted_var.
Qed.

Lemma full_omega_body_form X L p d od :
  let P := arrows_over X L p in let Q := fillers_over X L p in
  full_omega X L p d od = omega_body (gen Q 0) (gen P 0) X L (gen Q 1) (gen P 1) (gen P 2)
    p d (gen P 3) (gen Q 2) od (gen Q 3).
Proof. reflexivity. Qed.

Local Lemma omega_arrow_generator_substitution f X L p i :
  sub f (gen (arrows_over X L p) i) = gen (arrows_over (sub f X) (sub f L) (sub f p)) i.
Proof.
  change (gen (sub_sg f (arrows_over X L p)) i = gen (arrows_over (sub f X) (sub f L) (sub f p)) i).
  now rewrite arrows_over_substitution.
Qed.

Local Lemma omega_filler_generator_substitution f X L p i :
  sub f (gen (fillers_over X L p) i) = gen (fillers_over (sub f X) (sub f L) (sub f p)) i.
Proof.
  change (gen (sub_sg f (fillers_over X L p)) i = gen (fillers_over (sub f X) (sub f L) (sub f p)) i).
  now rewrite fillers_over_substitution.
Qed.

Lemma full_omega_substitution f X L p d od :
  sub f (full_omega X L p d od) = full_omega (sub f X) (sub f L) (sub f p) (sub f d) (sub f od).
Proof.
  rewrite !full_omega_body_form, omega_body_substitution.
  now rewrite !omega_arrow_generator_substitution, !omega_filler_generator_substitution.
Qed.
