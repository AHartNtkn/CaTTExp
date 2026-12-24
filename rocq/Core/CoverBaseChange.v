(* Ordinary pullback stability for covers over a groupoid. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.RelativeImage Core.UniverseCoverFactor Core.MonicSection.
From CaTTExp Require Import Core.CoverRestrictionData Core.CoverRestrictionSection Core.SectionProjectionMonic.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := covering_restriction_context.
Local Abbreviation X := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation Y := (v 3).
Local Abbreviation J := cover_restriction_section_object.
Local Abbreviation j := cover_restriction_section_projection.
Local Abbreviation I := restricted_image.
Local Abbreviation p := restricted_image_projection.

Local Definition section_monic_args :=
  sub_extend (sub_extend cover_section_parameters
    (relative_image_diagonal st cell restricted_source Y restricted_projection))
    (relative_image_diagonal_comparison st cell restricted_source Y restricted_projection).
Local Lemma section_monic_args_ok : ok_sub K bare_kernel G section_monic_args section_projection_monic_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition j_monic := subst_tm section_projection_diagonal section_monic_args.
Local Definition j_monic_law := subst_tm section_projection_diagonal_law section_monic_args.
Local Definition into := eqn X B f (comp X J cover_to_section_test B j) cover_to_section_test_triangle.
Local Definition cover_args :=
  subs [X; B; f; J; j; cover_to_section_test; pf (turn cell into); j_monic; j_monic_law; v 7; v 8].
Local Lemma cover_prefix_ok :
  ok_sub K bare_kernel G (subs [X; B; f; J; j; cover_to_section_test; pf (turn cell into)])
    (Brep.take 7 cover_test_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma cover_args_ok : ok_sub K bare_kernel G cover_args cover_test_context.
Proof.
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ section_monic_args_ok eq_refl _ _
    (snd section_projection_monic))].
  apply ok_snoc; [exact cover_prefix_ok|].
  exact (tm_subst K bare_kernel _ _ _ section_monic_args_ok eq_refl _ _ (fst section_projection_monic)).
Qed.
Local Lemma factor_section_ok :
  ok_tm K bare_kernel cover_test_context cover_factor_section (hom (v 1) (v 3)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition section_args :=
  sub_extend (sub_extend (ids 9) (subst_tm cover_factor_section cover_args))
    (subst_tm cover_factor_section_law cover_args).
Local Lemma section_args_ok : ok_sub K bare_kernel G section_args cover_projection_section_context.
Proof.
  apply ok_snoc; [|exact (cover_factor_section_law_at _ _ cover_args_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ cover_args_ok eq_refl _ _ factor_section_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition image_diagonal := relative_image_diagonal st cell restricted_source Y restricted_projection.
Local Definition image_diagonal_law := relative_image_diagonal_comparison st cell restricted_source Y restricted_projection.
Local Definition image_args :=
  subs [I; Y; p; image_diagonal; image_diagonal_law;
    subst_tm restricted_image_section section_args; subst_tm restricted_image_section_law section_args].
Local Lemma image_args_ok : ok_sub K bare_kernel G image_args monic_section_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ section_args_ok eq_refl _ _ (snd restricted_image_section_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ section_args_ok eq_refl _ _ (fst restricted_image_section_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition covering_restriction := subst_tm monic_section_inverse image_args.
Definition covering_restriction_arrow := subst_tm monic_section_inverse_arrow image_args.
Theorem covering_restriction_ok :
  (ok_tm K bare_kernel G covering_restriction (eqv star I Y) *
   ok_tm K bare_kernel G covering_restriction_arrow
    (eqv (hom I Y) (arrow_of cell star I Y covering_restriction) p))%type.
Proof. exact (monic_section_inverse_at _ _ image_args_ok). Qed.
Print Assumptions covering_restriction_ok.
