(* The identity is a cover, with ordinary inverse data for its image inclusion. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells
  Core.RelativeImage Core.MonicSection.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation identity := (unit_ star A).
Local Definition I := relative_image st cell A A identity.
Local Definition i := relative_image_projection st cell A A identity.
Local Definition eta := relative_image_factor st cell A A identity.

Definition identity_cover_context : Ctx K := ctx_of [star].
Definition identity_cover_test : Sub K :=
  subs [I; A; i; relative_image_diagonal st cell A A identity;
    relative_image_diagonal_comparison st cell A A identity; eta;
    relative_image_factor_comparison st cell A A identity].

Lemma identity_cover_test_ok :
  ok_sub K bare_kernel identity_cover_context identity_cover_test monic_section_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition identity_cover := subst_tm monic_section_inverse identity_cover_test.
Definition identity_cover_arrow := subst_tm monic_section_inverse_arrow identity_cover_test.

Theorem identity_cover_ok :
  (ok_tm K bare_kernel identity_cover_context identity_cover (eqv star I A) *
   ok_tm K bare_kernel identity_cover_context identity_cover_arrow
    (eqv (hom I A) (arrow_of cell star I A identity_cover) i))%type.
Proof. exact (monic_section_inverse_at _ _ identity_cover_test_ok). Qed.

Print Assumptions identity_cover_ok.
