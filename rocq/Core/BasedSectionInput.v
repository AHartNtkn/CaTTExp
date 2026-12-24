(* The domain of ambient evaluation is the restriction of the original
   based family domain along the new section projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Desc Core.StructureNames
  Core.PullbackComposition.
From CaTTExp Require Import Core.BasedSectionObject Core.BasedSectionAmbientEvaluation.
Import ListNotations.
Module Based := BasedSectionObject.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := based_section_context.

Local Definition D := based_section_object.
Local Definition A := Based.BR.
Local Definition F := based_section_ambient_domain.
Local Definition pD := p_down st Based.R Based.S0 Based.u D based_section_ambient_projection.
Local Definition pR := p_up st Based.R Based.S0 Based.u D based_section_ambient_projection.
Local Definition pB := p_down st Based.R Based.S0 Based.u Based.B Based.b.

Local Definition args := subs [Based.R; Based.S0; Based.u; Based.B; Based.b; D; based_section_projection].
Local Lemma args_ok : ok_sub K bare_kernel G args consecutive_restriction_context.
Proof.
  apply ok_snoc; [|exact (snd based_section_object_ok)].
  apply ok_snoc; [|exact (fst based_section_object_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition based_section_input := subst_tm composite_restriction_first_leg args.
Definition based_section_input_over_family := subst_tm composite_restriction_first_over_left args.
Definition based_section_input_over_carrier := subst_tm composite_restriction_first_over_right args.
Theorem based_section_input_ok :
  (ok_tm K bare_kernel G based_section_input (hom F A) *
   ok_tm K bare_kernel G based_section_input_over_family
     (eqv (hom F Based.R) pR (comp F A based_section_input Based.R (tm Based.r))) *
   ok_tm K bare_kernel G based_section_input_over_carrier
     (eqv (hom F Based.B) (comp F D pD Based.B based_section_projection)
       (comp F A based_section_input Based.B pB)))%type.
Proof.
  split.
  - split.
    + exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ composite_restriction_first_leg_ok).
    + exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ composite_restriction_first_over_left_ok).
  - exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ composite_restriction_first_over_right_ok).
Qed.
Print Assumptions based_section_input_ok.
