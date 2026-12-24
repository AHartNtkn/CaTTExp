(* The section test used for pulling a cover back over a groupoid. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.Structures Core.StructureNames Core.CarrierData Core.GroupoidFibrations
  Core.RelativeImage Core.ExtensionSections.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation X := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation Y := (v 3).
Local Abbreviation g := (v 4).
Local Definition original_image := relative_image st cell X B f.
Local Definition original_projection := relative_image_projection st cell X B f.
Definition covering_restriction_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; datum_c st B; datum_r st cell B 5;
    eqv star original_image B;
    eqv (hom original_image B) (arrow_of cell star original_image B (v 7)) original_projection].
Local Abbreviation G := covering_restriction_context.

Definition restricted_source := pull st X B f Y g.
Definition restricted_projection := p_down st X B f Y g.
Local Abbreviation F := restricted_source.
Local Abbreviation q := restricted_projection.
Definition restricted_image := relative_image st cell F Y q.
Definition restricted_image_projection := relative_image_projection st cell F Y q.
Local Abbreviation I := restricted_image.
Local Abbreviation p := restricted_image_projection.

Local Definition domain := ext_head st true Y B g X f.
Local Definition left := at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs [Y; B; g; X; f]).
Local Definition right := at_head st s_gen false 5 7 (sig_ix (ext_sig true)) (subs [Y; B; g; X; f]).
Local Definition arrow := at_head st s_gen false 5 8 (sig_ix (ext_sig true)) (subs [Y; B; g; X; f]).
Local Definition directed := comp domain Y left B g.
Local Definition other := comp domain X right B f.
Local Definition converted := subst_tm phi_bar (subs [B; v 5; v 6; domain; directed; other; arrow]).
Local Definition triangle := pf (turn cell (eqn domain B directed other converted)).
Local Definition into_pullback := pair_ st X B f Y g domain right left triangle.
Local Definition down :=
  pair_down st cell X B f Y g domain right left triangle.
Local Definition unit := relative_image_factor st cell F Y q.
Local Definition unit_triangle := relative_image_factor_comparison st cell F Y q.
Local Definition a := mp domain F into_pullback.
Local Definition b := mp F I unit.
Local Definition c := mp I Y p.
Definition cover_section_evaluation := tm (cmp a b).
Definition cover_section_triangle :=
  pf (path cell (assoc cell a b c)
    [pre_ cell a (eqn F Y (tm (cmp b c)) q unit_triangle);
     turn cell (eqn domain Y left (tm (cmp a (mp F Y q))) down)]).

Definition cover_section_parameters := subs [B; Y; g; I; p].
Definition cover_restriction_section_object := subst_tm extension_sections_object cover_section_parameters.
Definition cover_restriction_section_projection := subst_tm extension_sections_projection cover_section_parameters.
Local Definition section_cone := subs [B; Y; g; I; p; X; f; cover_section_evaluation; cover_section_triangle].
Local Lemma section_cone_ok : ok_sub K bare_kernel G section_cone extension_sections_signature.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition cover_to_section_test := subst_tm extension_sections_lift section_cone.
Definition cover_to_section_test_triangle := subst_tm extension_sections_lift_over_base section_cone.
Theorem cover_to_section_test_ok :
  (ok_tm K bare_kernel G cover_to_section_test (hom X cover_restriction_section_object) *
   ok_tm K bare_kernel G cover_to_section_test_triangle
    (eqv (hom X B) f
      (comp X cover_restriction_section_object cover_to_section_test B cover_restriction_section_projection)))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ section_cone_ok eq_refl _ _ extension_sections_lift_ok).
  - exact (tm_subst K bare_kernel _ _ _ section_cone_ok eq_refl _ _ extension_sections_lift_over_base_ok).
Qed.
Print Assumptions cover_to_section_test_ok.
