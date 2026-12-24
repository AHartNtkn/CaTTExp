(* Convert section evaluations between the comma presentation of a
   dependent product and the ordinary pullback over a groupoid. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Structures
  Core.StructureNames Core.Desc Core.CarrierData Core.GroupoidPullback
  Core.ExtensionSections Core.ExtensionSectionMaps Core.SectionConeReconstruction.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation S0 := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation u := (v 2).
Local Abbreviation M := (v 3).
Local Abbreviation m := (v 4).
Local Abbreviation W := (v 5).
Local Abbreviation w := (v 6).
Local Definition P := pull st R S0 u W w.
Local Definition C := ext_head st true R S0 u W w.
Local Definition p := mp P R (p_up st R S0 u W w).
Local Definition c := mp C R (at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs [R; S0; u; W; w])).
Local Definition m_map := mp M R m.
Local Definition comparison_args := subs [R; S0; u; W; w; v 7; v 8].
Local Definition old_args := subs [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 9; v 10].
Local Definition new_evaluation := mp C M (subst_tm section_action_evaluation old_args).
Local Definition new_triangle := eqn C R (tm (cmp new_evaluation m_map)) (tm c)
  (subst_tm section_action_triangle old_args).
Local Definition q := mp P C (subst_tm pullback_to_comma comparison_args).
Local Definition q_triangle := eqn P R (tm p) (tm (cmp q c))
  (subst_tm pullback_to_comma_left comparison_args).

Definition dependent_product_evaluation_context :=
  ctx_of [star; star; ob 1 0; star; ob 3 1; star; ob 5 0;
    datum_c st S0; datum_r st cell S0 7; hom W extension_sections_object;
    eqv (hom W S0) w (comp W extension_sections_object (v 9) S0 extension_sections_projection)].
Local Abbreviation G := dependent_product_evaluation_context.
Definition dependent_product_evaluation := tm (cmp q new_evaluation).
Definition dependent_product_evaluation_over :=
  pf (path cell (assoc cell q new_evaluation m_map)
    [pre_ cell q new_triangle; turn cell q_triangle]).
Theorem dependent_product_evaluation_ok :
  (ok_tm K bare_kernel G dependent_product_evaluation (hom P M) *
   ok_tm K bare_kernel G dependent_product_evaluation_over
     (eqv (hom P R) (comp P M dependent_product_evaluation R m) (tm p)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition given_evaluation := mp P M (v 9).
Local Definition given_triangle := eqn P R (tm (cmp given_evaluation m_map)) (tm p) (v 10).
Local Definition z := mp C P (subst_tm comma_to_pullback comparison_args).
Local Definition z_triangle := eqn C R (tm c) (tm (cmp z p))
  (subst_tm comma_to_pullback_left comparison_args).
Definition dependent_product_lifting_context :=
  ctx_of [star; star; ob 1 0; star; ob 3 1; star; ob 5 0;
    datum_c st S0; datum_r st cell S0 7; hom P M; eq_ty given_triangle].
Local Abbreviation L := dependent_product_lifting_context.
Local Definition evaluated := tm (cmp z given_evaluation).
Local Definition triangle :=
  pf (path cell (assoc cell z given_evaluation m_map)
    [pre_ cell z given_triangle; turn cell z_triangle]).
Local Definition lift_args := subs [S0; R; u; M; m; W; w; evaluated; triangle].
Definition dependent_product_lift := subst_tm extension_sections_lift lift_args.
Definition dependent_product_lift_over :=
  subst_tm extension_sections_lift_over_base lift_args.
Theorem dependent_product_lift_ok :
  (ok_tm K bare_kernel L dependent_product_lift (hom W extension_sections_object) *
   ok_tm K bare_kernel L dependent_product_lift_over
     (eqv (hom W S0) w (comp W extension_sections_object dependent_product_lift S0 extension_sections_projection)))%type.
Proof.
  assert (args : ok_sub K bare_kernel L lift_args extension_sections_signature).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ extension_sections_lift_ok).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ extension_sections_lift_over_base_ok).
Qed.
Print Assumptions dependent_product_evaluation_ok.
Print Assumptions dependent_product_lift_ok.
