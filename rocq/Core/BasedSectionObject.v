(* Form sections over a based carrier through one ambient groupoid.
   The total base of the resulting family may be an arbitrary object. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Desc
  Core.Structures Core.StructureNames Core.GroupoidPullback Core.CarrierData
  Core.ExtensionSections Core.DependentProductPullback Core.PointMorphisms.
From CaTTExp Require Import Core.SectionMapPostcomposition.
Import ListNotations.
Module Post := SectionMapPostcomposition.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition S0 := v 0.
Local Definition R := v 1.
Local Definition u := v 2.
Local Definition B := v 3.
Local Definition b := v 4.
Local Definition BR := pull st R S0 u B b.
Local Definition r := mp BR R (p_up st R S0 u B b).
Local Definition M := v 5.
Local Definition h := mp M BR (v 6).
Local Definition m := cmp h r.
Local Definition id_eval := id_ BR.

Definition based_section_context :=
  ctx_of [star; star; ob 1 0; star; ob 3 0; star; hom M BR;
    datum_c st S0; datum_r st cell S0 7].
Local Abbreviation G := based_section_context.

Local Definition post_args :=
  subs [S0; R; u; M; tm m; BR; tm r; tm h; pf (same cell m)].
Local Definition test_args :=
  subs [S0; R; u; BR; tm r; B; b; v 7; v 8; tm id_eval; pf (one_l cell r)].
Local Definition base_sections_args := subs [S0; R; u; BR; tm r].
Local Definition family_sections_args := subs [S0; R; u; M; tm m].
Local Definition base_sections := subst_tm extension_sections_object base_sections_args.
Local Definition family_sections := subst_tm extension_sections_object family_sections_args.
Local Definition forget := subst_tm section_map_postcomposition post_args.
Local Definition choose := subst_tm dependent_product_lift test_args.
Local Definition span := subs [family_sections; base_sections; forget; B; choose].
Definition based_section_object := pull st family_sections base_sections forget B choose.
Definition based_section_projection := p_down st family_sections base_sections forget B choose.

Local Lemma post_args_ok : ok_sub K bare_kernel G post_args section_map_postcomposition_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma test_args_ok : ok_sub K bare_kernel G test_args dependent_product_lifting_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.

Theorem based_section_object_ok :
  (ok_tm K bare_kernel G based_section_object star *
   ok_tm K bare_kernel G based_section_projection (hom based_section_object B))%type.
Proof.
  assert (args : ok_sub K bare_kernel G span (Brep.take 5 (pull_sig (K := K)))).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ test_args_ok eq_refl _ _ (fst dependent_product_lift_ok))].
    apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ post_args_ok eq_refl _ _ (fst section_map_postcomposition_ok))].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  assert (formation : ok_tm K bare_kernel (Brep.take 5 (pull_sig (K := K)))
    (pull st (v 0) (v 1) (v 2) (v 3) (v 4)) star).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  assert (projection : ok_tm K bare_kernel (Brep.take 5 (pull_sig (K := K)))
    (p_down st (v 0) (v 1) (v 2) (v 3) (v 4))
    (hom (pull st (v 0) (v 1) (v 2) (v 3) (v 4)) (v 3))).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ formation).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projection).
Qed.
Print Assumptions based_section_object_ok.
