(* Evaluate a based section over the ambient groupoid, retaining
   its projection to the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Desc
  Core.Structures Core.StructureNames Core.ExtensionSections Core.DependentProductPullback.
From CaTTExp Require Import Core.BasedSectionObject Core.SectionMapPostcomposition.
Import ListNotations.
Module Based := BasedSectionObject.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := based_section_context.

Local Definition D := based_section_object.
Local Definition X := Based.family_sections.
Local Definition Y := Based.base_sections.
Local Definition S0 := Based.S0.
Local Definition R := Based.R.
Local Definition B := Based.B.
Local Definition M := Based.M.
Local Definition f := mp X Y Based.forget.
Local Definition g := mp B Y Based.choose.
Local Definition pX := mp X S0 (subst_tm extension_sections_projection Based.family_sections_args).
Local Definition pY := mp Y S0 (subst_tm extension_sections_projection Based.base_sections_args).
Local Definition b := mp B S0 Based.b.
Local Definition source :=
  mp D X (p_up st X Y (tm f) B (tm g)).
Local Definition base := mp D B based_section_projection.
Local Definition d := eqn D Y (tm (cmp source f)) (tm (cmp base g))
  (p_cell st X Y (tm f) B (tm g)).
Local Definition f_over := eqn X S0 (tm pX) (tm (cmp f pY))
  (subst_tm section_map_postcomposition_over Based.post_args).
Local Definition g_over := eqn B S0 (tm b) (tm (cmp g pY))
  (subst_tm dependent_product_lift_over Based.test_args).

Definition based_section_ambient_triangle :=
  pf (path cell (pre_ cell base g_over)
    [turn cell (assoc cell base g pY); turn cell (post_ cell d pY);
     assoc cell source f pY; pre_ cell source (turn cell f_over)]).
Definition based_section_ambient_projection := tm (cmp base b).
Local Definition theta := eqn D S0 based_section_ambient_projection (tm (cmp source pX))
  based_section_ambient_triangle.

Local Definition ambient_context :=
  let X := v 0 in let Y := v 1 in let B := v 2 in let S := v 3 in let D := v 4 in
  let f := mp X Y (v 5) in let g := mp B Y (v 6) in let pX := mp X S (v 7) in
  let pY := mp Y S (v 8) in let b := mp B S (v 9) in let source := mp D X (v 10) in
  let base := mp D B (v 11) in
  let d := eqn D Y (tm (cmp source f)) (tm (cmp base g)) (v 12) in
  let f_over := eqn X S (tm pX) (tm (cmp f pY)) (v 13) in
  let g_over := eqn B S (tm b) (tm (cmp g pY)) (v 14) in
  ctx_of [star; star; star; star; star; ob 0 1; ob 2 1; ob 0 3; ob 1 3; ob 2 3; ob 4 0; ob 4 2;
    eq_ty d; eq_ty f_over; eq_ty g_over].
Local Definition ambient_proof :=
  let f := mp (v 0) (v 1) (v 5) in let g := mp (v 2) (v 1) (v 6) in
  let pX := mp (v 0) (v 3) (v 7) in let pY := mp (v 1) (v 3) (v 8) in
  let b := mp (v 2) (v 3) (v 9) in let source := mp (v 4) (v 0) (v 10) in let base := mp (v 4) (v 2) (v 11) in
  let d := eqn (v 4) (v 1) (tm (cmp source f)) (tm (cmp base g)) (v 12) in
  let f_over := eqn (v 0) (v 3) (tm pX) (tm (cmp f pY)) (v 13) in
  let g_over := eqn (v 2) (v 3) (tm b) (tm (cmp g pY)) (v 14) in
  pf (path cell (pre_ cell base g_over)
    [turn cell (assoc cell base g pY); turn cell (post_ cell d pY);
     assoc cell source f pY; pre_ cell source (turn cell f_over)]).
Local Lemma ambient_proof_ok : ok_tm K bare_kernel ambient_context ambient_proof
  (eqv (ob 4 3) (comp (v 4) (v 2) (v 11) (v 3) (v 9)) (comp (v 4) (v 0) (v 10) (v 3) (v 7))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma theta_ok : ok_tm K bare_kernel G based_section_ambient_triangle (eq_ty theta).
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [X; Y; B; S0; D; tm f; tm g; tm pX; tm pY; tm b; tm source; tm base; pf d; pf f_over; pf g_over])
    ambient_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Based.test_args_ok eq_refl _ _ (snd dependent_product_lift_ok))].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Based.post_args_ok eq_refl _ _ (snd section_map_postcomposition_ok))].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ ambient_proof_ok).
Qed.

Local Definition m := Based.m.
Local Definition eval_args := subs [S0; R; Based.u; M; tm m; D; based_section_ambient_projection;
  v 7; v 8; tm source; pf theta].
Definition based_section_ambient_domain := pull st R S0 Based.u D based_section_ambient_projection.
Definition based_section_ambient_evaluation := subst_tm dependent_product_evaluation eval_args.
Definition based_section_ambient_evaluation_over := subst_tm dependent_product_evaluation_over eval_args.
Theorem based_section_ambient_evaluation_ok :
  (ok_tm K bare_kernel G based_section_ambient_evaluation (hom based_section_ambient_domain M) *
   ok_tm K bare_kernel G based_section_ambient_evaluation_over
     (eqv (hom based_section_ambient_domain R)
       (comp based_section_ambient_domain M based_section_ambient_evaluation R (tm m))
       (p_up st R S0 Based.u D based_section_ambient_projection)))%type.
Proof.
  assert (args : ok_sub K bare_kernel G eval_args dependent_product_evaluation_context).
  { apply ok_snoc; [|exact theta_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (fst dependent_product_evaluation_ok)).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (snd dependent_product_evaluation_ok)).
Qed.
Print Assumptions based_section_ambient_evaluation_ok.
