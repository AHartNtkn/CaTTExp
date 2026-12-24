(* Read the evaluation and final cell of an ordinary section lift. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations
  Core.Structures Core.StructureNames Core.ExtensionSections Core.LastLifts
  Core.PointMorphisms Core.SectionTriangleReading Core.SectionLegReadings.
From CaTTExp Require Core.SectionConeReconstruction Core.SectionMapProjection.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := extension_sections_signature.
Local Abbreviation Reading := section_triangle_reading_context.
Local Definition lift_entry i := at_head st s_lift_cell false 5 i (sig_ix E) (ids 9).
Local Definition reading_args :=
  subs (Row 0 9 ++ firstn 3 (last_all st 5 E (Row 0 5)) ++
    [extension_sections_lift; lift_entry 6; lift_entry 7]).
Local Lemma reading_args_ok : ok_sub K bare_kernel E reading_args Reading.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition section_lift_evaluation_cell := subst_tm (pf SectionTriangleReading.eval_comparison) reading_args.
Definition section_lift_triangle_cell := subst_tm section_triangle_reading reading_args.

Theorem section_lift_evaluation_cell_ok :
  ok_tm K bare_kernel E section_lift_evaluation_cell
    (subst_ty (eq_ty SectionTriangleReading.eval_comparison) reading_args).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem section_lift_triangle_cell_ok :
  ok_tm K bare_kernel E section_lift_triangle_cell
    (subst_ty SectionTriangleReading.raw_motive reading_args).
Proof. exact (tm_subst K bare_kernel _ _ _ reading_args_ok eq_refl _ _ section_triangle_reading_ok). Qed.

Print Assumptions section_lift_evaluation_cell_ok.
Print Assumptions section_lift_triangle_cell_ok.

Module ReadAndRecover.
Local Definition H := ob (K := K) 0 1.
Local Definition f := mp (v 0) (v 1) (v 2).
Local Definition unit := one_l cell f.
Local Definition constant_path := eqn (v 0) (v 1) (v 3) (lhs unit) (v 5).
Local Definition raw := eqn (v 0) (v 1) (v 3) (v 4) (v 6).
Local Definition shown := path cell (turn cell unit) [turn cell constant_path; raw].
Local Definition restored := thn cell constant_path (thn cell unit shown).
Definition context := ctx_of [star; star; H; H; H; eq_ty constant_path; eq_ty raw].
Definition motive := eqv (eq_ty raw) (pf raw) (pf restored).
Definition proof := coh_ cell context motive (ids 7).
Lemma proof_ok : ok_tm K bare_kernel context proof motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End ReadAndRecover.

Local Definition W := v 5.
Local Definition B := v 0.
Local Definition displayed := lk 5 E (Row 0 5) (Row 5 4) 6 B.
Local Definition raw_prefix := con 5 E 6 (Row 0 5) (Row 5 4)
  (last_all st 5 E (Row 0 5)) (last_lifts st 5 E (Row 0 5) (Row 5 4)) B (v 6).
Local Definition restored_args :=
  subs [W; B; v 6; lhs raw_prefix; rhs displayed; pf raw_prefix; lift_entry 6].
Local Lemma restored_args_ok : ok_sub K bare_kernel E restored_args ReadAndRecover.context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition restored :=
  pf (thn cell raw_prefix (thn cell (one_l cell (mp W B (v 6))) displayed)).
Definition section_lift_raw_prefix_recovered := subst_tm ReadAndRecover.proof restored_args.
Theorem section_lift_raw_prefix_recovered_ok :
  ok_tm K bare_kernel E section_lift_raw_prefix_recovered
    (eqv (eqv (hom W B) (lhs raw_prefix) (rhs displayed)) (lift_entry 6) restored).
Proof. exact (tm_subst K bare_kernel _ _ _ restored_args_ok eq_refl _ _ ReadAndRecover.proof_ok). Qed.
Print Assumptions section_lift_raw_prefix_recovered_ok.

Local Definition usual := eqn W B (lhs displayed) (rhs displayed) extension_sections_lift_over_base.
Local Definition normalized := pf (thn cell raw_prefix (thn cell (one_l cell (mp W B (v 6))) usual)).
Local Definition raw_type := eqv (hom W B) (lhs raw_prefix) (rhs displayed).
Local Definition reversed_reading := subst_tm SectionMapProjection.inverse_comparison
  (subs [W; B; lhs displayed; rhs displayed; pf usual; pf displayed; section_lift_leg_agreement]).
Local Definition raw_choice_comparison :=
  let H := ob 0 1 in
  let edge a b i := eqn (v 0) (v 1) (v a) (v b) (v i) in
  let a := edge 2 3 6 in let b := edge 3 4 7 in
  let p := edge 4 5 8 in let q := edge 4 5 9 in
  let compose r := thn cell a (thn cell b r) in
  FibData.under cell [star; star; H; H; H; H; eq_ty a; eq_ty b; eq_ty p; eq_ty q;
    eqv (eq_ty p) (pf p) (pf q)]
    (eq_ty (compose p)) (pf (compose p)) (pf (compose q))
    [W; B; lhs raw_prefix; rhs raw_prefix; lhs displayed; rhs displayed;
     pf raw_prefix; pf (one_l cell (mp W B (v 6))); pf displayed; pf usual; reversed_reading].
Local Definition test_args :=
  subs (Row 0 7 ++ [extension_sections_lift; extension_sections_lift_over_base]).
Theorem section_lift_raw_prefix_normalized :
  { p & ok_tm K bare_kernel E p
    (eqv raw_type (lift_entry 6) (subst_tm SectionConeReconstruction.raw_w test_args)) }.
Proof.
  assert (change_choice : ok_tm K bare_kernel E raw_choice_comparison
    (eqv raw_type restored normalized)).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  exists (tr2 W B (lhs raw_prefix) (rhs displayed) (lift_entry 6) restored normalized
    section_lift_raw_prefix_recovered raw_choice_comparison).
  assert (args : ok_sub K bare_kernel E
    (sub_extend (sub_extend (subs [W; B; lhs raw_prefix; rhs displayed; lift_entry 6; restored])
      section_lift_raw_prefix_recovered) normalized) (Brep.take 8 SectionConeReconstruction.join_rule)).
  { apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity].
    apply ok_snoc; [|exact section_lift_raw_prefix_recovered_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (full : ok_sub K bare_kernel E
    (sub_extend (sub_extend (sub_extend
      (subs [W; B; lhs raw_prefix; rhs displayed; lift_entry 6; restored])
      section_lift_raw_prefix_recovered) normalized) raw_choice_comparison)
    SectionConeReconstruction.join_rule).
  { apply ok_snoc; [exact args|exact change_choice]. }
  exact (tm_subst K bare_kernel _ _ _ full eq_refl
    _ _ SectionConeReconstruction.join_proof_ok).
Qed.
Print Assumptions section_lift_raw_prefix_normalized.
