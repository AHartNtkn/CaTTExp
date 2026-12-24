(* The evaluation of a section lift agrees with the given evaluation
   and recovers its prescribed triangle over the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations
  Core.Structures Core.PointMorphisms Core.ExtensionSections Core.SectionTriangleReading.
From CaTTExp Require Core.SectionMapProjection Core.SectionConeReconstruction Core.SectionExtensionAction.
From CaTTExp Require Import Core.SectionLiftEvaluation Core.SectionTriangleReadback
  Core.SectionLiftPrefixComparison Core.SectionEvaluationTriangles.
Import ListNotations.
Module Reading := SectionTriangleReading.
Module Lift := SectionLiftEvaluation.
Module Rec := SectionConeReconstruction.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := extension_sections_signature.
Local Definition at_lift t := subst_tm t Lift.reading_args.
Local Definition d := Reading.d.
Local Definition M := v 3.
Local Definition R := v 1.
Local Definition P := SectionExtensionAction.source.
Local Definition act := mp P (at_lift (cod_ Reading.action)) (at_lift (tm Reading.action)).
Local Definition eval := mp (cod_ act) M section_evaluation.
Local Definition original := mp P M (v 7).
Local Definition new_eval := cmp act eval.
Local Definition a := eqn P M (tm original) (tm new_eval) section_lift_evaluation_cell.
Local Definition m := mp M R (v 4).
Local Definition c := eqn P R (lhs d) (rhs (assoc cell act eval m))
  (at_lift (pf Reading.section_raw_left)).
Local Definition z := eqn P R (rhs d) (tm (cmp act (mp (cod_ act) R section_evaluation_domain_projection)))
  (at_lift (pf Reading.section_raw_right)).
Local Definition original_target := eqn (cod_ act) R (tm (cmp eval m)) section_evaluation_domain_projection
  section_evaluation_over_domain.
Local Definition y := pre_ cell act original_target.
Local Definition raw := at_lift (raw_c 5 E 8).
Local Definition carried := cv P R (lhs d) (rhs d) (pf d) (rhs c) (pf c) (rhs z) (pf z).
Local Definition inv_reading_args := subs [P; R; lhs y; rhs y; raw; carried; section_lift_triangle_cell].
Local Definition inv_reading := subst_tm SectionMapProjection.inverse_comparison inv_reading_args.
Local Definition whisk_compare := WB P (cod_ act) (tm act) R
  (lhs original_target) (rhs original_target) (pf original_target).
Local Definition whisked := whiskN cell [false] P (cod_ act) (tm act) R
  [(lhs original_target, rhs original_target)] (pf original_target).
Local Definition lift_law := Lift.lift_entry 8.
Local Definition raw_to_whisked := tr2 P R (lhs y) (rhs y) carried raw whisked inv_reading lift_law.
Local Definition raw_to_standard := tr2 P R (lhs y) (rhs y) carried whisked (pf y) raw_to_whisked whisk_compare.
Local Definition readback_prefix := subs [P; R; lhs d; rhs c; rhs z; rhs d;
  pf d; pf c; pf y; pf z].
Local Definition readback_args := sub_extend readback_prefix raw_to_standard.
Local Definition readback := subst_tm section_triangle_readback readback_args.

Local Lemma readback_args_ok : ok_sub K bare_kernel E readback_args section_triangle_readback_context.
Proof.
  assert (args : ok_sub K bare_kernel E inv_reading_args SectionMapProjection.inverse_context).
  { apply ok_snoc; [|exact section_lift_triangle_cell_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (inv_ok := tm_subst K bare_kernel _ _ _ args eq_refl _ _ SectionMapProjection.inverse_comparison_ok).
  assert (join_prefix : ok_sub K bare_kernel E
    (subs [P; R; lhs y; rhs y; carried; raw]) (Brep.take 6 Rec.join_rule)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (first_args : ok_sub K bare_kernel E
    (subs [P; R; lhs y; rhs y; carried; raw; inv_reading; whisked; lift_law]) Rec.join_rule).
  { apply ok_snoc.
    2: { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc.
    2: { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc; [exact join_prefix|exact inv_ok]. }
  assert (second_args : ok_sub K bare_kernel E
    (subs [P; R; lhs y; rhs y; carried; whisked; raw_to_whisked; pf y; whisk_compare]) Rec.join_rule).
  { apply ok_snoc.
    2: { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc.
    2: { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc.
    2: { exact (tm_subst K bare_kernel _ _ _ first_args eq_refl _ _ Rec.join_proof_ok). }
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc.
  - apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - exact (tm_subst K bare_kernel _ _ _ second_args eq_refl _ _ Rec.join_proof_ok).
Qed.

Definition section_lift_displayed_triangle_comparison := readback.
Theorem section_lift_displayed_triangle_comparison_ok :
  ok_tm K bare_kernel E section_lift_displayed_triangle_comparison
    (eqv (eq_ty d) (pf d) (pf (path cell c [y; turn cell z]))).
Proof. exact (tm_subst K bare_kernel _ _ _ readback_args_ok eq_refl _ _ section_triangle_readback_ok). Qed.
Print Assumptions section_lift_displayed_triangle_comparison_ok.

Module Rebracket.
Local Definition H := ob (K := K) 0 1.
Local Definition e a b i := eqn (v 0) (v 1) (v a) (v b) (v i).
Local Definition a := e 2 3 7.
Local Definition b := e 3 4 8.
Local Definition c := e 4 5 9.
Local Definition d := e 6 5 10.
Local Definition joined := path cell (thn cell a b) [c; turn cell d].
Local Definition after := thn cell a (path cell b [c; turn cell d]).
Definition context := ctx_of [star; star; H; H; H; H; H; eq_ty a; eq_ty b; eq_ty c; eq_ty d].
Definition comparison_type := eqv (eq_ty joined) (pf joined) (pf after).
Definition comparison := coh_ cell context comparison_type (ids 11).
Lemma comparison_ok : ok_tm K bare_kernel context comparison comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Rebracket.

Local Definition pa := post_ cell a m.
Local Definition ass := assoc cell act eval m.
Local Definition rebracket_args := subs [P; R; lhs pa; rhs pa; rhs ass; rhs y; lhs z;
  pf pa; pf ass; pf y; pf z].
Local Definition rebracket := subst_tm Rebracket.comparison rebracket_args.
Local Lemma rebracket_ok : ok_tm K bare_kernel E rebracket
  (eqv (eq_ty d) (pf (path cell c [y; turn cell z]))
    (pf (thn cell pa (path cell ass [y; turn cell z])))).
Proof.
  assert (args : ok_sub K bare_kernel E rebracket_args Rebracket.context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ Rebracket.comparison_ok).
Qed.

Local Definition normalized_eval :=
  mp P M (subst_tm Rec.section_action_evaluation Lift.test_args).
Local Definition normalized_triangle :=
  eqn P R (tm (cmp normalized_eval m)) (rhs d)
    (subst_tm Rec.section_action_triangle Lift.test_args).
Local Definition prefix_path := projT1 section_lift_prefix_comparison.
Local Definition prefix_triangle := projT1 (projT2 section_lift_prefix_comparison).
Local Definition change_evaluation :=
  eqn P M (tm new_eval) (tm normalized_eval) prefix_path.
Local Definition raw_triangle := path cell ass [y; turn cell z].
Local Definition use_displayed := tr2 P R (lhs d) (rhs d) (pf d)
  (pf (path cell c [y; turn cell z])) (pf (thn cell pa raw_triangle)) readback rebracket.
Local Definition evaluated := thn cell a change_evaluation.
Definition section_lift_evaluation_round_trip := pf evaluated.
Local Definition round_trip_args := subs [P; M; R; tm m; tm original; tm new_eval; tm normalized_eval;
  pf a; prefix_path; rhs d; pf d; pf raw_triangle; pf normalized_triangle; use_displayed; prefix_triangle].

Local Lemma round_trip_args_ok : ok_sub K bare_kernel E round_trip_args section_evaluation_triangles_context.
Proof.
  assert (readback_proof := section_lift_displayed_triangle_comparison_ok).
  assert (prefix_args : ok_sub K bare_kernel E
    (subs [P; M; R; tm m; tm original; tm new_eval; tm normalized_eval; pf a])
    (Brep.take 8 section_evaluation_triangles_context)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (join_args : ok_sub K bare_kernel E (subs [P; R; lhs d; rhs d; pf d;
    pf (path cell c [y; turn cell z]); readback; pf (thn cell pa raw_triangle); rebracket]) Rec.join_rule).
  { apply ok_snoc; [|exact rebracket_ok].
    apply ok_snoc.
    2: { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
    apply ok_snoc; [|exact readback_proof].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (snd (projT2 (projT2 section_lift_prefix_comparison)))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ join_args eq_refl _ _ Rec.join_proof_ok)].
  do 4 (apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity]).
  apply ok_snoc; [exact prefix_args|exact (fst (projT2 (projT2 section_lift_prefix_comparison)))].
Qed.

Definition section_lift_evaluation_over_family := subst_tm section_evaluation_triangles round_trip_args.
Theorem section_lift_evaluation_over_family_ok :
  ok_tm K bare_kernel E section_lift_evaluation_over_family
    (eqv (eq_ty d) (pf d) (pf (thn cell (post_ cell evaluated m) normalized_triangle))).
Proof. exact (tm_subst K bare_kernel _ _ _ round_trip_args_ok eq_refl _ _ section_evaluation_triangles_ok). Qed.
Print Assumptions section_lift_evaluation_over_family_ok.

Local Definition map_join_context :=
  let H := ob (K := K) 0 1 in
  ctx_of [star; star; H; H; H; eqv H (v 2) (v 3); eqv H (v 3) (v 4)].
Local Definition map_join :=
  pf (thn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 5))
    (eqn (v 0) (v 1) (v 3) (v 4) (v 6))).
Local Lemma map_join_ok : ok_tm K bare_kernel map_join_context map_join (eqv (ob 0 1) (v 2) (v 4)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem section_lift_evaluation_round_trip_ok :
  ok_tm K bare_kernel E section_lift_evaluation_round_trip
    (eqv (hom P M) (tm original) (tm normalized_eval)).
Proof.
  assert (args : ok_sub K bare_kernel E
    (subs [P; M; tm original; tm new_eval; tm normalized_eval; pf a; prefix_path]) map_join_context).
  { apply ok_snoc; [|exact (fst (projT2 (projT2 section_lift_prefix_comparison)))].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ map_join_ok).
Qed.
Print Assumptions section_lift_evaluation_round_trip_ok.
