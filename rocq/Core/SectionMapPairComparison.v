(* Evaluate a comparison of section maps with an explicitly chosen
   compatible triangle for the second map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.CellsTyped Core.FibData Core.Subst Core.Equations Core.PointMorphisms
  Core.ExtensionSections Core.SectionConeReconstruction.
From CaTTExp Require Import Core.SectionMapPathEvaluation Core.SectionTestTriangleChange
  Core.SectionEvaluationComparisonOrientation.
From CaTTExp Require Core.SectionEvaluationComparisonCompose.
Import ListNotations.
Module Path := SectionMapPathEvaluation.
Module Compose := SectionEvaluationComparisonCompose.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Local Definition W := v 5.
Local Definition M := v 3.
Local Definition R := v 1.
Local Definition P := Path.P.
Local Definition m := Path.m.
Local Definition a0 := Path.path_at (v 9) (v 10).
Local Definition induced := Path.transported a0.
Local Definition chosen := eqn W (v 0) (lhs induced) (rhs induced) (v 11).
Definition section_map_pair_comparison_context :=
  extend (extend section_map_path_evaluation_context (eq_ty chosen))
    (eqv (eq_ty chosen) (pf induced) (pf chosen)).
Local Abbreviation G := section_map_pair_comparison_context.
Local Definition f := Path.start.
Local Definition g := Path.evaluation a0.
Local Definition test2 := subs (Row 0 7 ++ [v 9; v 11]).
Local Definition h := mp P M (subst_tm section_action_evaluation test2).
Local Definition a := eqn P M (tm f) (tm g) section_map_path_evaluation.
Local Definition d := Path.d.
Local Definition e := Path.d' a0.
Local Definition k := eqn P R (tm (cmp h m)) (rhs d) (subst_tm section_action_triangle test2).
Local Definition change_args := subs (Row 0 7 ++ [v 9; pf induced; v 11; v 12]).
Local Definition b := eqn P M (tm g) (tm h)
  (subst_tm section_test_triangle_evaluation_change change_args).
Local Definition path_over := section_map_path_evaluation_over.
Local Definition change_over := subst_tm section_test_triangle_evaluation_change_over change_args.
Local Definition orient_args path first second law :=
  subs [P; R; lhs first; lhs second; rhs first; pf (post_ cell path m); pf first; pf second; law].
Local Definition first_over := subst_tm section_evaluation_forward_law (orient_args a d e path_over).
Local Definition second_over := subst_tm section_evaluation_forward_law (orient_args b e k change_over).
Local Definition join_args := subs [P; M; R; tm m; tm f; tm g; tm h; pf a; pf b;
  rhs d; pf d; pf e; pf k; first_over; second_over].
Definition section_map_pair_evaluation := pf (thn cell a b).
Definition section_map_pair_evaluation_over := subst_tm Compose.section_evaluation_comparison_compose join_args.

Local Lemma change_args_ok : ok_sub K bare_kernel G change_args section_test_triangle_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma path_in_context t A :
  ok_tm K bare_kernel section_map_path_evaluation_context t A -> ok_tm K bare_kernel G t A.
Proof.
  assert (formed : ok_ctx K bare_kernel section_map_path_evaluation_context).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  intros typed. apply wk_tm.
  - apply ok_extend; [exact formed|].
    apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
  - apply wk_tm; [exact formed|exact typed].
Qed.

Local Lemma first_args_ok : ok_sub K bare_kernel G
  (orient_args a d e path_over) section_evaluation_forward_law_context.
Proof.
  apply ok_snoc; [|exact (path_in_context _ _ section_map_path_evaluation_over_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma second_args_ok : ok_sub K bare_kernel G
  (orient_args b e k change_over) section_evaluation_forward_law_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ change_args_ok eq_refl _ _
    (snd section_test_triangle_evaluation_change_ok))].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma join_args_ok : ok_sub K bare_kernel G join_args Compose.section_evaluation_comparison_compose_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ section_evaluation_forward_law_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ section_evaluation_forward_law_ok)].
  do 4 (apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity]).
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ change_args_ok eq_refl _ _
    (fst section_test_triangle_evaluation_change_ok))].
  apply ok_snoc; [|exact (path_in_context _ _ section_map_path_evaluation_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Theorem section_map_pair_evaluation_over_ok :
  ok_tm K bare_kernel G section_map_pair_evaluation_over
    (eqv (eq_ty d) (pf d) (pf (thn cell (post_ cell (thn cell a b) m) k))).
Proof. exact (tm_subst K bare_kernel _ _ _ join_args_ok eq_refl _ _ Compose.section_evaluation_comparison_compose_ok). Qed.

Theorem section_map_pair_evaluation_ok :
  ok_tm K bare_kernel G section_map_pair_evaluation (eqv (hom P M) (tm f) (tm h)).
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_map_pair_evaluation_ok.
Print Assumptions section_map_pair_evaluation_over_ok.
