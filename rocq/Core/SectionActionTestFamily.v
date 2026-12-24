(* The comparison for a supplied test triangle has the specified
   projection to the fixed family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.ProjectedPathJoin.
From CaTTExp Require Import Core.SectionActionFromTestTriangle Core.SectionActionOnPullbacksFamily Core.PullbackTestFamilyReadings Core.SectionActionPullbackCone.
From CaTTExp Require Core.SectionActionOnPullbacks Core.SectionActionPullbackComparison Core.SectionExtensionActionArrow Core.PullbackTestTriangleChange.
Import ListNotations.
Module Chosen := SectionActionFromTestTriangle.
Module Action := SectionActionOnPullbacks.
Module Family := SectionActionOnPullbacksFamily.
Module Span := SectionExtensionActionArrow.
Module Change := PullbackTestTriangleChange.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_action_from_triangle_context.
Local Abbreviation P := Chosen.P.
Local Abbreviation Q := Chosen.Q.
Local Abbreviation R := (v 1).
Local Definition p := mp Q R (p_up st R (v 0) (v 2) (v 7) (v 8)).
Local Definition alpha c :=
  eqn P Q Chosen.determined Chosen.raw
    (subst_tm (section_action_on_pullbacks_path c) Chosen.action_args).
Local Definition beta :=
  eqn P Q Chosen.raw Chosen.supplied
    (subst_tm Change.pullback_test_triangle_change Chosen.map_args).
Local Definition front :=
  eqn P R (subst_tm (lhs Family.displayed) Chosen.action_args)
    (tm Action.l)
    (subst_tm (pf (path cell (assoc cell (cmp Action.q Span.h) Action.i Family.p)
      [pre_ cell (cmp Action.q Span.h) (turn cell Family.i_left);
        assoc cell Action.q Span.h Span.l'; pre_ cell Action.q (turn cell Span.left);
        turn cell Action.old_left])) Chosen.action_args).
Local Definition overlap :=
  eqn P R (tm Action.l) (comp P Q Chosen.raw R (tm p))
    (subst_tm pullback_test_family_displayed Chosen.map_args).
Local Definition back :=
  eqn P R (tm Action.l) (comp P Q Chosen.supplied R (tm p))
    (subst_tm (pf PullbackTestFamilyReadings.second) Chosen.map_args).
Local Definition base :=
  subs [P; Q; R; tm p; Chosen.determined; Chosen.raw; Chosen.supplied].
Local Lemma base_ok : ok_sub K bare_kernel G base (Brep.take 7 projected_path_join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.

Definition section_action_test_path c := pf (thn cell (alpha c) beta).
Theorem section_action_test_path_ok c :
  ok_tm K bare_kernel section_action_groupoid_context c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_test_path c) section_action_from_triangle_type.
Proof.
  intro dc.
  assert (wf : ok_ctx K bare_kernel G).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
      (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
  exact (good_thn G wf (alpha c) beta
    (tm_subst K bare_kernel _ _ _ Chosen.action_args_ok eq_refl _ _ (section_action_on_pullbacks_path_ok c dc))
    (tm_subst K bare_kernel _ _ _ Chosen.map_args_ok eq_refl _ _ Change.pullback_test_triangle_change_ok)
    eq_refl eq_refl eq_refl).
Qed.
Local Definition family_projection_prefix c :=
  sub_extend (sub_extend base (pf (alpha c))) (pf beta).
Local Definition family_projection_args c :=
  sub_extend (sub_extend (sub_extend (sub_extend (family_projection_prefix c) (tm Action.l))
    (pf front)) (pf overlap)) (pf back).
Local Lemma family_projection_args_ok c :
  ok_tm K bare_kernel section_action_groupoid_context c section_action_pullback_cone_type ->
  ok_sub K bare_kernel G (family_projection_args c) (Brep.take 13 projected_path_join_context).
Proof.
  intro dc.
  do 4 (apply ok_snoc; [|apply (infer_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)); vm_compute; reflexivity]).
  apply ok_snoc.
  2: { exact (tm_subst K bare_kernel _ _ _ Chosen.map_args_ok eq_refl _ _ Change.pullback_test_triangle_change_ok). }
  apply ok_snoc; [exact base_ok|].
  exact (tm_subst K bare_kernel _ _ _ Chosen.action_args_ok eq_refl _ _ (section_action_on_pullbacks_path_ok c dc)).
Qed.

Local Definition project_args c :=
  sub_extend (sub_extend (family_projection_args c)
    (subst_tm (section_action_on_pullbacks_family c) Chosen.action_args))
    (subst_tm pullback_test_triangle_change_family_displayed Chosen.map_args).
Definition section_action_test_family c := subst_tm projected_path_join (project_args c).
Definition section_action_test_family_type c :=
  let projected := post_ cell (thn cell (alpha c) beta) p in
  eqv (eq_ty projected) (pf projected) (pf (thn cell front back)).
Theorem section_action_test_family_ok c :
  ok_tm K bare_kernel section_action_groupoid_context c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_test_family c) (section_action_test_family_type c).
Proof.
  intro dc.
  assert (args : ok_sub K bare_kernel G (project_args c) projected_path_join_context).
  { apply ok_snoc.
    2: { exact (tm_subst K bare_kernel _ _ _ Chosen.map_args_ok eq_refl _ _
         pullback_test_triangle_change_family_displayed_ok). }
    apply ok_snoc; [exact (family_projection_args_ok c dc)|].
    exact (tm_subst K bare_kernel _ _ _ Chosen.action_args_ok eq_refl _ _ (section_action_on_pullbacks_family_ok c dc)). }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok).
Qed.
Print Assumptions section_action_test_path_ok.
Print Assumptions section_action_test_family_ok.
