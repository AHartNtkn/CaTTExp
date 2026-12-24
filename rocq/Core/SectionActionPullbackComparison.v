(* Convert the determined section action to a pullback lift, retaining
   the prescribed family and test projection paths. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.GroupoidPullback Core.PullLifts Core.PullLiftLoops Core.PullbackFusion.
From CaTTExp Require Import Core.SectionActionPullbackCone.
From CaTTExp Require Core.SectionExtensionActionArrow.
Import ListNotations.
Module Action := SectionExtensionActionArrow.
Module Cone := SectionActionPullbackCone.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation C := Action.C.
Local Abbreviation C' := Action.C'.
Local Abbreviation R := Action.R.
Local Abbreviation V := Action.W'.
Local Abbreviation S0 := Action.S0.
Local Abbreviation u := Action.u.
Local Abbreviation w' := Action.w'.
Local Abbreviation h := Action.h.
Local Abbreviation G := section_action_groupoid_context.
Local Definition P := pull st R S0 (tm u) V (tm w').
Local Definition span := [R; S0; tm u; V; tm w'].
Local Definition source := [C; tm Action.l; tm (cmp Action.r Action.g); section_action_pullback_cone].
Local Definition target := [C'; tm Action.l'; tm Action.r'; Cone.target].
Local Definition i := mp C' P (subst_tm GroupoidPullback.comma_to_pullback (subs (span ++ [v 11; v 12]))).
Definition section_action_pullback_lift :=
  pair_ st R S0 (tm u) V (tm w') C (tm Action.l) (tm (cmp Action.r Action.g))
    section_action_pullback_cone.
Definition section_action_pullback_comparison_type :=
  eqv (hom C P) (tm (cmp h i)) section_action_pullback_lift.
Local Lemma fusion_prefix_ok :
  ok_sub K bare_kernel G Cone.fusion_prefix (Brep.take 16 PullbackFusion.fusion_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.

Definition section_action_pullback_comparison c :=
  subst_tm PullLiftLoops.PFs (sub_extend Cone.fusion_prefix c).
Local Lemma fusion_args_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_sub K bare_kernel G (sub_extend Cone.fusion_prefix c) PullbackFusion.fusion_context.
Proof. intro dc. apply ok_snoc; [exact fusion_prefix_ok|exact dc]. Qed.
Theorem section_action_pullback_comparison_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_pullback_comparison c) section_action_pullback_comparison_type.
Proof. intro dc. exact (tm_subst K bare_kernel _ _ _ (fusion_args_ok c dc) eq_refl _ _ PullbackFusion.fusion_ok). Qed.

Local Definition leg_index (test : bool) := if test then 7 else 6.
Local Definition leg_object (test : bool) := if test then V else R.
Local Definition leg_projection (test : bool) :=
  let projection := if test then p_down else p_up in
  mp P (leg_object test) (projection st R S0 (tm u) V (tm w')).
Local Definition beta test := lk 5 PullLifts.PS span target (leg_index test) (leg_object test).
Local Definition beta' test := lk 5 PullLifts.PS span source (leg_index test) (leg_object test).
Local Definition boundary (test : bool) :=
  path cell (assoc cell h i (leg_projection test))
    [pre_ cell h (turn cell (beta test)); turn cell (if test then Action.right else Action.left); beta' test].
Definition section_action_pullback_projection_type test c :=
  let q := eqn C P (tm (cmp h i)) section_action_pullback_lift (section_action_pullback_comparison c) in
  eqv (eq_ty (boundary test)) (pf (post_ cell q (leg_projection test))) (pf (boundary test)).
Definition section_action_pullback_projection test c :=
  subst_tm (PullbackFusion.fusion_projection test) (sub_extend Cone.fusion_prefix c).
Theorem section_action_pullback_projection_ok test c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_pullback_projection test c) (section_action_pullback_projection_type test c).
Proof.
  intro dc. pose proof (fusion_args_ok c dc) as args.
  destruct test;
    exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (PullbackFusion.fusion_projection_ok _)).
Qed.
Print Assumptions section_action_pullback_comparison_ok.
Print Assumptions section_action_pullback_projection_ok.
