(* Convert the determined section action to a pullback lift, retaining
   the prescribed family and test projection paths. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.GroupoidPullback Core.PullLifts Core.PullLiftLoops Core.CommaPullbackInverse.
From CaTTExp Require Import Core.SectionActionPullbackCone.
From CaTTExp Require Core.SectionExtensionActionArrow.
Import ListNotations.
Module Action := SectionExtensionActionArrow.
Module Cone := SectionActionPullbackCone.
Module Inverse := CommaPullbackInverse.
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
  ok_sub K bare_kernel G Cone.fusion_prefix (Brep.take 16 Inverse.fusion_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.

Definition section_action_pullback_comparison c :=
  subst_tm PullLiftLoops.PFs (sub_extend Cone.fusion_prefix c).
Local Lemma fusion_args_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_sub K bare_kernel G (sub_extend Cone.fusion_prefix c) Inverse.fusion_context.
Proof. intro dc. apply ok_snoc; [exact fusion_prefix_ok|exact dc]. Qed.
Theorem section_action_pullback_comparison_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_pullback_comparison c) section_action_pullback_comparison_type.
Proof. intro dc. exact (tm_subst K bare_kernel _ _ _ (fusion_args_ok c dc) eq_refl _ _ Inverse.fusion_rule_ok). Qed.

Section Project.
Variable test : bool.
Local Definition index := if test then 7 else 6.
Local Definition X := if test then V else R.
Local Definition p := mp P X (if test then p_down st R S0 (tm u) V (tm w') else p_up st R S0 (tm u) V (tm w')).
Local Definition beta := lk 5 PullLifts.PS span target index X.
Local Definition beta' := lk 5 PullLifts.PS span source index X.
Local Definition boundary :=
  path cell (assoc cell h i p)
    [pre_ cell h (turn cell beta); turn cell (if test then Action.right else Action.left); beta'].
Definition section_action_pullback_projection_type c :=
  let q := eqn C P (tm (cmp h i)) section_action_pullback_lift (section_action_pullback_comparison c) in
  eqv (eq_ty boundary) (pf (post_ cell q p)) (pf boundary).
Local Definition solved := sub_extend (ids 16) PullLiftLoops.FKK.
Local Lemma solved_ok : ok_sub K bare_kernel Inverse.fusion_context solved (ctx_of PullLifts.Mg).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Definition projected :=
  subst_tm (if test then PullLifts.PAd else PullLifts.PAt) solved.
Definition section_action_pullback_projection c :=
  subst_tm projected (sub_extend Cone.fusion_prefix c).
Theorem section_action_pullback_projection_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_pullback_projection c) (section_action_pullback_projection_type c).
Proof.
  intro dc. pose proof (fusion_args_ok c dc) as args.
  cbv delta [section_action_pullback_projection section_action_pullback_projection_type projected
    boundary beta beta' p X index].
  destruct test.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _
      (tm_subst K bare_kernel _ _ _ solved_ok eq_refl _ _ (snd PullLifts.pull_fuse_at))).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _
      (tm_subst K bare_kernel _ _ _ solved_ok eq_refl _ _ (fst PullLifts.pull_fuse_at))).
Qed.
End Project.
Print Assumptions section_action_pullback_comparison_ok.
Print Assumptions section_action_pullback_projection_ok.
