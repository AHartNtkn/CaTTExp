(* Compute the family projection of the path that composes two test
   changes. The intermediate lift cancels with its indicated leg cell. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.Equations Core.PointMorphisms
  Core.ProjectedPathJoin.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops Core.CommaPullbackInverse.
From CaTTExp Require Import Core.PullbackConeFamilyProjection Core.PullbackTestCompositionPath.
From CaTTExp Require Core.PullbackTestChangeComposition Core.PullbackTestChangeMap.
Import ListNotations.
Module Inverse := CommaPullbackInverse.
Module Path := PullbackTestCompositionPath.
Module Test := PullbackTestChangeMap.
Module Comp := PullbackTestChangeComposition.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := Comp.pullback_test_composition_context.
Local Abbreviation P := Test.P.
Local Abbreviation Q := Test.Q.
Local Abbreviation F := Comp.F.
Local Abbreviation R := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation U := (v 9).
Local Definition p := mp F R (p_up st R S0 (tm Test.u) U (tm Comp.w'')).
Local Definition span := [R; S0; tm Test.u; U; tm Comp.w''].
Local Definition twice_cone := [P; tm Test.l; tm (cmp (cmp Test.r Test.g) Comp.b); pf Comp.further_source].
Local Definition middle_cone := [Q; tm Test.l'; tm (cmp Test.r' Comp.b); pf Comp.further_target].
Local Definition direct_cone := [P; tm Test.l; tm (cmp Test.r Path.map); pf Path.direct].
Local Definition betat := lk 5 PullLifts.PS span twice_cone 6 R.
Local Definition betam := lk 5 PullLifts.PS span middle_cone 6 R.
Local Definition betad := lk 5 PullLifts.PS span direct_cone 6 R.
Local Definition front :=
  path cell (assoc cell Comp.first Comp.second p)
    [pre_ cell Comp.first (turn cell betam); turn cell Comp.left].
Local Definition back := thn cell Path.left betad.
Local Definition generic_solved := sub_extend (ids 16) PullLiftLoops.FKK.
Local Lemma generic_solved_ok :
  ok_sub K bare_kernel Inverse.fusion_context generic_solved (ctx_of PullLifts.Mg).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Definition fuse_projection :=
  subst_tm (subst_tm PullLifts.PAt generic_solved) Comp.fusion_args.
Local Definition projected_fuse := post_ cell Path.fuse p.
Local Lemma fuse_projection_ok :
  ok_tm K bare_kernel G fuse_projection
    (eqv (eq_ty projected_fuse) (pf projected_fuse) (pf (thn cell front betat))).
Proof.
  exact (tm_subst K bare_kernel _ _ _ Comp.fusion_args_ok eq_refl _ _
    (tm_subst K bare_kernel _ _ _ generic_solved_ok eq_refl _ _ (fst PullLifts.pull_fuse_at))).
Qed.
Local Definition compare_projection :=
  subst_tm compatible_pullback_cones_at_family Path.solved.
Local Definition projected_compare := post_ cell Path.compare p.
Local Definition displayed := path cell (turn cell betat) [Path.left; betad].
Local Lemma compare_projection_ok :
  ok_tm K bare_kernel G compare_projection (eqv (eq_ty projected_compare) (pf projected_compare) (pf displayed)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ Path.solved_ok eq_refl _ _ compatible_pullback_cones_at_family_ok).
Qed.
Local Definition reassociate :=
  let H := ob 0 1 in
  let a := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let b := eqn (v 0) (v 1) (v 3) (v 4) (v 6) in
  let c := eqn (v 0) (v 1) (v 4) (v 7) (v 8) in
  FibData.under cell [star; star; H; H; H; eq_ty a; eq_ty b; H; eq_ty c]
    (eq_ty (thn cell a (thn cell b c))) (pf (path cell a [b; c])) (pf (thn cell a (thn cell b c)))
    [P; R; rhs betat; lhs betat; rhs Path.left; pf (turn cell betat); pf Path.left; rhs betad; pf betad].
Local Lemma reassociate_ok :
  ok_tm K bare_kernel G reassociate (eqv (eq_ty displayed) (pf displayed) (pf (thn cell (turn cell betat) back))).
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Lemma context_ok : ok_ctx K bare_kernel G.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma compared_endpoints T a b : ok_ty K bare_kernel G (eqv T a b) ->
  (ok_tm K bare_kernel G a T * ok_tm K bare_kernel G b T)%type.
Proof. inversion 1; subst; auto. Qed.

Local Definition regroup_context :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)].
Local Definition regroup_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6).
Local Definition regroup := coh_ cell regroup_context regroup_type (ids 9).
Local Lemma regroup_ok : ok_tm K bare_kernel regroup_context regroup regroup_type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Definition regroup_args :=
  subs [P; R; lhs displayed; rhs displayed; pf projected_compare; pf displayed;
    pf (thn cell (turn cell betat) back); compare_projection; reassociate].
Local Lemma back_comparison_ok :
  ok_tm K bare_kernel G (subst_tm regroup regroup_args)
    (eqv (eq_ty displayed) (pf projected_compare) (pf (thn cell (turn cell betat) back))).
Proof.
  pose proof (typed_type K bare_kernel G _ _ context_ok compare_projection_ok) as typed.
  destruct (compared_endpoints _ _ _ typed) as [dleft dright].
  assert (args : ok_sub K bare_kernel G regroup_args regroup_context).
  { apply ok_snoc; [|exact reassociate_ok]. apply ok_snoc; [|exact compare_projection_ok].
    apply ok_snoc.
    2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 75)
           (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
    apply ok_snoc; [|exact dright]. apply ok_snoc; [|exact dleft].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
      (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ regroup_ok).
Qed.

Local Definition projection_prefix :=
  subs [P; F; R; tm p; lhs Path.fuse; rhs Path.fuse; rhs Path.compare; pf Path.fuse; pf Path.compare;
    rhs front; pf front; pf betat; pf back].
Local Lemma projection_prefix_ok :
  ok_sub K bare_kernel G projection_prefix (Brep.take 13 projected_path_join_context).
Proof.
  do 4 (apply ok_snoc; [|apply (infer_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)); vm_compute; reflexivity]).
  apply ok_snoc; [|exact (fst (PullbackCones.compatible_pullback_cones_at _ _ Path.solved_ok))].
  apply ok_snoc; [|exact Comp.pullback_test_change_composition_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition projection_args :=
  sub_extend (sub_extend projection_prefix fuse_projection) (subst_tm regroup regroup_args).
Definition pullback_test_composite_family_type :=
  eqv (eq_ty (post_ cell (thn cell Path.fuse Path.compare) p))
    (pf (post_ cell (thn cell Path.fuse Path.compare) p)) (pf (thn cell front back)).
Definition pullback_test_composite_family := subst_tm projected_path_join projection_args.
Theorem pullback_test_composite_family_ok :
  ok_tm K bare_kernel G pullback_test_composite_family pullback_test_composite_family_type.
Proof.
  assert (args : ok_sub K bare_kernel G projection_args projected_path_join_context).
  { apply ok_snoc; [|exact back_comparison_ok].
    apply ok_snoc; [exact projection_prefix_ok|exact fuse_projection_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok).
Qed.
Print Assumptions pullback_test_composite_family_ok.
