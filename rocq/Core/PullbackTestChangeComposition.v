(* Compose two changes of the test in an ordinary pullback. The
   composite is identified with the lift of the twice-changed cone. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops Core.CommaPullbackInverse.
From CaTTExp Require Import Core.PullbackTestConeChange Core.PullbackTestChangeMap Core.PullbackLiftSolved.
Import ListNotations.
Module Inverse := CommaPullbackInverse.
Module Test := PullbackTestChangeMap.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation R := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation W := (v 3).
Local Abbreviation V := (v 5).
Local Abbreviation U := (v 9).
Local Abbreviation u := Test.u.
Local Abbreviation w := Test.w.
Local Abbreviation t := Test.t.
Local Abbreviation g := Test.g.
Local Abbreviation label := Test.label.
Local Abbreviation P := Test.P.
Local Abbreviation Q := Test.Q.
Local Abbreviation l := Test.l.
Local Abbreviation r := Test.r.
Local Abbreviation l' := Test.l'.
Local Abbreviation r' := Test.r'.
Local Definition w'' := mp U S0 (v 10).
Local Definition b := mp V U (v 11).
Local Definition label' := eqn V S0 (tm t) (tm (cmp b w'')) (v 12).
Definition pullback_test_composition_context :=
  extend (extend (extend (extend pullback_test_change_context star) (ob 9 1)) (ob 5 9)) (eq_ty label').
Local Abbreviation G := pullback_test_composition_context.
Local Definition F := pull st R S0 (tm u) U (tm w'').
Local Definition first := mp P Q pullback_test_change.
Local Definition second_args :=
  subs [R; S0; tm u; V; tm t; U; tm w''; tm b; pf label'].
Local Definition second := mp Q F (subst_tm pullback_test_change second_args).
Local Definition initial_cone := Test.changed.
Local Definition intermediate_cell := eqn Q S0 (tm (cmp l' u)) (tm (cmp r' t))
  (p_cell st R S0 (tm u) V (tm t)).
Local Definition mid_span := [R; S0; tm u; V; tm t].
Local Definition mid_cone := [P; tm l; tm (cmp r g); pf initial_cone].
Local Definition left := lk 5 PullLifts.PS mid_span mid_cone 6 R.
Local Definition right := lk 5 PullLifts.PS mid_span mid_cone 7 V.
Local Definition right_twice := pullback_test_changed_comparison first r' b right.
Local Definition initial_args := subs (mid_span ++ mid_cone).
Local Lemma initial_args_ok : ok_sub K bare_kernel G initial_args PullLifts.PS.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
    (check_premises_sound K bare_kernel 70)). vm_compute. reflexivity.
Qed.

Local Definition further_source := pullback_test_changed_cone (cmp r g) b w'' initial_cone label'.
Local Definition further_target := pullback_test_changed_cone r' b w'' intermediate_cell label'.
Local Definition compatibility_args :=
  subs [P; Q; R; V; U; S0; tm first; tm u; tm t; tm w''; tm b;
    tm l; tm (cmp r g); tm l'; tm r'; pf left; pf right; pf label'; pf intermediate_cell; pf initial_cone].
Local Lemma compatibility_args_ok :
  ok_sub K bare_kernel G compatibility_args (Brep.take 20 pullback_test_cone_change_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition solve_args :=
  sub_extend compatibility_args (subst_tm pullback_lift_solved initial_args).
Local Lemma solve_args_ok :
  ok_sub K bare_kernel G solve_args pullback_test_cone_change_context.
Proof.
  apply ok_snoc; [exact compatibility_args_ok|].
  exact (tm_subst K bare_kernel _ _ _ initial_args_ok eq_refl _ _ pullback_lift_solved_ok).
Qed.

Local Definition fusion_prefix :=
  subs [R; S0; tm u; U; tm w''; P; tm l; tm (cmp (cmp r g) b); pf further_source;
    Q; tm l'; tm (cmp r' b); pf further_target; tm first; pf left; pf right_twice].
Local Lemma fusion_prefix_ok :
  ok_sub K bare_kernel G fusion_prefix (Brep.take 16 Inverse.fusion_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Definition fusion_args :=
  sub_extend fusion_prefix (subst_tm pullback_test_cone_change solve_args).
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args Inverse.fusion_context.
Proof.
  apply ok_snoc; [exact fusion_prefix_ok|].
  exact (tm_subst K bare_kernel _ _ _ solve_args_ok eq_refl _ _ pullback_test_cone_change_ok).
Qed.

Definition pullback_test_change_twice :=
  pair_ st R S0 (tm u) U (tm w'') P (tm l) (tm (cmp (cmp r g) b)) (pf further_source).
Definition pullback_test_change_composition :=
  subst_tm PullLiftLoops.PFs fusion_args.
Theorem pullback_test_change_composition_ok :
  ok_tm K bare_kernel G pullback_test_change_composition
    (eqv (hom P F) (tm (cmp first second)) pullback_test_change_twice).
Proof.
  exact (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ Inverse.fusion_rule_ok).
Qed.
Print Assumptions pullback_test_change_composition_ok.
