(* The usual and displayed family leg of a change of test agree.
   The change-of-triangle path can be read with either choice. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.Subst Core.PointMorphisms.
From CaTTExp Require Core.ConeLegReadings Core.PullLifts.
From CaTTExp Require Import Core.PullbackTestChangeMap Core.PullbackTestTriangleChange.
Import ListNotations.
Module Test := PullbackTestChangeMap.
Module Change := PullbackTestTriangleChange.
Module Read := ConeLegReadings.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation R := (v 0).
Local Abbreviation P := Test.P.
Local Abbreviation Q := Test.Q.
Local Definition span := [R; v 1; tm Test.u; v 5; tm Test.t].
Local Definition cone := [P; tm Test.l; tm (cmp Test.r Test.g); pf Test.changed].
Definition pullback_test_family_displayed := pf (lk 5 PullLifts.PS span cone 6 R).
Definition pullback_test_family_agreement :=
  subst_tm (Read.cone_lift_leg_agreement false false) (subs (span ++ cone)).
Local Definition triangle := eqv (hom P R) (tm Test.l) (tm (cmp Test.h Test.l')).
Theorem pullback_test_family_agreement_ok :
  ok_tm K bare_kernel pullback_test_change_context pullback_test_family_agreement
    (eqv triangle pullback_test_change_family pullback_test_family_displayed).
Proof.
  assert (args : ok_sub K bare_kernel pullback_test_change_context
    (subs (span ++ cone)) (Read.cone_signature false)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (Read.cone_lift_leg_agreement_ok false false)).
Qed.

Local Definition first := eqn P R (tm Test.l) (tm (cmp Test.h Test.l')) pullback_test_family_displayed.
Local Definition revised := Change.args (v 9).
Local Definition second := eqn P R (tm Test.l) (tm (cmp (Change.updated (v 9)) Test.l'))
  (subst_tm pullback_test_family_displayed revised).
Local Definition ordinary := thn cell (turn cell Change.first) (Change.second (v 9)).
Local Definition displayed := thn cell (turn cell first) second.
Local Definition projected := post_ cell (Change.j_path (v 9) (v 10)) Test.l'.
Local Abbreviation G := pullback_test_triangle_change_context.

Local Definition reading_context : Ctx K :=
  let H := ob 0 1 in let a := eqv H (v 2) (v 3) in let b := eqv H (v 2) (v 4) in
  let f := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let g := eqn (v 0) (v 1) (v 2) (v 4) (v 7) in
  let c := eqv H (v 3) (v 4) in
  ctx_of [star; star; H; H; H; a; a; b; b; eqv a (v 5) (v 6); eqv b (v 7) (v 8);
    c; eqv c (v 11) (pf (thn cell (turn cell f) g))].
Local Definition reading_type :=
  let a := eqn (v 0) (v 1) (v 2) (v 3) (v 6) in
  let b := eqn (v 0) (v 1) (v 2) (v 4) (v 8) in
  eqv (eq_ty (thn cell (turn cell a) b)) (v 11) (pf (thn cell (turn cell a) b)).
Local Definition reading := coh_ cell reading_context reading_type (ids 13).
Local Lemma reading_ok : ok_tm K bare_kernel reading_context reading reading_type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Definition args_prefix :=
  subs [P; R; tm Test.l; lhs projected; rhs projected; pf Change.first; pf first;
    pf (Change.second (v 9)); pf second; pullback_test_family_agreement;
    subst_tm pullback_test_family_agreement revised].
Local Lemma args_prefix_ok : ok_sub K bare_kernel G args_prefix (Brep.take 11 reading_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma context_ok : ok_ctx K bare_kernel G.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma compared_endpoints T a b : ok_ty K bare_kernel G (eqv T a b) ->
  (ok_tm K bare_kernel G a T * ok_tm K bare_kernel G b T)%type.
Proof. inversion 1; subst; auto. Qed.
Local Definition args := sub_extend (sub_extend args_prefix (pf projected)) pullback_test_triangle_change_family.
Definition pullback_test_triangle_change_family_displayed := subst_tm reading args.
Definition pullback_test_triangle_change_family_displayed_type :=
  eqv (eq_ty displayed) (pf projected) (pf displayed).
Theorem pullback_test_triangle_change_family_displayed_ok :
  ok_tm K bare_kernel G pullback_test_triangle_change_family_displayed
    pullback_test_triangle_change_family_displayed_type.
Proof.
  assert (typed : ok_sub K bare_kernel G args reading_context).
  { apply ok_snoc; [|exact pullback_test_triangle_change_family_ok].
    apply ok_snoc; [exact args_prefix_ok|].
    exact (fst (compared_endpoints _ _ _
      (typed_type K bare_kernel G _ _ context_ok pullback_test_triangle_change_family_ok))). }
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ reading_ok).
Qed.

Print Assumptions pullback_test_family_agreement_ok.
Print Assumptions pullback_test_triangle_change_family_displayed_ok.
