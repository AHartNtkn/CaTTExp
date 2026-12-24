(* A comparison of pullback cones from monicity of one leg. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.MonicCancellation.
From CaTTExp Require Core.CoverPoints Core.PullLifts.
From CaTTExp Require Import Core.PullbackCones Core.PointMorphisms.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation path := (path cell).
Local Abbreviation pre_ := (pre_ cell).
Local Abbreviation post_ := (post_ cell).
Local Abbreviation turn := (turn cell).

Local Abbreviation E := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).
Local Definition e1 := mp W E (v 6).
Local Definition r1 := mp W R (v 7).
Local Definition e2 := mp W E (v 8).
Local Definition r2 := mp W R (v 9).
Local Definition P := mp E B p.
Local Definition U := mp R B u.
Local Definition lower a e r := eqn W B (tm (cmp e P)) (tm (cmp r U)) a.
Local Definition c1 := lower (v 11) e1 r1.
Local Definition c2 := lower (v 10) e2 r2.
Local Definition beta := eqn W R (tm r1) (tm r2) (v 12).

Local Abbreviation self := (pull st E B p E p).
Local Definition d := eqn self E (p_up st E B p E p) (p_down st E B p E p) (v 13).
Local Definition projected_diagonal := post_ d P.
Definition monic_pullback_cones_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3;
    ob 5 0; ob 5 3; eq_ty c2; eq_ty c1; eq_ty beta; eq_ty d;
    eqv (eq_ty projected_diagonal) (pf projected_diagonal) (p_cell st E B p E p)].

Local Definition cancel_over_B := path c1 [post_ beta U; turn c2].
Local Definition cancel_arguments :=
  subs [E; B; p; W; tm e1; tm e2; pf cancel_over_B; pf d; v 14].
Local Definition alpha :=
  eqn W E (tm e1) (tm e2) (subst_tm monic_cancellation_path cancel_arguments).
Local Definition alpha_comparison :=
  subst_tm monic_cancellation_over_base cancel_arguments.

Definition monic_pullback_cone_arguments : Sub K :=
  let compatible :=
    CoverPoints.calc [(0, true, c1); (1, true, post_ beta U); (2, false, c2)]
      [(0, 3, post_ alpha P, (fun g _ => path (g 0) [g 1; turn (g 2)]), alpha_comparison)]
      (fun g _ => g 0) (fun g s => path (s 0) [g 2; turn (g 1)]) in
  subs [E; B; p; R; u; W; tm e1; tm r1; tm e2; tm r2; pf c2; pf alpha;
    pf beta; pf c1; compatible].

Lemma monic_pullback_cone_arguments_ok :
  ok_sub K bare_kernel monic_pullback_cones_context
    monic_pullback_cone_arguments compatible_pullback_cones_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Abbreviation M := (pull st E B p R u).
Definition monic_pullback_cones_comparison :=
  subst_tm compatible_pullback_cones_comparison monic_pullback_cone_arguments.

Theorem monic_pullback_cones_comparison_ok :
  ok_tm K bare_kernel monic_pullback_cones_context monic_pullback_cones_comparison
    (eqv (hom W M)
      (pair_ st E B p R u W (tm e1) (tm r1) (pf c1))
      (pair_ st E B p R u W (tm e2) (tm r2) (pf c2))).
Proof.
  assert (scope : ctx_in compatible_pullback_cones_context = true) by (vm_compute; reflexivity).
  exact (tm_subst K bare_kernel _ _ _ monic_pullback_cone_arguments_ok scope
    _ _ compatible_pullback_cones_comparison_ok).
Qed.

Print Assumptions monic_pullback_cones_comparison_ok.

Definition monic_pullback_cones_at_base :=
  subst_tm compatible_pullback_cones_at_base monic_pullback_cone_arguments.

Local Definition base_leg := mp M R (p_down st E B p R u).
Local Definition base_span := [E; B; p; R; u].
Local Definition first_lift := pair_ st E B p R u W (tm e1) (tm r1) (pf c1).
Local Definition second_lift := pair_ st E B p R u W (tm e2) (tm r2) (pf c2).
Local Definition first_comparison :=
  lk 5 PullLifts.PS base_span [W; tm e1; tm r1; pf c1] 7 R.
Local Definition second_comparison :=
  lk 5 PullLifts.PS base_span [W; tm e2; tm r2; pf c2] 7 R.

Theorem monic_pullback_cones_at_base_ok :
  let c := eqn W M first_lift second_lift monic_pullback_cones_comparison in
  ok_tm K bare_kernel monic_pullback_cones_context monic_pullback_cones_at_base
    (eqv (eq_ty (post_ c base_leg)) (pf (post_ c base_leg))
      (pf (path (turn first_comparison) [beta; second_comparison]))).
Proof. exact (snd (compatible_pullback_cones_at _ _ monic_pullback_cone_arguments_ok)). Qed.

Print Assumptions monic_pullback_cones_at_base_ok.
