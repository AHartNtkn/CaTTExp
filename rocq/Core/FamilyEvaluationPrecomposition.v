(* Precompose an evaluation along a map over its test object. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Equations Core.FibData.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation U := (v 0).
Local Abbreviation V := (v 1).
Local Abbreviation W := (v 2).
Local Abbreviation F := (v 3).
Local Abbreviation C := (v 4).
Local Definition source := mp U W (v 5).
Local Definition target := mp V W (v 6).
Local Definition compare := mp U V (v 7).
Local Definition e := mp V F (v 8).
Local Definition q := mp F C (v 9).
Local Definition y := mp W C (v 10).
Local Definition comparison := eqn U W (tm source) (tm (cmp compare target)) (v 11).
Local Definition evaluation := eqn V C (tm (cmp e q)) (tm (cmp target y)) (v 12).

Definition evaluation_precomposition_context : Ctx K :=
  ctx_of [star; star; star; star; star;
    ob 0 2; ob 1 2; ob 0 1; ob 1 3; ob 3 4; ob 2 4;
    eq_ty comparison; eq_ty evaluation].

Definition precomposed_evaluation := tm (cmp compare e).

Definition precomposed_evaluation_over :=
  pf (path cell (assoc cell compare e q)
    [pre_ cell compare evaluation;
     turn cell (assoc cell compare target y);
     post_ cell (turn cell comparison) y]).

Theorem evaluation_precomposition_ok :
  let G := evaluation_precomposition_context in
  (ok_tm K bare_kernel G precomposed_evaluation (hom U F) *
   ok_tm K bare_kernel G precomposed_evaluation_over
     (eqv (hom U C) (tm (cmp (mp U F precomposed_evaluation) q)) (tm (cmp source y))))%type.
Proof.
  cbv zeta. split; refine (snd (checks_sound K bare_kernel 40 _ _ _ _));
    vm_compute; reflexivity.
Qed.
Print Assumptions evaluation_precomposition_ok.
