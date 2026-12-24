(* Directed arrows of paths commute with whiskering and composition,
   with both displayed endpoints fixed. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations.
Import ListNotations.

Section ArrowsOfPaths.
Context {N : Type} (name_eqb : N -> N -> bool)
  (names_sound : forall a b, name_eqb a b = true -> a = b).

Local Abbreviation K := (head N).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule N).
Local Abbreviation T := (kernel name_eqb names_sound).
Local Definition a := mp (v 0) (v 1) (v 2).
Local Definition b := mp (v 0) (v 1) (v 3).
Local Definition p := eqn (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition k := mp (v 1) (v 5) (v 6).
Local Definition whiskered_path := post_ cell p k.
Local Definition end_type := arr (ob 0 5) (lhs whiskered_path) (rhs whiskered_path).
Local Definition directed_path := arrow_of cell (ob 0 1) (tm a) (tm b) (pf p).
Local Definition whiskered_arrow :=
  whisker (v 0) (v 1) (tm a) (tm b) directed_path (v 5) (tm k).
Local Definition arrow_of_whiskered_path :=
  arrow_of cell (ob 0 5) (lhs whiskered_path) (rhs whiskered_path) (pf whiskered_path).
Local Definition arguments := [star; star; ob 0 1; ob 0 1; eq_ty p; star; ob 1 5].
Definition arrow_of_postcomposition :=
  FibData.under cell arguments end_type whiskered_arrow arrow_of_whiskered_path (map v (seq 0 7)).

Theorem arrow_of_postcomposition_ok :
  ok_tm K T (ctx_of arguments) arrow_of_postcomposition
    (eqv end_type whiskered_arrow arrow_of_whiskered_path).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition l := mp (v 5) (v 0) (v 6).
Local Definition pre_path := pre_ cell l p.
Local Definition pre_type := arr (ob 5 1) (lhs pre_path) (rhs pre_path).
Local Definition pre_arrow := lwhisker (v 5) (v 0) (tm l) (v 1) (tm a) (tm b) directed_path.
Local Definition arrow_of_pre_path :=
  arrow_of cell (ob 5 1) (lhs pre_path) (rhs pre_path) (pf pre_path).
Local Definition pre_arguments := [star; star; ob 0 1; ob 0 1; eq_ty p; star; ob 5 0].
Definition arrow_of_precomposition :=
  FibData.under cell pre_arguments pre_type pre_arrow arrow_of_pre_path (map v (seq 0 7)).

Theorem arrow_of_precomposition_ok :
  ok_tm K T (ctx_of pre_arguments) arrow_of_precomposition
    (eqv pre_type pre_arrow arrow_of_pre_path).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition q := eqn (v 0) (v 1) (tm b) (v 5) (v 6).
Local Definition composed := thn cell p q.
Local Definition composed_type := arr (ob 0 1) (tm a) (v 5).
Local Definition arrow_q := arrow_of cell (ob 0 1) (tm b) (v 5) (pf q).
Local Definition composed_arrow := comp2 (v 0) (v 1) (tm a) (tm b) directed_path (v 5) arrow_q.
Local Definition arrow_of_composed :=
  arrow_of cell (ob 0 1) (tm a) (v 5) (pf composed).
Local Definition compose_arguments := [star; star; ob 0 1; ob 0 1; eq_ty p; ob 0 1; eq_ty q].
Definition arrow_of_composition :=
  FibData.under cell compose_arguments composed_type composed_arrow arrow_of_composed
    (map v (seq 0 7)).

Theorem arrow_of_composition_ok :
  ok_tm K T (ctx_of compose_arguments) arrow_of_composition
    (eqv composed_type composed_arrow arrow_of_composed).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End ArrowsOfPaths.

Print Assumptions arrow_of_postcomposition_ok.
Print Assumptions arrow_of_precomposition_ok.
Print Assumptions arrow_of_composition_ok.
