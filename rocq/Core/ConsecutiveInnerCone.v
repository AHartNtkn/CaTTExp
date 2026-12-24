(* The inner component of the consecutive-pullback round trip. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells Core.Subst Core.PointMorphisms
  Core.PullbackCompositionBoundary.
From CaTTExp Require Core.CoverPoints.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation cp := (path cell).
Local Abbreviation ct := (turn cell).
Local Abbreviation ca := (assoc cell).
Local Abbreviation cpre := (pre_ cell).
Local Abbreviation cpost := (post_ cell).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 2).
Local Abbreviation S := (v 3).
Local Abbreviation Q := (v 4).
Local Abbreviation F := (v 5).
Local Definition p := mp A B (v 6).
Local Definition u := mp R B (v 7).
Local Definition w := mp S R (v 8).
Local Definition a := mp Q A (v 9).
Local Definition r := mp Q R (v 10).
Local Definition s := mp Q S (v 11).
Local Definition f := mp F A (v 12).
Local Definition z := mp F S (v 13).
Local Definition k := mp Q F (v 14).

Local Definition c := eqn Q B (tm (cmp a p)) (tm (cmp r u)) (v 15).
Local Definition cQ := eqn Q R (tm r) (tm (cmp s w)) (v 16).
Local Definition cF := eqn F B (tm (cmp f p)) (tm (cmp z (cmp w u))) (v 17).
Local Definition left := eqn Q A (tm a) (tm (cmp k f)) (v 18).
Local Definition right := eqn Q S (tm s) (tm (cmp k z)) (v 19).
Local Definition c_flat := eqn Q B (lhs c) (tm (cmp s (cmp w u))) (v 20).
Local Definition c_flat_body := cp c [cpost cQ u; ca s w u].
Local Definition left_face := side A B (tm p) k left f.
Local Definition right_face := side S B (tm (cmp w u)) k right z.
Local Definition flat_face := cp left_face [cpre k cF; ct right_face].
Local Definition c_inner := cp cF [ct (ca z w u)].
Local Definition lifted_right := cp cQ [cpost right w; ca k z w].
Local Definition right_inner := side R B (tm u) k lifted_right (cmp z w).
Local Definition wanted := cp left_face [cpre k c_inner; ct right_inner].

Definition consecutive_inner_context :=
  ctx_of ([star; star; star; star; star; star; ob 0 1; ob 2 1; ob 3 2; ob 4 0; ob 4 2; ob 4 3;
    ob 5 0; ob 5 3; ob 4 5; eq_ty c; eq_ty cQ; eq_ty cF; eq_ty left; eq_ty right; eq_ty c_flat;
    eqv (eq_ty c_flat) (pf c_flat) (pf c_flat_body); eqv (eq_ty c_flat) (pf c_flat) (pf flat_face)]).

Local Definition edge1 := cpost cQ u.
Local Definition edge2 := ca s w u.
Local Definition edge3 := cpre k cF.
Local Definition edge4 := ct (cpre k (ca z w u)).
Local Definition pair := cp edge1 [edge2].
Local Definition right_expanded := cp edge1 [edge2; cpost right (cmp w u); ca k z (cmp w u); edge4].
Local Definition right_packed := cp pair [right_face; edge4].
Local Definition moved_right :=
  subst_tm consecutive_boundary_left
    (subs [Q; F; S; R; B; tm r; tm k; tm z; tm w; tm u; tm s; pf cQ; pf right]).

Local Definition move_brackets :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let a0 := e 2 3 8 in let a1 := e 3 4 9 in let a2 := e 4 5 10 in
  let a3 := e 5 6 11 in let a4 := e 6 7 12 in
  let x := cp a0 [a1; a2; a3; a4] in let y := cp (cp a0 [a1]) [cp a2 [a3]; a4] in
  FibData.under cell [star; star; H; H; H; H; H; H; eq_ty a0; eq_ty a1; eq_ty a2; eq_ty a3; eq_ty a4]
    (eq_ty x) (pf x) (pf y)
    [Q; B; lhs edge1; rhs edge1; rhs edge2; rhs (cpost right (cmp w u)); rhs right_face; rhs edge4;
      pf edge1; pf edge2; pf (cpost right (cmp w u)); pf (ca k z (cmp w u)); pf edge4].

Local Definition solve_brackets :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let a0 := e 2 3 6 in let a1 := e 3 4 7 in let a2 := e 4 5 8 in let r0 := e 2 5 9 in
  let x := cp a0 [a1; a2] in let y := cp (ct a0) [r0; ct a2] in
  FibData.under cell [star; star; H; H; H; H; eq_ty a0; eq_ty a1; eq_ty a2; eq_ty r0;
     eqv (eq_ty x) (pf r0) (pf x)]
    (eq_ty a1) (pf a1) (pf y)
    [Q; B; lhs pair; rhs pair; rhs right_face; rhs edge4;
      pf pair; pf right_face; pf edge4; pf right_inner;
      PullbackCompositionBoundary.join right_inner right_expanded right_packed moved_right move_brackets].

Local Definition unpack_rhs :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let a0 := e 2 3 7 in let a1 := e 3 4 8 in let r0 := e 2 5 9 in let w0 := e 6 5 10 in
  let x := cp (ct (cp a0 [a1])) [r0; ct w0] in
  let y := cp (ct a1) [ct a0; r0; ct w0] in
  FibData.under cell [star; star; H; H; H; H; H; eq_ty a0; eq_ty a1; eq_ty r0; eq_ty w0]
    (eq_ty x) (pf x) (pf y)
    [Q; B; lhs edge1; rhs edge1; rhs edge2; rhs right_inner; lhs edge4;
      pf edge1; pf edge2; pf right_inner; pf edge4].

Local Definition right_solve :=
  PullbackCompositionBoundary.join right_face (cp (ct pair) [right_inner; ct edge4])
    (cp (ct edge2) [ct edge1; right_inner; ct edge4]) solve_brackets unpack_rhs.

Local Definition isolate_c :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let alpha := e 2 3 6 in let b := e 3 4 7 in let t := e 4 5 8 in let d := e 2 5 9 in
  let x := cp alpha [b; t] in let y := cp d [ct t; ct b] in
  FibData.under cell [star; star; H; H; H; H; eq_ty alpha; eq_ty b; eq_ty t; eq_ty d;
    eqv (eq_ty d) (pf d) (pf x)]
    (eq_ty alpha) (pf alpha) (pf y)
    [Q; B; lhs c; rhs c; rhs edge1; rhs edge2; pf c; pf edge1; pf edge2; pf c_flat; v 21].

Local Definition inner_projection :=
  let m := mpv 0 1 3 in let e i j k := eqvv 1 2 (v i) (v j) k in
  let a := e 4 5 7 in let b := e 5 6 8 in
  let x := cpre m (cp a [b]) in let y := cp (cpre m a) [cpre m b] in
  let turn_assoc := ct (ca z w u) in
  let middle := cp edge3 [cpre k turn_assoc] in
  let distribute :=
    FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 1 2; ob 1 2; eq_ty a; eq_ty b]
      (eq_ty x) (pf x) (pf y)
      [Q; F; B; tm k; lhs cF; rhs cF; rhs turn_assoc; pf cF; pf turn_assoc] in
  let H := ob 0 1 in let e' i j k := eqvv 0 1 (v i) (v j) k in
  let start := e' 2 3 5 in let old := e' 3 4 6 in let new := e' 3 4 7 in
  let replace_last :=
    FibData.under cell [star; star; H; H; H; eq_ty start; eq_ty old; eq_ty new;
      eqv (eq_ty old) (pf old) (pf new)]
    (eq_ty (cp start [old])) (pf (cp start [old])) (pf (cp start [new]))
    [Q; B; lhs edge3; rhs edge3; rhs edge4; pf edge3; pf (cpre k turn_assoc); pf edge4;
      pre_reverse k (ca z w u)] in
  PullbackCompositionBoundary.join (cpre k c_inner) middle (cp edge3 [edge4]) distribute replace_last.

Definition consecutive_inner_comparison :=
  CoverPoints.calc [(0, true, left_face); (1, true, edge3); (2, true, edge4);
     (3, false, right_inner); (4, true, edge1); (5, true, edge2)]
    [(6, 2, right_face, (fun g _ => cp (ct (g 5)) [ct (g 4); g 3; ct (g 2)]), right_solve);
     (0, 6, c_flat, (fun g s => cp (g 0) [g 1; ct (s 0)]), v 22);
     (0, 4, c, (fun g s => cp (s 1) [ct (g 5); ct (g 4)]), isolate_c);
     (1, 3, cpre k c_inner, (fun g _ => cp (g 1) [g 2]), inner_projection)]
    (fun _ s => s 2) (fun g s => cp (g 0) [s 3; ct (g 3)]).
Definition consecutive_inner_comparison_type := eqv (eq_ty c) (pf c) (pf wanted).

Theorem consecutive_inner_comparison_ok :
  ok_tm K bare_kernel consecutive_inner_context consecutive_inner_comparison consecutive_inner_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions consecutive_inner_comparison_ok.
