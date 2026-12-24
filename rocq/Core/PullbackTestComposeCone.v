(* Changing a cone twice is compatible with changing it along the
   composite test map, with the ordinary associator on its test leg. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Import Core.PullbackTestConeChange.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Definition pullback_test_composite_label (g b w'' : map_ (K := K)) (d d' : eq_ (K := K)) :=
  path cell d [pre_ cell g d'; turn cell (assoc cell g b w'')].

Module Interchange.
Local Definition r := mp (v 0) (v 1) (v 4).
Local Definition g := mp (v 1) (v 2) (v 5).
Local Definition t := mp (v 2) (v 3) (v 6).
Local Definition x := mp (v 2) (v 3) (v 7).
Local Definition c := eqn (v 2) (v 3) (tm t) (tm x) (v 8).
Local Definition left := thn cell (turn cell (assoc cell r g t)) (pre_ cell (cmp r g) c).
Local Definition right := thn cell (pre_ cell r (pre_ cell g c)) (turn cell (assoc cell r g x)).
Definition context := ctx_of [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; eq_ty c].
Definition type := eqv (eq_ty left) (pf left) (pf right).
Definition proof := coh_ cell context type (ids 9).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Interchange.

Module Pentagon.
Local Definition r := mp (v 0) (v 1) (v 5).
Local Definition g := mp (v 1) (v 2) (v 6).
Local Definition b := mp (v 2) (v 3) (v 7).
Local Definition t := mp (v 3) (v 4) (v 8).
Local Definition left := thn cell (turn cell (assoc cell r g (cmp b t)))
  (turn cell (assoc cell (cmp r g) b t)).
Local Definition right := path cell (pre_ cell r (turn cell (assoc cell g b t)))
  [turn cell (assoc cell r (cmp g b) t); turn cell (post_ cell (assoc cell r g b) t)].
Definition context : Ctx K := ctx_of [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4].
Definition type := eqv (eq_ty left) (pf left) (pf right).
Definition proof := coh_ cell context type (ids 9).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Pentagon.

Local Abbreviation D := (v 0).
Local Abbreviation W := (v 1).
Local Abbreviation V := (v 2).
Local Abbreviation U := (v 3).
Local Abbreviation S0 := (v 4).
Local Definition r := mp D W (v 5).
Local Definition g := mp W V (v 6).
Local Definition b := mp V U (v 7).
Local Definition w := mp W S0 (v 8).
Local Definition t := mp V S0 (v 9).
Local Definition u := mp U S0 (v 10).
Local Definition label := eqn W S0 (tm w) (tm (cmp g t)) (v 11).
Local Definition label' := eqn V S0 (tm t) (tm (cmp b u)) (v 12).
Local Definition initial := eqn D S0 (v 13) (tm (cmp r w)) (v 14).
Definition pullback_test_compose_cone_context : Ctx K :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 4; ob 2 4; ob 3 4;
    eq_ty label; eq_ty label'; ob 0 4; eq_ty initial].
Local Definition first := pullback_test_changed_cone r g t initial label.
Local Definition twice := pullback_test_changed_cone (cmp r g) b u first label'.
Local Definition direct_label := pullback_test_composite_label g b u label label'.
Local Definition direct := pullback_test_changed_cone r (cmp g b) u initial direct_label.
Local Definition tail := turn cell (post_ cell (assoc cell r g b) u).
Local Definition finish := thn cell direct tail.
Definition pullback_test_compose_cone_type := eqv (eq_ty twice) (pf twice) (pf finish).

Local Definition corner := pre_ cell r label.
Local Definition a := turn cell (assoc cell r g t).
Local Definition b' := pre_ cell (cmp r g) label'.
Local Definition c := turn cell (assoc cell (cmp r g) b u).
Local Definition a' := pre_ cell r (pre_ cell g label').
Local Definition d := turn cell (assoc cell r g (cmp b u)).
Local Definition e := pre_ cell r (turn cell (assoc cell g b u)).
Local Definition f := turn cell (assoc cell r (cmp g b) u).
Local Definition middle := path cell initial [corner; a'; d; c].
Local Definition expanded := path cell initial [corner; a'; e; f; tail].

Local Definition interchange :=
  subst_tm Interchange.proof (subs [D; W; V; S0; tm r; tm g; tm t; tm (cmp b u); pf label']).
Local Definition pentagon :=
  subst_tm Pentagon.proof (subs [D; W; V; U; S0; tm r; tm g; tm b; tm u]).
Local Definition distribute :=
  subst_tm Distribute.proof (subs [D; W; S0; tm r; lhs label; rhs label; pf label;
    rhs (pre_ cell g label'); pf (pre_ cell g label'); rhs direct_label; pf (turn cell (assoc cell g b u))]).

Local Definition edge i j p := eqn (v 0) (v 1) (v i) (v j) (v p).
Local Definition head := thn cell initial corner.
Local Definition moving := thn cell a' d.
Local Definition head_after := path cell head [moving; c].
Local Definition change_middle :=
  let j := edge in let F := ob 0 1 in
  let a0 := thn cell (j 3 4 8) (j 4 5 9) in
  FibData.under cell [star; star; F; F; F; F; F; eq_ty (j 2 3 7);
    eq_ty (j 3 4 8); eq_ty (j 4 5 9); eq_ty (j 5 6 10); eq_ty (j 3 5 11);
    eqv (eq_ty a0) (pf a0) (v 11)] (eqv F (v 2) (v 6))
    (pf (path cell (j 2 3 7) [j 3 4 8; j 4 5 9; j 5 6 10]))
    (pf (path cell (j 2 3 7) [j 3 5 11; j 5 6 10]))
    [D; S0; lhs initial; rhs corner; rhs a; rhs b'; rhs c; pf head;
      pf a; pf b'; pf c; pf moving; interchange].
Local Definition associate_head :=
  let j := edge in let F := ob 0 1 in
  FibData.under cell [star; star; F; F; F; F; F; eq_ty (j 2 3 7);
    eq_ty (j 3 4 8); eq_ty (j 4 5 9); eq_ty (j 5 6 10)] (eqv F (v 2) (v 6))
    (pf (path cell (j 2 3 7) [thn cell (j 3 4 8) (j 4 5 9); j 5 6 10]))
    (pf (path cell (j 2 3 7) [j 3 4 8; j 4 5 9; j 5 6 10]))
    [D; S0; lhs initial; rhs corner; rhs a'; rhs d; rhs c; pf head; pf a'; pf d; pf c].
Local Definition chain_head := thn cell head a'.
Local Definition advancing := path cell e [f; tail].
Local Definition tail_after := thn cell chain_head advancing.
Local Definition expand_tail :=
  let j := edge in let F := ob 0 1 in
  let a0 := thn cell (j 3 4 7) (j 4 5 8) in
  FibData.under cell [star; star; F; F; F; F; eq_ty (j 2 3 6);
    eq_ty (j 3 4 7); eq_ty (j 4 5 8); eq_ty (j 3 5 9); eqv (eq_ty a0) (pf a0) (v 9)]
    (eqv F (v 2) (v 5))
    (pf (path cell (j 2 3 6) [j 3 4 7; j 4 5 8]))
    (pf (thn cell (j 2 3 6) (j 3 5 9)))
    [D; S0; lhs initial; rhs a'; rhs d; rhs c; pf chain_head;
      pf d; pf c; pf advancing; pentagon].
Local Definition associate_tail :=
  let j := edge in let F := ob 0 1 in
  FibData.under cell [star; star; F; F; F; F; F; eq_ty (j 2 3 7);
    eq_ty (j 3 4 8); eq_ty (j 4 5 9); eq_ty (j 5 6 10)] (eqv F (v 2) (v 6))
    (pf (thn cell (j 2 3 7) (path cell (j 3 4 8) [j 4 5 9; j 5 6 10])))
    (pf (path cell (j 2 3 7) [j 3 4 8; j 4 5 9; j 5 6 10]))
    [D; S0; lhs initial; rhs a'; rhs e; rhs f; rhs tail; pf chain_head; pf e; pf f; pf tail].
Local Definition combine_label :=
  let j := edge in let F := ob 0 1 in
  let grouped := path cell (j 3 4 9) [j 4 5 10; j 5 6 11] in
  FibData.under cell [star; star; F; F; F; F; F; F; eq_ty (j 2 3 8);
    eq_ty (j 3 4 9); eq_ty (j 4 5 10); eq_ty (j 5 6 11); eq_ty (j 6 7 12);
    F; eq_ty (j 7 13 14); eq_ty (j 3 6 15); eqv (eq_ty grouped) (v 15) (pf grouped)]
    (eqv F (v 2) (v 13))
    (pf (path cell (j 2 3 8) [j 3 4 9; j 4 5 10; j 5 6 11; j 6 7 12; j 7 13 14]))
    (pf (path cell (j 2 3 8) [j 3 6 15; j 6 7 12; j 7 13 14]))
    [D; S0; lhs initial; rhs initial; rhs corner; rhs a'; rhs e; rhs f;
     pf initial; pf corner; pf a'; pf e; pf f; rhs tail; pf tail;
     pf (pre_ cell r direct_label); distribute].
Local Definition join a b c p q :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; H;
    eqv H (v 4) (v 5); eqv H (v 5) (v 6)] H (v 4) (v 6)
    [D; S0; lhs twice; rhs twice; pf a; pf b; pf c; p; q].
Local Definition joined_head := join twice head_after middle change_middle associate_head.
Local Definition joined_tail := join middle tail_after expanded expand_tail associate_tail.
Local Definition joined_end := join middle expanded finish joined_tail combine_label.
Definition pullback_test_compose_cone := join twice middle finish joined_head joined_end.
Theorem pullback_test_compose_cone_ok :
  ok_tm K bare_kernel pullback_test_compose_cone_context pullback_test_compose_cone pullback_test_compose_cone_type.
Proof. refine (snd (checks_sound K bare_kernel 85 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_test_compose_cone_ok.
