(* Transport a restricted section along a path of restriction maps. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.SectionEvaluationPrecompose.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation restrict := SectionEvaluationPrecompose.pre_triangle.
Local Definition X := v 0.
Local Definition Y := v 1.
Local Definition M := v 2.
Local Definition R := v 3.
Local Definition g i := mp X Y (v i).
Local Definition p := mp X R (v 7).
Local Definition p' := mp Y R (v 8).
Local Definition m := mp M R (v 9).
Local Definition e := mp Y M (v 10).
Local Definition d := eqn Y R (tm (cmp e m)) (tm p') (v 11).
Local Definition gamma i j := eqn X R (tm p) (tm (cmp (g i) p')) (v j).
Local Definition theta := eqn X Y (tm (g 4)) (tm (g 5)) (v 6).
Local Definition projected := post_ cell theta p'.
Local Definition before := restrict (g 4) m e d (gamma 4 12).
Local Definition after := restrict (g 5) m e d (gamma 5 13).
Local Definition evaluation_path := post_ cell theta e.
Local Definition projected_evaluation := post_ cell evaluation_path m.

Definition section_precomposition_comparison_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 0 1; eq_ty theta; ob 0 3; ob 1 3; ob 2 3; ob 1 2;
    eq_ty d; eq_ty (gamma 4 12); eq_ty (gamma 5 13);
    eqv (eq_ty projected) (pf projected) (pf (thn cell (turn cell (gamma 4 12)) (gamma 5 13)))].

Local Definition general_path :=
  path cell (assoc cell (g 4) e m) [pre_ cell (g 4) d; projected; turn cell (gamma 5 13)].
Local Definition replace_shown :=
  let H := ob (K := K) 0 1 in
  let edge a b i := eqn (v 0) (v 1) (v a) (v b) (v i) in
  let start := edge 2 3 6 in let a := edge 5 3 7 in let b := edge 5 4 8 in
  let c := edge 3 4 9 in
  let base := thn cell start (turn cell a) in
  let next := path cell start [c; turn cell b] in
  FibData.under cell [star; star; H; H; H; H; eq_ty start; eq_ty a; eq_ty b; eq_ty c;
    eqv (eq_ty c) (pf c) (pf (thn cell (turn cell a) b))]
    (eq_ty base) (pf base) (pf next)
    [X; R; lhs before; rhs (gamma 4 12); rhs (gamma 5 13); tm p;
     pf (thn cell (assoc cell (g 4) e m) (pre_ cell (g 4) d));
     v 12; v 13; pf projected; v 14].
Local Definition interchange :=
  let G i := mp (v 0) (v 1) (v i) in
  let evaluated := mp (v 1) (v 2) (v 7) in let family := mp (v 2) (v 3) (v 8) in
  let projection := mp (v 1) (v 3) (v 9) in
  let comparison := eqn (v 0) (v 1) (tm (G 4)) (tm (G 5)) (v 6) in
  let delta := eqn (v 1) (v 3) (tm (cmp evaluated family)) (tm projection) (v 10) in
  let finale := eqn (v 0) (v 3) (v 11) (tm (cmp (G 5) projection)) (v 12) in
  let start := path cell (assoc cell (G 4) evaluated family)
    [pre_ cell (G 4) delta; post_ cell comparison projection; turn cell finale] in
  let finish := thn cell (post_ cell (post_ cell comparison evaluated) family)
    (restrict (G 5) family evaluated delta finale) in
  FibData.under cell [star; star; star; star; ob 0 1; ob 0 1; eq_ty comparison; ob 1 2; ob 2 3; ob 1 3;
    eq_ty delta; ob 0 3; eq_ty finale] (eq_ty start) (pf start) (pf finish)
    [X; Y; M; R; tm (g 4); tm (g 5); pf theta; tm e; tm m; tm p'; pf d; tm p; v 13].
Definition section_precomposition_comparison :=
  tr2 X R (lhs before) (rhs before) (pf before) (pf general_path)
    (pf (thn cell projected_evaluation after)) replace_shown interchange.
Theorem section_precomposition_comparison_ok :
  ok_tm K bare_kernel section_precomposition_comparison_context section_precomposition_comparison
    (eqv (eq_ty before) (pf before) (pf (thn cell projected_evaluation after))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_precomposition_comparison_ok.
