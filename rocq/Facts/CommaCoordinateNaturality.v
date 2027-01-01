(* Compare the naturality of the second comma coordinate with its component. *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import LastMapNaturalitySyntax OrdinaryContractionFrameSyntax.
From CaTTExp.Facts Require Import UnaryMapEquations CylinderEvaluationPostcomposition.
Local Abbreviation v := var.


Local Definition cancel W X a b c h u d agreement :=
  let v := var in
  let D := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 7) (cylinder_endpoint_chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))] in
  gencoh D (eqq (v 0) (v 1) (v 3) (v 4) (v 6)
    (span (mH (v 0) (v 1)) (v 2) (v 3) (v 4) (v 5) (v 7))) [W; X; a; b; c; h; u; d; agreement].

Local Definition coordinate_point J X σ :=
  let W := nth 3 σ (var 0) in let b := nth 1 σ (var 0) in
  let Q := part_at J σ 2 in
  let center := one_mor Last (entries J) σ in
  let identity_args := skipn 2 center ++ skipn 2 σ in
  let comp := nth 1 center (var 0) in
  let x := thenm W W X (id_ob W) b in
  let u := unit_l W X b in
  let co := carried_ Q identity_args in
  let d := drop_ Q identity_args in
  let ordinary_beta := cancel W X co x b comp u d (drop_one Q) in
  let f0 := natural_last_map J σ σ center X (var 1) in
  let f1 := span (mH W X) co x b comp d in
  glue (view (eqm W X x b)) [f0; u; f1]
    [(0, 1, natural_last_map_identity_computation J σ X (var 1)); (1, 2, ordinary_beta)] 0 2.

Local Definition coordinate_motive J X σ :=
  let W := nth 3 σ (var 0) in let b := nth 1 σ (var 0) in
  let ww := wk 8 W in let XX := wk 8 X in let bb := wk 8 b in
  let xx := thenm ww (var 7) XX (var 3) (var 5) in
  let JJ := wk_sg 8 J in let ss := map (wk 8) σ in
  let Q' := part_at JJ ss 2 in
  let args := [var 2; var 3; var 6; var 7] in
  let co' := carried_ Q' args in
  let d' := drop_ Q' args in
  let ordinary := span (mH ww XX) co' xx bb (var 1) d' in
  let natural := natural_last_map JJ ss (vs 4 4) (ids 4) XX (var 1) in
  eqq ww XX xx bb natural ordinary.

Definition comma_coordinate_naturality variance side E X p σ τ h :=
  let J := comma_sg variance side E X p in
  con (ordinary_motive (eMor J σ)) (coordinate_motive J X σ) (coordinate_point J X σ) (h ++ τ).
