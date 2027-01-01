(* Coordinate change for the source morphism of a transport (Def 19, §8). *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import CommaCoordinateNaturality LastMapNaturalitySyntax TransportSourceCommaMorphism.

Definition transport_coordinate_comparison v s E X p σ τ m endpoint :=
  let J := comma_sg v s E X p in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in let k := nth 3 m (var 0) in
  let y := thenm N M X k (nth 1 τ (var 0)) in let x := nth 1 σ (var 0) in
  let Q := part_at J σ 2 in let args := [nth 2 m (var 0); k; nth 2 τ (var 0); M] in
  let c := carried_ Q args in let drop := drop_ Q args in
  let R := span (mH N X) c y x (nth 1 m (var 0)) drop in
  let ng := natural_last_map J σ τ m X (var 1) in
  let coordinate := comma_coordinate_naturality v s E X p σ τ m in
  let boundary := TransportSourceCommaMorphism.coordinate_span_check N X c y x drop endpoint in
  glue (view (eqm N X y x)) [ng;R;endpoint] [(0,1,coordinate);(1,2,boundary)] 0 2.
