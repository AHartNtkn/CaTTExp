(* The directed component, carrier, and both maps of transport source change. *)
From CaTTExp.Facts Require Import TransportSourcePullback FullStarCommaPoint.
From CaTTExp.Facts Require Import TransportDirectedCoherences TransportSourceSquare TransportSourceCommaMorphism.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport PullbackConeComparison LaxCommaCellComponent.

Definition source_change_last_endpoint E X p S_ a b W h :=
  let P := gen (pull_sg E S_ X p b) in
  let Q := gen (pull_sg E W X p (thenm W S_ X h b)) in
  let M := P 0 in let N := Q 0 in
  let k := pullback_source_map E S_ X p b W h in
  let d := P 2 in let d' := Q 2 in
  let q := thenm N W S_ d' h in
  let β := pullback_source_base_comparison E S_ X p b W h in
  let s := thenm N M X k (thenm M S_ X d a) in
  let m := thenm N S_ X q a in
  let t := thenm N W X d' (thenm W S_ X h a) in
  glue (H1 N X) [s; m; t]
    [(0, 1, base_end N M S_ X k d q β a); (2, 1, assoc N W S_ X d' h a)] 0 2.

Definition source_change_lower_components E X p S_ a b r W h :=
  let P := gen (pull_sg E S_ X p b) in
  let M := P 0 in let e := P 1 in let d := P 2 in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let Q := gen (pull_sg E W X p bh) in let N := Q 0 in let e' := Q 1 in let d' := Q 2 in
  let rho := term (pre W h (Cel (view (unary_arrow 0 S_ X a b)) r)) in
  let J := comma_sg Cart Before E X p in
  let σ := full_star_comma_point Cart Before E X p W bh ah rho in
  let a0 := thenm M S_ X d a in let a1 := thenm N W X d' ah in
  let k := pullback_source_map E S_ X p b W h in
  let eb := pullback_source_total_comparison E S_ X p b W h in
  let bX := source_change_last_endpoint E X p S_ a b W h in
  let D1 := part_at J σ 1 in let D2 := part_at J σ 2 in
  let c1 := carried_ D1 [k; M] in let d1 := drop_ D1 [k; M] in
  let i := PullbackConeComparison.projection_to_morphism N E e' c1 (thenm N M E k e) d1 eb in
  let c2 := carried_ D2 [i; k; e; M] in let d2 := drop_ D2 [i; k; e; M] in
  let j := PullbackConeComparison.projection_to_morphism N X a1 c2 (thenm N M X k a0) d2 bX in
  [j; i; k].

Definition source_change_directed_type E X p S_ a b r W h :=
  let J := comma_sg Cart Before E X p in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let rho := term (pre W h (Cel (view (unary_arrow 0 S_ X a b)) r)) in
  let σ := full_star_comma_point Cart Before E X p W bh ah rho in
  let τ := full_star_comma_point Cart Before E X p S_ b a r in
  let components := source_change_lower_components E X p S_ a b r W h in
  mor_ty Last (entries J) 3 σ τ components (one_mor Last (entries J) σ).

Definition compact_source_comma_morphism symbol E X p S_ a b r W h :=
  op symbol [h; W; r; b; a; p; X; S_; E] ::
  source_change_lower_components E X p S_ a b r W h.
