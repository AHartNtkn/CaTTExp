From CaTTExp.Tests Require Import OverStar Def19RestrictedFullnessClassifier.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Facts Require Import UnaryArrowTransport.
Local Opaque restricted_family_map family_map_into_pull transport.

Local Definition f n := fam Cart Before n.
Local Definition x n := var (fib_size + n).
Local Definition g0 := FC Cart Before.
Local Definition g1 := star :: g0.
Local Definition g2 := star :: g1.
Local Definition g3 := mapT (v 0) (v 1) :: g2.
Local Definition g4 := mapT (v 2) (x 3) :: g3.
Local Definition g5 := mapT (v 3) (x 4) :: g4.
Local Definition d_type := unary_arrow 0 (v 4) (x 5) (v 1) (v 0).
Local Definition g6 := d_type :: g5.
Local Definition wa n := thenm (v (n - 2)) (v (n - 1)) (x n) (v (n - 3)) (v (n - 4)).
Local Definition wb n := thenm (v (n - 2)) (v (n - 1)) (x n) (v (n - 3)) (v (n - 5)).
Local Definition r_type := unary_arrow 0 (v 4) (x 6) (wa 6) (wb 6).
Local Definition g7 := r_type :: g6.
Local Definition d_pair n :=
  transport 1 (f n) (view (wk_ty (n - 5) d_type)) (v (n - 6)).
Local Definition g8 := pT (d_pair 7) :: g7.
Local Definition g9 := pS (d_pair 7) :: g8.
Local Definition supplied_pair n :=
  Pair (pT (d_pair n)) (pS (d_pair n)) (v (n - 8)) (v (n - 9)).
Local Definition δ_type := eq_fst (d_pair 9) (supplied_pair 9).
Local Definition g10 := δ_type :: g9.
Local Definition δc_type := eq_snd (d_pair 10) (supplied_pair 10) (v 0).
Local Definition g11 := δc_type :: g10.
Local Definition r_pair n :=
  transport 1 (f n) (view (wk_ty (n - 6) r_type)) (v (n - 7)).
Local Definition restricted n :=
  restricted_family_map (f n) (v (n - 2)) (v (n - 1)) (x n) (v (n - 3))
    (v (n - 4)) (v (n - 5)) (supplied_pair n).
Local Definition lift_family n value :=
  let E := fam_total (f n) in let p := fam_map (f n) in
  let W := v (n - 2) in let A := pull_sg E W (x n) p (wa n) in
  let B := pull_sg E W (x n) p (wb n) in let N := gen B 0 in
  let '(m, c) := family_map_into_pull (f n) W (x n) (wa n) (wb n) value in
  Pair (mapT N (gen A 0))
    (eqm (wk 1 N) (wk 1 W) (thenm (wk 1 N) (wk 1 (gen A 0)) (wk 1 W) (var 0) (wk 1 (gen A 2)))
      (wk 1 (gen B 2))) m c.
Local Definition κ n := lift_family n (restricted n).
Local Definition κ' n := lift_family n (r_pair n).
Local Definition g12 := eq_fst (κ 11) (κ' 11) :: g11.
Definition filler_context := eq_snd (κ 12) (κ' 12) (v 0) :: g12.
