From CaTTExp.Tests Require Import OverStar Def19TensorShape.
From CaTTExp.Facts Require Import TransportFamilyRestriction.

Local Definition X_at n := var (fib_size + n).
Local Definition F_at n := fam Cart Before n.
Local Definition H_at n := gen (wk_sg n fullness_arrows).
Definition filler_initial :=
  let hs := [field (maps [var 0] (H_at 1 0)) [Some 1]; carrier] in
  let H := H_at 2 in let X := X_at 2 in
  let W := var 1 in let h := var 0 in
  let a := thenm W (H 0) X h (H 1) in
  let b := thenm W (H 0) X h (H 2) in
  fld hs (cell To 0 (maps [W] X) a b).

Definition filler_family_values :=
  let H := H_at 3 in let X := X_at 3 in let F := F_at 3 in
  let W := var 2 in let h := var 1 in
  let a := thenm W (H 0) X h (H 1) in
  let b := thenm W (H 0) X h (H 2) in
  let A := pulled W a X F in let B := pulled W b X F in
  let '(g0, c0) := d_value_at 3 in
  let g := restricted_family_map F W (H 0) X h (H 1) (H 2)
    (Pair star star g0 c0) in
  let r := transport 1 F (view (cell To 0 (maps [W] X) a b)) (var 0) in
  (A, B, g, r).

Definition fullness_fillers :=
  let '(A, B, g, r) := filler_family_values in
  let W := var 2 in let X := X_at 3 in let F := F_at 3 in
  let H := H_at 3 in let h := var 1 in
  let a := thenm W (H 0) X h (H 1) in
  let b := thenm W (H 0) X h (H 2) in
  let m1 := family_map_into_pull F W X a b g in
  let m2 := family_map_into_pull F W X a b r in
  Sg Last (star_cell Eq A B (Some 3) [m1; m2] :: filler_initial).
