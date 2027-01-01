(* The filler classifier of a full carrier over ⋆ (Def 19, §8). *)
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import TransportFamilyRestriction.

(* A point is a map h to the arrow classifier, an arrow r between
   the two endpoints pulled back along h, and a cell comparing their
   family maps over that same source. *)
Definition full_star_fillers (v : sign) (s : side) (X : tm) (G : list tm) : sg :=
  let F := Fam v s G in
  let P := full_star_arrows X F in
  let H := gen (wk_sg 2 P) in
  let W := var 1 in let h := var 0 in
  let endpoint i := thenm W (H 0) (wk 2 X) h (H i) in
  let gap := gap_at s in
  let r_type := cell To gap (maps [W] (wk 2 X)) (endpoint 1) (endpoint 2) in
  let prefix := [field r_type [Some 1];
                 field (maps [var 0] (gen (wk_sg 1 P) 0)) [Some 1]; carrier] in
  let H := gen (wk_sg 3 P) in
  let W := var 2 in let h := var 1 in
  let X' := wk 3 X in let F' := wk_fam 3 F in
  let a := H 1 in let b := H 2 in
  let ha := thenm W (H 0) X' h a in let hb := thenm W (H 0) X' h b in
  let '(target, source, new_target, new_source) :=
    match v with Cart => (a, b, ha, hb) | Cocart => (b, a, hb, ha) end in
  let '(g, c) := full_star_classifier_value (wk_sg 3 P) X' F' in
  let restricted := restricted_family_map F' W (H 0) X' h target source
    (Pair star star g c) in
  let transported := transport 1 F' (view (cell To gap (maps [W] X') ha hb)) (var 0) in
  let left := family_map_into_pull F' W X' new_target new_source restricted in
  let right := family_map_into_pull F' W X' new_target new_source transported in
  Sg Last (star_cell Eq (pulled W ha X' F') (pulled W hb X' F') (Some 3)
    [left; right] :: prefix).

(* [k] is the number of variables added after the original prefix.
   [d] is the chosen arrow in the enlarged context. *)
Definition full_star_filler_type (v : sign) (s : side) (X : tm) (G : list tm)
    (k : nat) (d : tm) : ty :=
  let X' := wk k X in
  let H := gen (wk_sg k (full_star_arrows X (Fam v s G))) in
  let Q := gen (wk_sg k (full_star_fillers v s X G)) in
  let gap := gap_at s in
  let ha := thenm (Q 0) (H 0) X' (Q 1) (H 1) in
  let hb := thenm (Q 0) (H 0) X' (Q 1) (H 2) in
  let chosen := Cel (view (cell To gap (maps [H 0] X') (H 1) (H 2))) d in
  cell Eq gap (cell To gap (maps [Q 0] X') ha hb)
    (term (pre (Q 0) (Q 1) chosen)) (Q 2).
