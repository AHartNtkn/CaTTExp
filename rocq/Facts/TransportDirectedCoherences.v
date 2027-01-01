(* Projection square pasting for a change of transport source (Def 19, §8). *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport.

Local Definition post_path W Y X p u v e :=
  term (postc (Cel (view (eqm W Y u v)) e) X p).

Definition base_end W M S_ X k d q beta f :=
  let start := thenm W M X k (thenm M S_ X d f) in
  let kd := thenm W M S_ k d in
  let mid := thenm W S_ X kd f in
  let end_ := thenm W S_ X q f in
  glue (H1 W X) [start; mid; end_]
    [(0, 1, assoc W M S_ X k d f); (1, 2, post_path W S_ X f kd q beta)] 0 2.

(* Rebase a whiskered cone point from the original source projection to
   the new one. The equality for the new source is exactly its three
   pasted sides, before comparison with the new pullback square. *)
Definition changed_source_square W M S_ X k d u z square q h z' j :=
  let old_left := thenm W M X k z in
  glue (H1 W X)
    [z'; old_left; thenm W M X k (thenm M S_ X d u); thenm W S_ X q u]
    [(1, 0, j); (1, 2, wh W M X k z (thenm M S_ X d u) square);
      (2, 3, base_end W M S_ X k d q h u)] 0 3.
