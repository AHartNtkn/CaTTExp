(* Coherences of the actual cartesian transport cone point. *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport.

Local Abbreviation v := var.


Definition transport_point_arrow W S_ X d z u w square r :=
  let v := var in
  gencoh [star; star; star; maps [v 0] (v 1); maps [v 0] (v 2);
    maps [v 1] (v 2); maps [v 1] (v 2);
    eqT (maps [v 0] (v 2)) (v 4) (thenm (v 0) (v 1) (v 2) (v 3) (v 5));
    cell To 0 (maps [v 1] (v 2)) (v 6) (v 5)]
    (arrv Cart Before (v 0) (v 2) (v 4) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)))
    [W; S_; X; d; z; u; w; square; r].

Local Definition prefix_arrow W V X k a b r :=
  term (pre W k (Cel (view (unary_arrow 0 V X a b)) r)).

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

Local Definition change_source_type W M S_ X k d u w z square r q h z' j :=
  let old_left := thenm W M X k z in
  let old_right := thenm W M X k (thenm M S_ X d w) in
  let new_right := thenm W S_ X q w in
  let bridge := base_end W M S_ X k d q h w in
  let start := reverse_map_equality W X old_left z' j in
  let finish := reverse_map_equality W X old_right new_right bridge in
  let phi := transport_point_arrow M S_ X d z u w square r in
  let old := prefix_arrow W M X k (thenm M S_ X d w) z phi in
  let square' := changed_source_square W M S_ X k d u z square q h z' j in
  unary_arrow_eq 0 W X new_right z'
    (move_unary_arrow 0 W X old_right old_left new_right z' finish start old)
    (transport_point_arrow W S_ X q z' u w square' r).

Local Definition params :=
  [star; star; star; star;
   maps [var 0] (var 1); maps [var 1] (var 2);
   maps [var 2] (var 3); maps [var 2] (var 3); maps [var 1] (var 3);
   eqm (var 1) (var 3) (var 8) (thenm (var 1) (var 2) (var 3) (var 5) (var 6));
   unary_arrow 0 (var 2) (var 3) (var 7) (var 6);
   maps [var 0] (var 2);
   eqm (var 0) (var 2) (thenm (var 0) (var 1) (var 2) (var 4) (var 5)) (var 11);
   maps [var 0] (var 3);
   eqm (var 0) (var 3) (thenm (var 0) (var 1) (var 3) (var 4) (var 8)) (var 13)].

Definition transport_point_change_source W M S_ X k d u w z square r q h z' j :=
  let v := var in
  gencoh params (change_source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W; M; S_; X; k; d; u; w; z; square; r; q; h; z'; j].

(* Distribute change of source over the source arrow itself. *)
Local Definition composite_source_type W N S_ X d h u w z square r :=
  let flat := thenm W N S_ d h in
  let hu := thenm N S_ X h u in let hw := thenm N S_ X h w in
  let start := thenm W N X d hu in
  let start' := thenm W S_ X flat u in
  let finish := thenm W N X d hw in
  let finish' := thenm W S_ X flat w in
  let sq := glue (H1 W X) [z; start; start']
    [(0, 1, square); (1, 2, assoc W N S_ X d h u)] 0 2 in
  let arrow := transport_point_arrow W S_ X flat z u w sq r in
  let moved := move_unary_arrow 0 W X finish' z finish z
    (assoc W N S_ X d h w) (reflT (maps [W] X) z) arrow in
  let r' := prefix_arrow N S_ X h w u r in
  unary_arrow_eq 0 W X finish z moved
    (transport_point_arrow W N X d z hu hw square r').

Local Definition composite_params :=
  [star; star; star; star;
   maps [var 0] (var 1); maps [var 1] (var 2);
   maps [var 2] (var 3); maps [var 2] (var 3);
   maps [var 0] (var 3);
   eqm (var 0) (var 3) (var 8) (thenm (var 0) (var 1) (var 3) (var 4)
     (thenm (var 1) (var 2) (var 3) (var 5) (var 6)));
   unary_arrow 0 (var 2) (var 3) (var 7) (var 6)].

Definition transport_point_composite_source W N S_ X d h u w z square r :=
  let v := var in
  gencoh composite_params (composite_source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (v 6) (v 7) (v 8) (v 9) (v 10)) [W; N; S_; X; d; h; u; w; z; square; r].

Local Definition transported_pair_chain_type W X a b A B C l r s t :=
  let r0 := reverse_map_equality W X b B r in
  let l0 := reverse_map_equality W X a A l in
  let right := glue (H1 W X) [b; B; C] [(0, 1, r); (2, 1, s)] 0 2 in
  let nr := reverse_map_equality W X b C right in
  let first := move_unary_arrow 0 W X b a B A r0 l0 t in
  let twice := move_unary_arrow 0 W X B A C A s (reflT (maps [W] X) A) first in
  unary_arrow_eq 0 W X C A (move_unary_arrow 0 W X b a C A nr l0 t) twice.

Local Definition pair_chain_parameters :=
  [star; star; maps [var 0] (var 1); maps [var 0] (var 1);
   maps [var 0] (var 1); maps [var 0] (var 1); maps [var 0] (var 1);
   eqm (var 0) (var 1) (var 2) (var 4);
   eqm (var 0) (var 1) (var 3) (var 5);
   eqm (var 0) (var 1) (var 6) (var 5);
   unary_arrow 0 (var 0) (var 1) (var 3) (var 2)].

Definition source_changes_compose W X a b A B C l r s t :=
  let v := var in
  gencoh pair_chain_parameters (transported_pair_chain_type (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) [W; X; a; b; A; B; C; l; r; s; t].
