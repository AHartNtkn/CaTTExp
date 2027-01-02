(* Reflection of a comparison after moving both directed boundaries. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition move_unary_comparison g W X a b A B pa pb z t q :=
  let p := [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
     maps [v 0] (v 1);maps [v 0] (v 1);
     eqT (maps [v 0] (v 1)) (v 4) (v 2);eqT (maps [v 0] (v 1)) (v 5) (v 3);
     unary_arrow g (v 0) (v 1) (v 2) (v 3);unary_arrow g (v 0) (v 1) (v 2) (v 3);
     unary_arrow_eq g (v 0) (v 1) (v 2) (v 3) (v 8) (v 9)] in
  let move := move_unary_arrow g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) in
  gencoh p (unary_arrow_eq g (v 0) (v 1) (v 4) (v 5) (move (v 8)) (move (v 9)))
    [W;X;a;b;A;B;pa;pb;z;t;q].

Local Definition reverse_moves g W X a b A B p q :=
  move_unary_arrow g W X A B a b (reverse_map_equality W X A a p) (reverse_map_equality W X B b q).

Local Definition move_args g :=
  let T := maps [v 0] (v 1) in
  [star;star;T;T;T;T;eqT T (v 4) (v 2);eqT T (v 5) (v 3);
    unary_arrow g (v 0) (v 1) (v 2) (v 3)].

Local Definition move_round_trip g W X a b A B p q z :=
  reverse_moves g W X a b A B p q (move_unary_arrow g W X a b A B p q z).

Local Definition move_round_trip_path g W X a b A B p q z :=
  gencoh (move_args g)
    (unary_arrow_eq g (v 0) (v 1) (v 2) (v 3)
      (move_round_trip g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 8))
    [W;X;a;b;A;B;p;q;z].

Definition unary_move_comparison_reflect g W X a b A B p q z t r :=
  let previous := Hom (Some ([W],X)) g [(To,a,b)] in
  let undo := move_round_trip g W X a b A B p q in
  let moved := move_unary_arrow g W X a b A B p q in
  let middle := move_unary_comparison g W X A B a b
    (reverse_map_equality W X A a p) (reverse_map_equality W X B b q) (moved z) (moved t) r in
  glue previous [z;undo z;undo t;t]
    [(1,0,move_round_trip_path g W X a b A B p q z); (1,2,middle);
     (2,3,move_round_trip_path g W X a b A B p q t)] 0 3.

Definition unary_read_moved_cone_comparison g W U X h a b z t A B Z T p q left right universal :=
  let l := thenm W U X h a in let r := thenm W U X h b in
  let z' := term (pre W h (Cel (view (unary_arrow g U X a b)) z)) in
  let t' := term (pre W h (Cel (view (unary_arrow g U X a b)) t)) in
  let move := move_unary_arrow g W X A B l r p q in
  let pulled := term (pre W h (Cel (view (unary_arrow_eq g U X a b z t)) universal)) in
  let comparison := glue (Hom (Some ([W],X)) g [(To,l,r)])
    [move Z;z';t';move T] [(0,1,left);(1,2,pulled);(3,2,right)] 0 3 in
  unary_move_comparison_reflect g W X A B l r p q Z T comparison.
