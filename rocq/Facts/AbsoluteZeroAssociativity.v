(* Comparing unary directed cells after moving their endpoints. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Definition move_comparison g W X a b A B pa pb z t q :=
  let p := [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
     maps [v 0] (v 1);maps [v 0] (v 1);
     eqT (maps [v 0] (v 1)) (v 4) (v 2);eqT (maps [v 0] (v 1)) (v 5) (v 3);
     unary_arrow g (v 0) (v 1) (v 2) (v 3);unary_arrow g (v 0) (v 1) (v 2) (v 3);
     unary_arrow_eq g (v 0) (v 1) (v 2) (v 3) (v 8) (v 9)] in
  let move := move_unary_arrow g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) in
  gencoh p (unary_arrow_eq g (v 0) (v 1) (v 4) (v 5) (move (v 8)) (move (v 9)))
    [W;X;a;b;A;B;pa;pb;z;t;q].
