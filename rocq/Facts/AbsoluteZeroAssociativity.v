(* Associativity for native unary directed precomposition. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition native_arr g P X a b z :=
  Cel (Hom (Some ([P],X)) g [(To,a,b)]) z.

Definition unary_pre_association_type g W U P X s d a b z :=
  let q := native_arr g P X a b z in
  let left := pre W s (pre U d q) in
  let right := pre W (thenm W U P s d) q in
  let l := thenm W U X s (thenm U P X d a) in
  let r := thenm W U X s (thenm U P X d b) in
  let L := thenm W P X (thenm W U P s d) a in
  let R := thenm W P X (thenm W U P s d) b in
  let moved := move_unary_arrow g W X l r L R (reverse_map_equality W X l L (assoc W U P X s d a)) (reverse_map_equality W X r R (assoc W U P X s d b)) (term left) in
  eqT (ty_of (hom_of right)) moved (term right).

Local Definition parameters g :=
  [star;star;star;star;maps [v 0] (v 1);maps [v 1] (v 2);maps [v 2] (v 3);maps [v 2] (v 3);
    cell To g (maps [v 2] (v 3)) (v 6) (v 7)].

Local Definition out g :=
  unary_pre_association_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).

Definition unary_pre_association g W U P X s d a b z :=
  gencoh (parameters g) (out g) [W;U;P;X;s;d;a;b;z].

Definition move_comparison g W X a b A B pa pb z t q :=
  let p := [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
     maps [v 0] (v 1);maps [v 0] (v 1);
     eqT (maps [v 0] (v 1)) (v 4) (v 2);eqT (maps [v 0] (v 1)) (v 5) (v 3);
     unary_arrow g (v 0) (v 1) (v 2) (v 3);unary_arrow g (v 0) (v 1) (v 2) (v 3);
     unary_arrow_eq g (v 0) (v 1) (v 2) (v 3) (v 8) (v 9)] in
  let move := move_unary_arrow g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) in
  gencoh p (unary_arrow_eq g (v 0) (v 1) (v 4) (v 5) (move (v 8)) (move (v 9)))
    [W;X;a;b;A;B;pa;pb;z;t;q].
