(* The cone coordinates of the morphism associated with changing the source. *)
From CaTTExp.Facts Require Import TransportSourcePullback.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import PullbackConeComparison LaxCommaCellComponent LaxCommaTransport.
Local Abbreviation v := var.


(* This is the comma point used in the first-dimensional Cart/Before
   case of Kernel.Structures.transport. *)
Definition transport_comma_point E X p S_ a b r :=
  let P := pull_sg E S_ X p b in
  let W := gen P 0 in let e := gen P 1 in let z := gen P 2 in
  let v := var in
  let φ := gencoh [star; star; star; maps [v 0] (v 1); maps [v 0] (v 2);
    maps [v 1] (v 2); maps [v 1] (v 2);
    eqT (maps [v 0] (v 2)) (v 4) (thenm (v 0) (v 1) (v 2) (v 3) (v 5));
    cell To 0 (maps [v 1] (v 2)) (v 6) (v 5)]
    (arrv Cart Before (v 0) (v 2) (v 4) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)))
    [W; S_; X; z; thenm W E X e p; b; a; gen P 3; r] in
  [φ; thenm W S_ X z a; e; W].
