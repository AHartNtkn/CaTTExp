(* The target coordinate comparison under restriction (Def 19, §8). *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import TransportDirectedCoherences TransportSourcePullback UnaryArrowTransport.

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
