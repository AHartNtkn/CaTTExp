From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import TransportSourcePullback.
From CaTTExp.Facts Require Import TransportDirectedCoherences.
From CaTTExp.Facts Require Import UnaryArrowTransport EndpointPathNormalForms.

Definition family_map_into_pull F W X a b (value : pair) :=
  let E := fam_total F in let p := fam_map F in
  let P := pull_sg E W X p b in let Q := pull_sg E W X p a in
  let args := [snd_ value; gen P 2; fst_ value; gen P 0] in
  (lft Q args 0, cone_beta Q args 2).

Definition restricted_family_map F W H X h a b (value : pair) :=
  let E := fam_total F in let p := fam_map F in
  let new_a := thenm W H X h a in let new_b := thenm W H X h b in
  let P := pull_sg E H X p b in let Q := pull_sg E W X p new_b in
  let M := gen P 0 in let N := gen Q 0 in
  let k := pullback_source_map E H X p b W h in
  let f := fst_ value in let c := snd_ value in
  let w := thenm N M E k f in
  let b0 := thenm N M H k (gen P 2) in
  let b1 := thenm N W H (gen Q 2) h in
  let b2 := thenm N W X (gen Q 2) new_a in
  let eq0 := pullback_source_base_comparison E H X p b W h in
  let old := thenm M H X (gen P 2) a in
  let rhs := thenm N M X k old in
  let left := thenm M E X f p in
  let r0 := base_end N M H X k (gen P 2) b1 eq0 a in
  let bX := glue (H1 N X) [rhs; thenm N H X b1 a; b2]
    [(0, 1, r0); (2, 1, assoc N W H X (gen Q 2) h a)] 0 2 in
  let over_ := three_endpoint_paths N X b2 rhs (thenm N M X k left) (thenm N E X w p)
    bX (wh N M X k left old c) (assoc3 N M E X k f p) in
  Pair (mapT N E)
    (eqT (mapT (wk 1 N) (wk 1 X)) (thenm (wk 1 N) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 b2))
    w over_.
