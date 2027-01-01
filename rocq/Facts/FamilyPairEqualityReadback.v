(* The κ-pair path after projecting both maps from the pullback. *)
From CaTTExp.Facts Require Import PullbackPairProjection DependentPairPaths.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import PullbackSquarePastingLaws PullbackSquareProjectionCompatibility UnaryArrowTransport.
Local Abbreviation v := var.


Definition family_pair_projection_path E S_ X p a W (z : tm) m n k :=
  let Q := gen (pull_sg E S_ X p a) in
  let l := Q 1 in let U := Q 0 in
  term (postc (Cel (view (eqm W U m n)) k) E l).

Definition family_pair_projection_comparison E S_ X p a W z m n c d k κ :=
  let Q := gen (pull_sg E S_ X p a) in
  let U := Q 0 in let r := Q 2 in
  let A := maps [W] U in
  let B := eqm (wk 1 W) (wk 1 S_)
    (thenm (wk 1 W) (wk 1 U) (wk 1 S_) (var 0) (wk 1 r)) (wk 1 z) in
  let A' := maps [W] E in
  let g := thenm W S_ X z a in
  let B' := eqm (wk 1 W) (wk 1 X)
    (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 g) in
  let '(f, b) := projected_family_map E S_ X p a W z m c in
  let '(h, b') := projected_family_map E S_ X p a W z n d in
  let k' := family_pair_projection_path E S_ X p a W z m n k in
  let c' := moved A B m c n k in
  let projected := snd (projected_family_map E S_ X p a W z n c') in
  let moved_raw := moved A' B' f b h k' in
  let C := B'[^ [h]] in
  let compare := projected_family_map_change E S_ X p a W z m c n k in
  let w := wk 1 in
  let compare' := projected_congruence (B[^ [n]]) C c'
    (snd (projected_family_map (w E) (w S_) (w X) (w p) (w a) (w W) (w z) (w n) (var 0))) d κ in
  glue (view C) [moved_raw; projected; b'] [(0, 1, compare); (1, 2, compare')] 0 2.

Local Definition posted W E X p u v z :=
  term (postc (Cel (view (eqm W E u v)) z) X p).
Local Definition chain := PullbackSquarePastingLaws.chain.

(* The two directions of the ordinary square-pasting comparison, after
   converting dependent movement to pasting on its left endpoint. *)
Local Definition beta_square_cancel (reverse : bool) W X a b z p c d same :=
  let v := var in
  let D := [star; star; maps [v 0] (v 1); maps [v 0] (v 1); maps [v 0] (v 1);
    eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
    eqm (v 0) (v 1) (v 2) (v 4);
    eqq (v 0) (v 1) (v 2) (v 4)
      (chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7)] in
  let T :=
    if reverse then
      eqq (v 0) (v 1) (v 2) (v 4)
        (glue (H1 (v 0) (v 1)) [v 2; v 3; v 4]
          [(1, 0, reverse_map_equality (v 0) (v 1) (v 2) (v 3) (v 5)); (1, 2, v 6)] 0 2) (v 7)
    else
      eqq (v 0) (v 1) (v 3) (v 4)
        (glue (H1 (v 0) (v 1)) [v 3; v 2; v 4] [(1, 0, v 5); (1, 2, v 7)] 0 2) (v 6) in
  gencoh D T [W; X; a; b; z; p; c; d; same].

Local Definition posted_reversal W E X p f e ε :=
  let v := var in
  let Δ := [star; star; star; maps [v 1] (v 2); maps [v 0] (v 1); maps [v 0] (v 1);
    eqm (v 0) (v 1) (v 4) (v 5)] in
  let l := thenm (v 0) (v 1) (v 2) (v 4) (v 3) in
  let r := thenm (v 0) (v 1) (v 2) (v 5) (v 3) in
  let forward := posted (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) in
  let back := reverse_map_equality (v 0) (v 1) (v 4) (v 5) (v 6) in
  gencoh Δ (eqq (v 0) (v 2) r l
    (posted (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) back)
    (reverse_map_equality (v 0) (v 2) l r forward)) [W; E; X; p; f; e; ε].

(* Turn the two compatible projected paths into a dependent pair comparison. *)
Definition family_pair_from_posted_square (reverse : bool) (A B : ty) W E X p g f e q c ε square :=
  let l := thenm W E X f p in let r := thenm W E X e p in
  let pε := posted W E X p f e ε in
  if reverse then
    let ε' := reverse_map_equality W E f e ε in
    let T := eqm W X l g in
    let reverse_post := reverse_map_equality W X l r pε in
    let pasted := moved_square_pasted W E X p g e f c ε' in
    let pasted' := glue (H1 W X) [l; r; g] [(1, 0, reverse_post); (1, 2, c)] 0 2 in
    let step := projected_congruence (eqm W X r l) T (posted W E X p e f ε')
      (glue (H1 (wk 1 W) (wk 1 X)) [wk 1 l; wk 1 r; wk 1 g]
        [(1, 0, var 0); (1, 2, wk 1 c)] 0 2)
      reverse_post (posted_reversal W E X p f e ε) in
    (ε', glue (view T) [moved A B e c f ε'; pasted; pasted'; q]
      [(0, 1, moved_square_projection W E X p g e f c ε'); (1, 2, step);
       (2, 3, beta_square_cancel true W X l r g pε c q square)] 0 3)
  else
    let T := eqm W X r g in
    (ε, glue (view T) [moved A B f q e ε; moved_square_pasted W E X p g f e q ε; c]
      [(0, 1, moved_square_projection W E X p g f e q ε);
       (1, 2, beta_square_cancel false W X l r g pε c q square)] 0 2).

Definition family_pair_projection_beta (reverse : bool) E S_ X p a W z e c :=
  let Q := gen (pull_sg E S_ X p a) in let U := Q 0 in
  let m := into_pull E S_ X p a W e z c in
  let args := [c; z; e; W] in
  let ε := cone_beta (pull_sg E S_ X p a) args 1 in
  let μ := cone_beta (pull_sg E S_ X p a) args 2 in
  let '(f, q) := projected_family_map E S_ X p a W z m μ in
  let g := thenm W S_ X z a in
  let square := PullbackSquareProjectionCompatibility.pullback_square_projection_compatibility E S_ X p a W e z c in
  let A := mapT W E in
  let B := PullbackPairProjection.family_condition W E X g p in
  family_pair_from_posted_square reverse A B W E X p g f e q c ε square.

Definition family_pair_complete_readback E S_ X p a W z m0 c0 m1 c1 k κ :=
  let M0 := into_pull E S_ X p a W m0 z c0 in
  let M1 := into_pull E S_ X p a W m1 z c1 in
  let C0 := cone_beta (pull_sg E S_ X p a) [c0; z; m0; W] 2 in
  let C1 := cone_beta (pull_sg E S_ X p a) [c1; z; m1; W] 2 in
  let '(f0, b0) := projected_family_map E S_ X p a W z M0 C0 in
  let '(f1, b1) := projected_family_map E S_ X p a W z M1 C1 in
  let '(e0, e0c) := family_pair_projection_beta true E S_ X p a W z m0 c0 in
  let '(e1, e1c) := family_pair_projection_beta false E S_ X p a W z m1 c1 in
  let e := family_pair_projection_path E S_ X p a W z M0 M1 k in
  let ec := family_pair_projection_comparison E S_ X p a W z M0 M1 C0 C1 k κ in
  let A := maps [W] E in
  let B := eqm (wk 1 W) (wk 1 X)
    (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 (thenm W S_ X z a)) in
  let k0 := composed_path A m0 f0 f1 e0 e in
  let kc0 := compose_dependent_comparisons A B m0 f0 f1 c0 b0 b1 e0 e e0c ec in
  let k1 := composed_path A m0 f1 m1 k0 e1 in
  let kc1 := compose_dependent_comparisons A B m0 f1 m1 c0 b1 c1 k0 e1 kc0 e1c in
  (k1, kc1).
