(* Form the map and commuting square obtained by projecting a family map. *)
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import PostPathReflexivity PullbackSquarePastingLaws.

Definition projected_family_map E S_ X p a W z m c :=
  let P := pull_sg E S_ X p a in
  let U := gen P 0 in let l := gen P 1 in let r := gen P 2 in
  let left := thenm W U E m l in
  let right := thenm W U S_ m r in
  let left_base := thenm U E X l p in
  let right_base := thenm U S_ X r a in
  let left_assoc := thenm W U X m left_base in
  let right_assoc := thenm W U X m right_base in
  let source := thenm W E X left p in
  let dest := thenm W S_ X right a in
  let ending := thenm W S_ X z a in
  let square := glue (mH W X) [source; left_assoc; right_assoc; dest]
    [(0, 1, assoc3 W U E X m l p); (1, 2, wh W U X m left_base right_base (gen P 3));
     (3, 2, assoc3 W U S_ X m r a)] 0 3 in
  let compare := PullbackSquarePastingLaws.chain W X source dest ending square
    (term (postc (Cel (view (eqT (maps [W] S_) right z)) c) X a)) in
  (left, compare).

(* Congruence at a term written over one additional variable. The context
   for the argument of the outer path induction has its equality first. *)
Definition projected_congruence A B x body y e :=
  let at_x := body[! [x]] in
  let C := eqT (wk_ty 2 B) (wk 2 at_x) (wk 1 body) in
  con (path_from A x) C (reflT B at_x) [e; y].

Definition beta_moved A B x z :=
  conb (path_from A x) (under1 B) z.

Local Definition pair_projection_post W U E l m n k :=
  term (postc (Cel (view (eqT (maps [W] U) m n)) k) E l).

Local Definition family_condition W U S_ z leg :=
  eqT (maps [wk 1 W] (wk 1 S_))
    (thenm (wk 1 W) (wk 1 U) (wk 1 S_) (var 0) (wk 1 leg)) (wk 1 z).

Local Definition projected_family_map_change_point E S_ X p a W z m c :=
  let P := gen (pull_sg E S_ X p a) in
  let U := P 0 in let l := P 1 in let r := P 2 in
  let A := maps [W] U in let A' := maps [W] E in
  let B := family_condition W U S_ z r in
  let g := thenm W S_ X z a in
  let B' := family_condition W E X g p in
  let '(f, b) := projected_family_map E S_ X p a W z m c in
  let m0 := reflT A m in let f0 := reflT A' f in
  let fm := pair_projection_post W U E l m m m0 in
  let b0 := moved A' B' f b f fm in
  let b1 := moved A' B' f b f f0 in
  let cm := moved A B m c m m0 in
  let proj_M := projected_family_map E S_ X p a W z in
  let b2 := snd (proj_M m cm) in
  let b_type := B'[^ [f]] in
  let trans_post := projected_congruence (eqT A' f f) b_type fm
    (moved (wk_ty 1 A') (ren_ty (wk_in 1 1) B') (wk 1 f) (wk 1 b) (wk 1 f) (var 0))
    f0 (post_path_reflexivity W U E m l) in
  let trans_back := projected_congruence (B[^ [m]]) b_type cm
    (snd (projected_family_map (wk 1 E) (wk 1 S_) (wk 1 X) (wk 1 p) (wk 1 a)
      (wk 1 W) (wk 1 z) (wk 1 m) (var 0)))
    c (beta_moved A B m c) in
  glue (view b_type) [b0; b1; b; b2]
    [(0, 1, trans_post); (1, 2, beta_moved A' B' f b); (3, 2, trans_back)] 0 3.

Local Definition projected_family_map_change_motive E S_ X p a W z m c :=
  let P := gen (pull_sg E S_ X p a) in
  let U := P 0 in let l := P 1 in let r := P 2 in
  let A := maps [W] U in let A' := maps [W] E in
  let B := family_condition W U S_ z r in
  let g := thenm W S_ X z a in
  let B' := family_condition W E X g p in
  let '(f, b) := projected_family_map E S_ X p a W z m c in
  let w := wk 2 in let wt := wk_ty 2 in let wt' := ren_ty (wk_in 1 2) in
  let n' := var 1 in let k' := var 0 in
  let nf := thenm (w W) (w U) (w E) n' (w l) in
  let nk := pair_projection_post (w W) (w U) (w E) (w l) (w m) n' k' in
  let nc := moved (wt A) (wt' B) (w m) (w c) n' k' in
  let out := snd (projected_family_map (w E) (w S_) (w X) (w p) (w a) (w W) (w z) n' nc) in
  eqT ((wt' B')[^ [nf]]) (moved (wt A') (wt' B') (w f) (w b) nf nk) out.

Definition projected_family_map_change E S_ X p a W z m c n k :=
  let A := mapT W (gen (pull_sg E S_ X p a) 0) in
  con (path_from A m)
    (projected_family_map_change_motive E S_ X p a W z m c)
    (projected_family_map_change_point E S_ X p a W z m c) [k;n].
