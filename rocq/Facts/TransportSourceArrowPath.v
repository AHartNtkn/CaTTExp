(* The directed compatibility before translating it to a comma morphism. *)
From CaTTExp.Facts Require Import PullbackPairProjection TransportSourcePullback.
From CaTTExp.Facts Require Import TransportDirectedCoherences TransportSourceEndpoint TransportSourceSquare
  FullStarCommaPoint FullStarDirectedSource FullStarDirectedComposition.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport PullbackSquareProjectionCompatibility.

Definition transport_source_arrow_path (v : sign) (s : side) (E X p S_ a b r W h : tm) : tm * tm * tm :=
  let P : nat -> tm := gen (pull_sg E S_ X p b) in
  let bh : tm := thenm W S_ X h b in
  let ah : tm := thenm W S_ X h a in
  let Q : nat -> tm := gen (pull_sg E W X p bh) in
  let M : tm := P 0 in let N : tm := Q 0 in
  let k : tm := pullback_source_map E S_ X p b W h in
  let eb : tm := pullback_source_total_comparison E S_ X p b W h in
  let db : tm := pullback_source_base_comparison E S_ X p b W h in
  let e : tm := P 1 in let e' : tm := Q 1 in let d : tm := P 2 in let d' : tm := Q 2 in
  let q : tm := thenm N W S_ d' h in
  let z : tm := thenm M E X e p in let z' : tm := thenm N E X e' p in
  let bZ : tm := source_square_total_beta N M E X k e e' p eb in
  let old_l : tm := thenm N M X k z in
  let old_r : tm := thenm N M X k (thenm M S_ X d a) in
  let mid_r : tm := thenm N S_ X q a in
  let new_r : tm := thenm N W X d' ah in
  let r0 : tm := base_end N M S_ X k d q db a in let s0 : tm := assoc N W S_ X d' h a in
  let bX : tm := source_change_last_endpoint E X p S_ a b W h in
  let old : tm := full_star_comma_point_arrow v s M S_ X d z b a (P 3) r in
  let restricted : tm := prefix_oriented v s N M X k z (thenm M S_ X d a) old in
  let mid : tm := move_oriented v s N X old_l old_r z' mid_r
    (reverse_map_equality N X old_l z' bZ) (reverse_map_equality N X old_r mid_r r0) restricted in
  let gp : tm := move_oriented v s N X old_l old_r z' new_r
    (reverse_map_equality N X old_l z' bZ) (reverse_map_equality N X old_r new_r bX) restricted in
  let move_out := fun t =>
    move_oriented v s N X z' mid_r z' new_r (reflT (maps [N] X) z') s0 t in
  let square : tm := changed_source_square N M S_ X k d b z (P 3) q db z' bZ in
  let sq' : tm := glue (H1 N X) [z'; thenm N W X d' bh; thenm N S_ X q b]
    [(0, 1, Q 3); (1, 2, assoc N W S_ X d' h b)] 0 2 in
  let sq_lift : tm := hd (var 0) (pullback_source_args E S_ X p b W h) in
  let agree : tm := PullbackSquareProjectionCompatibility.pullback_square_projection_compatibility E S_ X p b N e' q sq_lift in
  let compare : tm := source_square_compatibility N M E S_ X k e d p b (P 3) q e' sq_lift eb db agree in
  let from_square : tm := full_star_comma_point_arrow v s N S_ X q z' b a square r in
  let canonical : tm := full_star_comma_point_arrow v s N S_ X q z' b a sq' r in
  let rho : tm := prefix_oriented v s W S_ X h b a r in
  let answer : tm := full_star_comma_point_arrow v s N W X d' z' bh ah (Q 3) rho in
  let sh := wk 1 in
  let motion e u := projected_congruence (arrv v s N X z' mid_r)
    (arrv v s N X z' new_r) e
    (move_oriented v s (sh N) (sh X) (sh z') (sh mid_r) (sh z') (sh new_r)
      (sh (reflT (maps [N] X) z')) (sh s0) (var 0)) u in
  let edges : list (nat * nat * tm) :=
    [(0, 1, full_star_endpoint_motion v s N X old_l old_r z' mid_r new_r bZ r0 s0 restricted);
     (1, 2, motion mid from_square (full_star_change_source v s N M S_ X k d b a z (P 3) r q db z' bZ));
     (2, 3, motion from_square canonical (full_star_comma_square_congruence v s N S_ X q z' b a square sq' r compare));
     (3, 4, full_star_composite_source v s N W S_ X d' h b a z' (Q 3) r)] in
  (bZ, bX, glue (view (arrv v s N X z' new_r))
    [gp; move_out mid; move_out from_square; move_out canonical; answer] edges 0 4).
