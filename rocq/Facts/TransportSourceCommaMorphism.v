(* Convert the rebase equation to the directed component of a comma morphism. *)
From CaTTExp.Facts Require Import TransportSourcePullback FullStarCommaPoint.
From CaTTExp.Facts Require Import TransportSourceArrowPath.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport PullbackConeComparison LaxCommaTransport LaxCommaCellComponent
  DirectedArrowEquality.
Local Abbreviation v := var.


Local Definition coordinate_paste W U E X k u p e d drop beta :=
  let middle := thenm W U E k u in
  let i := PullbackConeComparison.projection_to_morphism W E e d middle drop beta in
  Lc W U E X k u p d e i drop.

Local Definition source_coordinate_type W U E X k u p e d drop beta :=
  let before_ := thenm W U X k (thenm U E X u p) in let after_ := thenm W E X e p in
  eqq W X before_ after_ (coordinate_paste W U E X k u p e d drop beta)
    (TransportSourceSquare.source_square_total_beta W U E X k u e p beta).

Local Definition total_parameters :=
  let v := var in
  [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 2] (v 3);
   maps [v 0] (v 2); maps [v 0] (v 2);
   eqm (v 0) (v 2) (v 8) (v 7);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 7)].

Local Definition source_coordinate_check W U E X k u p e d drop beta :=
  let v := var in
  gencoh total_parameters
    (source_coordinate_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; U; E; X; k; u; p; e; d; drop; beta].

Local Definition coordinate_span_check W X u v' w d p :=
  let v := var in
  let D := [star; star; maps [v 0] (v 1); maps [v 0] (v 1); maps [v 0] (v 1);
    eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 4)] in
  let q := PullbackConeComparison.projection_to_morphism (v 0) (v 1) (v 4) (v 2) (v 3) (v 5) (v 6) in
  gencoh D
    (eqq (v 0) (v 1) (v 3) (v 4) (span (mH (v 0) (v 1)) (v 2) (v 3) (v 4) q (v 5)) (v 6))
    [W; X; u; v'; w; d; p].

Local Definition restore_arrow_source W X a b a' b' p q p' q' old new h hp hq :=
  let v := var in
  let D := [star; star; maps [v 0] (v 1); maps [v 0] (v 1);
    maps [v 0] (v 1); maps [v 0] (v 1); eqm (v 0) (v 1) (v 2) (v 4);
    eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 2) (v 4);
    eqm (v 0) (v 1) (v 3) (v 5);
    unary_arrow 0 (v 0) (v 1) (v 2) (v 3);
    unary_arrow 0 (v 0) (v 1) (v 4) (v 5);
    unary_arrow_eq 0 (v 0) (v 1) (v 4) (v 5)
      (move_unary_arrow 0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (reverse_map_equality (v 0) (v 1) (v 2) (v 4) (v 6))
        (reverse_map_equality (v 0) (v 1) (v 3) (v 5) (v 7)) (v 10)) (v 11);
    eqq (v 0) (v 1) (v 2) (v 4) (v 8) (v 6); eqq (v 0) (v 1) (v 3) (v 5) (v 9) (v 7)] in
  gencoh D (unary_arrow_eq 0 (v 0) (v 1) (v 2) (v 3)
    (move_unary_arrow 0 (v 0) (v 1) (v 4) (v 5) (v 2) (v 3) (v 8) (v 9) (v 11)) (v 10))
    [W; X; a; b; a'; b'; p; q; p'; q'; old; new; h; hp; hq].

Definition transport_source_comma_morphism (E X p S_ a b r W h : tm) : list tm :=
  let P := gen (pull_sg E S_ X p b) in
  let M := P 0 in let e := P 1 in let d := P 2 in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let Q := gen (pull_sg E W X p bh) in
  let N := Q 0 in let e' := Q 1 in let d' := Q 2 in
  let rho := term (pre W h (Cel (view (unary_arrow 0 S_ X a b)) r)) in
  let J := comma_sg Cart Before E X p in
  let σ := full_star_comma_point Cart Before E X p W bh ah rho in
  let a0 := thenm M S_ X d a in let a1 := thenm N W X d' ah in
  let q := thenm N W S_ d' h in
  let k := pullback_source_map E S_ X p b W h in
  let eb := pullback_source_total_comparison E S_ X p b W h in
  let '(bZ, bX, path) := transport_source_arrow_path E X p S_ a b r W h in
  let D1 := part_at J σ 1 in let D2 := part_at J σ 2 in
  let c1 := carried_ D1 [k; M] in let d1 := drop_ D1 [k; M] in
  let i := PullbackConeComparison.projection_to_morphism N E e' c1 (thenm N M E k e) d1 eb in
  let c2 := carried_ D2 [i; k; e; M] in let d2 := drop_ D2 [i; k; e; M] in
  let j := PullbackConeComparison.projection_to_morphism N X a1 c2 (thenm N M X k a0) d2 bX in
  let L := Lc N M E X k e p c1 e' i d1 in
  let R := span (mH N X) c2 (thenm N M X k a0) a1 j d2 in
  let hz := source_coordinate_check N M E X k e p e' c1 d1 eb in
  let hx := coordinate_span_check N X c2 (thenm N M X k a0) a1 d2 bX in
  let z := thenm M E X e p in let z' := thenm N E X e' p in
  let phi := hd (var 0) (full_star_comma_point Cart Before E X p S_ b a r) in
  let phi' := hd (var 0) σ in
  let old := term (pre N k (Cel (view (unary_arrow 0 M X a0 z)) phi)) in
  let lower := restore_arrow_source N X
    (thenm N M X k a0) (thenm N M X k z) a1 z' bX bZ R L old phi' path hx hz in
  let moved := lax_comma_moved_arrow Cart Before E X p N e' a1 phi' M e a0 k i j in
  let carried := carried_ (part_at J σ 3) [j; i; k; a0; e; M] in
  let upper := lax_comma_natural_arrow Cart Before E X p N e' a1 phi' M e a0 k i j in
  let m := directed_arrow_equality_chain Cart Before N X (thenm N M X k z) (thenm N M X k a0)
    carried moved old upper lower in
  [m; j; i; k].
