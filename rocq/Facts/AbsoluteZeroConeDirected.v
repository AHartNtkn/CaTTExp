(* Directed component of a morphism from a concrete parallel cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax DirectedIdentityMove UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition prefix g X := parallel_sg g 1 X.

Local Definition dir_observation g X :=
  atom_of (absolute_parallel_first_ty g 1 X) [Some 1].

Definition directed_map_beta g W U X x y a b h ha hb (first : bool) :=
  let P := prefix g X in
  let n := if first then 1 else 2 in
  let t := if first then x else y in
  let u := if first then a else b in
  let hcomp := if first then ha else hb in
  let Q := part_at P [y;x;W] n in
  let args := if first then [h;U] else [ha;h;a;U] in
  glue (H1 W X) [carried_ Q args; thenm W U X h u; t]
    [(0,1,hcomp); (0,2,drop_ Q args)] 1 2.

Definition carried_arrow g W U X x y z a b h ha hb :=
  let es := entries (prefix g X) in
  carried self_pull Last es (dir_observation g X) [y;x;W] [b;a;U] [hb;ha;h]
    (one_mor Last es [y;x;W]) z.

Definition moved_arrow g W U X x y z a b h ha hb :=
  move_unary_arrow g W X x y (thenm W U X h a) (thenm W U X h b)
     (directed_map_beta g W U X x y a b h ha hb true)
     (directed_map_beta g W U X x y a b h ha hb false) z.

Local Definition carried_arrow_comparison_type g W U X x y z a b h ha hb :=
  unary_arrow_eq g W X (thenm W U X h a) (thenm W U X h b)
    (carried_arrow g W U X x y z a b h ha hb)
    (moved_arrow g W U X x y z a b h ha hb).

Local Definition path_triangle W X a b c p q :=
  glue (H1 W X) [a;b;c] [(0,1,p);(1,2,q)] 0 2.

Local Definition path_difference W X a b c p r :=
  glue (H1 W X) [a;b;c] [(0,1,p);(0,2,r)] 1 2.

Local Definition triangle_cancellation W X a b c p q r agreement :=
  let T := maps [v 0] (v 1) in
  let pts := [star;star;T;T;T] in
  let paths := [eqT T (v 2) (v 3);eqT T (v 3) (v 4);eqT T (v 2) (v 4)] in
  let eq_tail := eqT T (v 2) (v 4) in
  gencoh (pts ++ paths ++ [eqT eq_tail (v 7) (path_triangle (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))])
    (eqT (eqT T (v 3) (v 4)) (path_difference (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)) (v 6))
    [W;X;a;b;c;p;q;r;agreement].

Definition directed_map_beta_identity g W X x y (first : bool) :=
  let P := prefix g X in let es := entries P in
  let σ := [y;x;W] in let ones := one_mor Last es σ in
  let n := if first then 1 else 2 in let x0 := if first then x else y in
  let hcomp := nth (if first then 1 else 0) ones (v 0) in
  let Q := part_at P σ n in
  let args := if first then [id_ob W;W] else [nth 1 ones (v 0); id_ob W;x;W] in
  triangle_cancellation W X (carried_ Q args) (thenm W W X (id_ob W) x0) x0 hcomp
    (unit_l W X x0) (drop_ Q args) (drop_one Q).

Local Definition directed_arrow_identity_seed (side : side) W X x y z :=
  let g := gap_at side in
  let P := prefix g X in let es := entries P in
  let σ := [y;x;W] in let ones := one_mor Last es σ in
  let ha := nth 1 ones (v 0) in let hb := nth 0 ones (v 0) in let h := id_ob W in
  let q := carried_arrow g W W X x y z x y h ha hb in
  let q_id := one_at self_pull Last es (dir_observation g X) σ ones z in
  directed_identity_move side W X x y z
    (directed_map_beta g W W X x y x y h ha hb true)
    (directed_map_beta g W W X x y x y h ha hb false)
    (directed_map_beta_identity g W X x y true)
    (directed_map_beta_identity g W X x y false) q q_id.

Local Definition cone_directed_transport_from_seed side W U X x y z a b h ha hb seed :=
  let g := gap_at side in
  let P := prefix g X in
  con (ordinary_motive (eMor P [y;x;W]))
    (carried_arrow_comparison_type g (wk 6 W) (v 5) (wk 6 X) (wk 6 x) (wk 6 y) (wk 6 z)
      (v 4) (v 3) (v 2) (v 1) (v 0))
    seed [hb;ha;h;b;a;U].

Definition cone_directed_transport side W U X x y z a b h ha hb :=
  cone_directed_transport_from_seed side W U X x y z a b h ha hb
    (directed_arrow_identity_seed side W X x y z).

Local Definition longer_prefix g X := parallel_sg g 2 X.

Local Definition second_observation g X :=
  atom_of (absolute_parallel_second_ty g 1 X) [Some 1].

Definition carried_arrow_long g W U X x y q z a b r h ha hb hr :=
  let es := tl (entries (longer_prefix g X)) in
  carried self_pull Last es (second_observation g X) [q;y;x;W] [r;b;a;U] [hr;hb;ha;h]
    (one_mor Last es [q;y;x;W]) z.

Local Definition carried_prefix_drop_type g W U X x y q z a b r h ha hb hr :=
  unary_arrow_eq g W X (thenm W U X h a) (thenm W U X h b)
    (carried_arrow_long g W U X x y q z a b r h ha hb hr)
    (carried_arrow g W U X x y z a b h ha hb).

Local Definition directed_prefix_identity g W X x y q z :=
  let P := prefix g X in let S := tl (entries (longer_prefix g X)) in
  let σ := [y;x;W] in let τ := q :: σ in
  let ones := one_mor Last (entries P) σ in let ex := one_mor Last S τ in
  let h := id_ob W in let ha := nth 1 ones (v 0) in let hb := nth 0 ones (v 0) in
  let hr := nth 0 ex (v 0) in
  let short := carried_arrow g W W X x y z x y h ha hb in
  let long := carried_arrow_long g W W X x y q z x y q h ha hb hr in
  let L := one_at self_pull Last S (second_observation g X) τ ex z in
  let R := one_at self_pull Last (entries P) (dir_observation g X) σ ones z in
  let p := pre W h (Cel (view (unary_arrow g W X x y)) z) in
  glue (hom_of p) [long;term p;short] [(0,1,L);(2,1,R)] 0 2.

Definition carried_prefix_drop g W U X x y q z a b r h ha hb hr :=
  let P := Sg Last (tl (entries (longer_prefix g X))) in
  con (ordinary_motive (eMor P [q;y;x;W]))
    (carried_prefix_drop_type g (wk 8 W) (v 7) (wk 8 X) (wk 8 x) (wk 8 y) (wk 8 q) (wk 8 z)
      (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (directed_prefix_identity g W X x y q z) [hr;hb;ha;h;r;b;a;U].

Definition zero_cone_directed_beta (side : side) W X x y z t (first : bool) :=
  let g := gap_at side in
  let P := parallel_sg g 2 X in let U := gen P 0 in let σ := [t;z;y;x;W] in
  let h := lft P σ 0 in let ha := lft P σ 1 in let hb := lft P σ 2 in let hr := lft P σ 3 in
  let a := gen P 1 in let b := gen P 2 in let r := gen P 3 in
  let x0 := if first then z else t in
  let k := if first then 3 else 4 in
  let out := pre W h (Cel (view (unary_arrow g U X a b)) (gen P k)) in
  let carried_short := carried_arrow g W U X x y x0 a b h ha hb in
  let carried_actual := if first then carried_short else carried_arrow_long g W U X x y z t a b r h ha hb hr in
  let shifted := moved_arrow g W U X x y x0 a b h ha hb in
  let step := cone_directed_transport side W U X x y x0 a b h ha hb in
  if first then glue (hom_of out) [shifted;carried_short;term out] [(1,0,step);(1,2,lft P σ k)] 0 2
  else glue (hom_of out) [shifted;carried_short;carried_actual;term out]
    [(1,0,step); (2,1,carried_prefix_drop g W U X x y z t a b r h ha hb hr); (2,3,lft P σ k)] 0 3.

Definition zero_cone_context g := [star;star;maps [v 0] (v 1);maps [v 0] (v 1);
  unary_arrow g (v 0) (v 1) (v 2) (v 3);unary_arrow g (v 0) (v 1) (v 2) (v 3)].
