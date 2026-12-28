From CaTTExp Require Export T10.
Local Notation v := var.
Definition F2 o s := sg_ctx [el o s 8; carrier; el o s 8; carrier].       (* N = 17, F = 9..16, M = 8, G = 0..7 *)
Definition comma2 flip o s := star_comma_sg flip (v 17) (v 8) (Fam o s (vs 9 8)) None (v 8) (Fam o s (vs 0 8)) None.
(* cones (T, h : T → N, k : T → M, r : h ; F -> k ; G) *)
Definition an o s k := pulled (v (k + 2)) (v (k + 1)) (v (k + 20)) (Fam o s (vs (k + 12) 8)).
Definition bx o s k := pulled (v (k + 2)) (v k) (v (k + 11)) (Fam o s (vs (k + 3) 8)).
Definition rec1 (o : sign) : option nat := match o with Cocart => Some 2 | Cart => Some 3 end.
Definition cone k o s := [star_cell k (an o s 0) (bx o s 0) (rec1 o) [] match k with To => 2 | Eq => 4 end; field (maps [v 1] (v 10)) [Some 1]; field (maps [v 0] (v 18)) [Some 1]; carrier].
Definition ckl es := J (j_side (s_signature (Sg Last es))).
(* two cells and a cell ≡ between them *)
Definition cone3 o s := star_cell Eq (an o s 4) (bx o s 4) (rec1 o) [(v 3, v 2); (v 1, v 0)] 2 :: 
  star_cell To (an o s 2) (bx o s 2) (rec1 o) [] 2 :: star_cell To (an o s 0) (bx o s 0) (rec1 o) [] 2 :: tl (cone To o s).
Definition cone5 o s := star_cell Eq (an o s 8) (bx o s 8) (rec1 o) [(v 7, v 6); (v 5, v 4); (v 3, v 2); (v 1, v 0)] 2 :: 
  star_cell Eq (an o s 6) (bx o s 6) (rec1 o) [(v 5, v 4); (v 3, v 2)] 2 :: cone3 o s.
Definition ones_ok Γ P := map (fun t => T (Γ, t)) (one_mor (dir_of P) (entries P) (gens P)).
Definition tests := both (fun o s => ctxj (F2 o s) :: flat_map (fun es => [ctxj (sg_ctx es ++ F2 o s); ckl es]) [cone To o s; cone Eq o s; cone3 o s; cone5 o s])
  ++ both (fun o s => flat_map (fun es => mor_ok (F2 o s) (Sg Last es) ++ lift_ok (F2 o s) (Sg Last es)) [cone To o s; cone Eq o s; cone3 o s]).
