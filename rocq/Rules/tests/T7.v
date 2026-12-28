From CaTTExp Require Export T6.
Local Notation v := var.
Definition FC (o : sign) (s : side) := sg_ctx [el o s 8; carrier].   (* S = 8, E = 7 .. *)
Definition Fam0 o s k := Fam o s (vs k 8).
(* X over ⋆, z : S → X over F *)
Definition point_star o s : sg := Sg First [over_value (itself (v 18) (Fam0 o s 10)) None 4; field (maps [v 17] (v 8)) [None]; el o s 8; carrier].
Definition ck P := J (j_side (s_signature P)).
(* two points and an arrow r : z → z' over a map of families *)
Definition tests := [ctxj (FC Cocart After); ck (point_star Cocart After)] ++ allg (FC Cocart After) (point_star Cocart After) ++ allg (FC Cart Before) (point_star Cart Before)
 ++ mor_ok (FC Cocart After) (point_star Cocart After).
