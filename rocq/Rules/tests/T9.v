From CaTTExp Require Export T6.
Local Notation v := var.
Definition s4 (o : sign) := gap_at After.
(* over Γ = (S, El S, ...): X over ⋆ with two operations a, b : S → X without values? every op needs a value *)
(* X = first carrier over ⋆ with two points over two families F0, F1 over S and an arrow between them *)
Definition Gam (o : sign) (s : side) := [star; star] ++ [].
Definition ff o s k := Fam o s (vs k 8).
(* A small universe of maps: context: El over the carrier N; the entry: points z : S → X over F, the arrow r : z → z, over (w, c) *)
Definition arrow_star (o : sign) (s : side) : list entry := 
  [field (cell To (gap_at s) (maps [v 22] (v 13)) (v 4) (v 4)) [None];
   over_value (itself (v 18) (Fam o s (vs 10 8))) None 4; field (maps [v 17] (v 8)) [None]; el o s 8; carrier].
Definition FC (o : sign) (s : side) := sg_ctx [el o s 8; carrier].
Definition ck P := J (j_side (s_signature P)).
(* the type of the pair (w, c), over the arrow entry *)
Definition T_of o s := cell_over (arrow_star o s) (v 0) (v 0).
Definition wT o s := pT (fst (T_of o s)).
Definition G1 o s := sg_ctx (arrow_star o s) ++ FC o s.
Definition tests := flat_map (fun '(o, s) => [ctxj (G1 o s); J (j_ty (G1 o s) (pT (fst (T_of o s)))); T (G1 o s, fst_ (fst (T_of o s))); J (j_ty (pT (fst (T_of o s)) :: G1 o s) (pS (fst (T_of o s))));
   T (G1 o s, snd_ (fst (T_of o s)))]) [(Cocart, After); (Cart, Before); (Cocart, Before); (Cart, After)].
