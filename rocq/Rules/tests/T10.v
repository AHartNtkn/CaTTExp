From CaTTExp Require Export T9.
Local Notation v := var.
Definition with_self (es : list entry) : list entry := 
  let '(T, _) := cell_over es (v 0) (v 0) in let r := hd None (map (shortest es) (inputs (view (pT T)))) in over_cell (fst_ T) (snd_ T) r 2 :: es.
Definition arrow1 o s := with_self (arrow_star o s).                                        (* r ▹ El ≡ itself *)
Definition cell2 o s := let es := arrow1 o s in with_self (field (cell Eq (gap_at s) (cell To (gap_at s) (maps [v 25] (v 16)) (v 7) (v 7)) (v 2) (v 2)) [None] :: es).
Definition cell3 o s := let es := arrow1 o s in with_self (field (cell Eq (gap_at s) (maps [v 25] (v 16)) (v 7) (v 7)) [None] :: es).   (* z ≡ z *)
Definition cell4 o s := let es := cell2 o s in with_self (field (cell Eq (gap_at s) (cell Eq (gap_at s) (cell To (gap_at s) (maps [v 28] (v 19)) (v 10) (v 10)) (v 5) (v 5)) (v 2) (v 2)) [None] :: es).
Definition both {A} (f : sign -> side -> list A) := flat_map (fun '(o, s) => f o s) [(Cocart, After); (Cart, Before)].
Definition tests := both (fun o s => map (fun es => ctxj (sg_ctx es ++ FC o s)) [arrow1 o s; cell2 o s; cell3 o s; cell4 o s])
 ++ both (fun o s => map (fun es => ck (Sg First es)) [arrow1 o s; cell2 o s; cell3 o s; cell4 o s]).
