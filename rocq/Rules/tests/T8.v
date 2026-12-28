From CaTTExp Require Export Dbg.
Local Notation v := var.
Definition Gs := tel_ctx [star;star; mapT (v 0) (v 1); star; mapT (v 3) (v 0); mapT (v 3) (v 1); eqm (v 3) (v 1) (thenm (v 3) (v 0) (v 1) (v 4) (v 2)) (thenm (v 3) (v 1) (v 1) (v 5) (id_ob (v 1)))].
Definition E0 := v 6. Definition X0 := v 5. Definition p0 := v 4.
Definition σ0 := [v 0; v 1; v 2; v 3].
Definition P0 := pull_sg E0 X0 X0 p0 (id_ob X0).
Definition s0 := skipn 1 σ0. Definition es0 := skipn 1 (entries P0).
Definition ones0 := cone_ones es0 s0.
Definition lifts0 := map (lft P0 σ0) (rev (seq 0 3)) ++ map (gen P0) (rev (seq 0 3)).
Definition tests1 := [J (j_ctx Gs)] ++ map (fun t => T (Gs, t)) ([
  L_one (v 3) E0 X0 (v 2) p0 (carried_ (part_at P0 σ0 1) (skipn 2 ones0 ++ skipn 2 s0)) (carried_one (part_at P0 σ0 1));
  drop_one (part_at P0 σ0 1); drop_one (part_at P0 σ0 2);
  one_whisk (v 3) X0 (thenm (v 3) E0 X0 (v 2) p0) (thenm (v 3) X0 X0 (v 1) (id_ob X0)) (v 0);
  paste E0 X0 p0 σ0 (ones0 ++ s0); paste E0 X0 p0 σ0 lifts0;
  nat_paste E0 X0 p0 σ0 (ones0 ++ s0); nat_paste E0 X0 p0 σ0 lifts0 ]).
Definition El1 := tel_ctx [star;star; mapT (v 0) (v 1)].
Definition tests := map (fun t => T (El1, t)) (let E := v 2 in let X := v 1 in let p := v 0 in
 [self_m E X p; self_a E X p; self_e E X p; self_x E X p; self_i E X p; fst (self_pull E X p); snd (self_pull E X p)]).
