From CaTTExp Require Export Dbg.
Local Notation v := var.
Definition G (D : list ty) := tel_ctx D.
Definition tests := 
 [T (G [star;star], proj1 (v 1) (v 0)); T (G [star;star], proj2 (v 1) (v 0)); T (G [star;star], can (v 1) (v 0))] ++
 map (fun i => T (G [star], gen (core_sg (v 0)) i)) [0;1;2;3;4;5] ++
 map (fun h => fun _ => inl (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h)))) [0;1;2;3].
