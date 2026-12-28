From CaTTExp Require Export T4.
Local Notation v := var.
Definition all P := map (fun i => T ([], gen P i)) (seq 0 (sg_size P)).
Definition Gg := G [star;star; maps [v 0] (v 1)].
Definition allg Γ P := map (fun i => T (Γ, gen P i)) (seq 0 (sg_size P)).
Definition ltys Γ P s := map (fun i => T (Γ, lft P s i)) (seq 0 (sg_mor P)).
Definition tests := 
 all S_sg ++ [T (Gg, gap_map (v 2) (v 1) (v 0))] ++
 map (fun h => fun _ => inl (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h)))) [4;5].
