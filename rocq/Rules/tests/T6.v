From CaTTExp Require Export T4.
Local Notation v := var.
Definition ltys Γ P s := map (fun i => T (Γ, lft P s i)) (seq 0 (sg_mor P)).
Definition allg Γ P := map (fun i => T (Γ, gen P i)) (seq 0 (sg_size P)).
Definition ctxj Γ := J (j_ctx Γ).
(* the telescope of (mor) for the generic structure of P: P over Γ, σ := gens *)
Definition tele_ok Γ E := match contracts_to Γ E with Some K => map J (premises K) ++ [ctxj (telescope K ++ Γ)] ++
   map (fun i => J (j_tm Γ (nth i (point_ K) (v 0)) ((nth i (telescope K) star)[^ skipn (S i) (point_ K)]))) (rev (seq 0 (length (telescope K)))) | None => [J (j_tm [] (v 0) star)] end.
Definition mor_ok Γ P := tele_ok Γ (eMor P (gens P)).
Definition lift_ok Γ P := tele_ok Γ (eLift P (gens P)).
Definition B1 := sig First 3 [carrier; proj (v 0); op_ (maps [v 1] (v 3)); over (v 2)].  (* X over B, d : A → X over w *)
Definition Bx := B1 [v 2; v 1; v 0].
Definition GB := G [star;star; maps [v 1] (v 0)].
Definition mon := sig First 0 [carrier; op_ (maps [] (v 0)); op_ (maps [v 0; v 0] (v 0));
   op_ (eqT (maps [v 0; v 0; v 0] (v 0)) (term (whisk [Some ([v 0; v 0], v 2); None] None (map_cel [v 0; v 0] (v 0) (v 2))))
     (term (whisk [None; Some ([v 0; v 0], v 2)] None (map_cel [v 0; v 0] (v 0) (v 2)))))] [].
Definition cells := sig First 1 [carrier; op_ (maps [v 0] (v 1)); op_ (maps [v 0] (v 1)); op_ (cell To 1 (maps [v 0] (v 1)) (v 2) (v 3)); op_ (cell To 1 (maps [v 0] (v 1)) (v 2) (v 3));
   op_ (cell To 1 (cell To 1 (maps [v 0] (v 1)) (v 2) (v 3)) (v 4) (v 5))] [v 0].
Definition listsg := sig First 1 [carrier; op_ (maps [v 0; tensor (v 1) (v 1)] (v 1))] [v 0].
Definition Gg := G [star;star; maps [v 0] (v 1)].
Definition tests := mor_ok [] nat_sg ++ lift_ok [] nat_sg ++ mor_ok [] mon ++ lift_ok [] mon ++ mor_ok [star] cells ++ mor_ok [star] listsg ++ allg GB Bx ++ mor_ok GB Bx ++ lift_ok GB Bx
 ++ lift_ok Gg (comma_sg Cocart After (v 2) (v 1) (v 0)) ++ mor_ok [star] (core_sg (v 0)).
