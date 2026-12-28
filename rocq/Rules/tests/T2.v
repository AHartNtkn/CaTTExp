From CaTTExp Require Import Dbg.
Local Notation v := var.
Definition G (D : list ty) := tel_ctx D.
Definition go := check_ [].
Definition gens := Structures.gens. Time Compute go [] I_.
Time Compute map (go []) [Iend false; Iend true; Iarr; top; bang top; N_; zero; suc].
Time Compute go (G [star;star]) (gen (tensor_sg (v 0) (v 1)) 1).
Time Compute map (go (G [star;star])) (map (gen (times_sg (v 0) (v 1))) [0;1;2;3]).
Time Compute map (go (G [star; maps [v 0] (v 0)])) [lft (Sg First [field (maps [var 0] (var 0)) [Some 1]; carrier]) [v 0; v 1] 0;lft (Sg First [field (maps [var 0] (var 0)) [Some 1]; carrier]) [v 0; v 1] 1].
Definition PB := pull_sg (v 0) (v 1) (v 2) (v 3) (v 4).
Definition Gp := G [star;star;star;maps [v 0] (v 2);maps [v 1] (v 2)].
Definition PBi := pull_sg (v 4) (v 3) (v 2) (v 1) (v 0).
Time Compute map (go Gp) (map (gen PBi) [0;1;2;3]).
Time Compute map (go Gp) (map (lft PBi (gens PBi)) [0;1;2;3]).

Time Compute map (go (G [star; star; star; maps [v 0] (v 1); maps [v 1] (v 2)])) [term (pre (v 4) (v 1) (map_cel [v 3] (v 2) (v 0)))].
Definition Ge := G [star;star;maps [v 0] (v 1)]. (* E X p = 2 1 0 *)
Time Compute map (go Ge) (map (comma Cocart After (v 2) (v 1) (v 0)) [0;1;2;3]).
Time Compute map (go Ge) (map (comma Cart Before (v 2) (v 1) (v 0)) [0;1;2;3]).
Definition fibs s o := sg_ctx [el s o 8; carrier].
Time Compute map (fun p => sh 4 (run [] 400 [] (j_ctx (fibs (fst p) (snd p))))) [(Cocart,After);(Cocart,Before);(Cart,After);(Cart,Before)].
