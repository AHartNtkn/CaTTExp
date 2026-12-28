From CaTTExp Require Import Named Decide.
Definition okc (t : tm) := match t with coh D A _ => coherent_b 30 D A | _ => false end.
Definition H0 := Hom (Some ([var 0; var 1; var 2], var 3)) 1 [].
Definition H1 := Hom (Some ([var 0; var 1; var 2], var 3)) 1 [(To, var 4, var 5)].
Definition H2 := Hom (Some ([var 0; var 1; var 2], var 3)) 1 [(To, var 4, var 5); (To, var 6, var 7)].
Definition H3 := Hom (Some ([var 0; var 1; var 2], var 3)) 1 [(To, var 4, var 5); (To, var 6, var 7);(To, var 8, var 9)].
Compute map okc [refl H2 (var 9); idt H2 (var 9); idt H0 (var 9); id_ob (var 3); arrow_of H1 (var 6) (var 6) (var 7); arrow_of (Hom None 0 []) (var 0) (var 1) (var 3)].
Definition f0 H m := Cel (with_face (upto m H) To (tgt H m) (var 20)) (var 21).
Definition b0 H m := Cel (with_face (upto m H) To (var 20) (src H m)) (var 21).
Compute map okc [term (cmp 0 (Cel H1 (var 9)) (f0 H1 0)); term (cmp 0 (Cel H2 (var 9)) (f0 H2 0)); term (pcmp 0 (b0 H3 0) (Cel H3 (var 9)));term (cmp 1 (Cel H3 (var 9)) (f0 H3 1));term (cmp 2 (Cel H3 (var 9)) (f0 H3 2)) ].
Definition ps : plugs := [Some ([var 30; var 31], var 32); None; Some ([], var 33)].
Compute map (fun H => okc (term (whisk ps None (Cel H (var 9))))) [H0;H1;H2;H3].
Compute map (fun H => okc (term (whisk ps (Some (Post [var 1] [var 2; var 3] (var 7) (var 8))) (Cel H (var 9))))) [H0;H1;H2].
Compute map (fun H => map (fun n => okc (term (at_arrow (the_I n) (Cel (set_gap n H) (var 9))))) [0;1;2]) [H0;H1;H2].
Compute okc (mv 1 H0 (var 9) (var 9) (var 9)(var 9) (var 9)(var 9)(var 9)).
Time Compute map (fun H => map (fun n => okc (term (at_arrow (the_I n) (Cel (set_gap n H) (var 9))))) [1]) [H3].
