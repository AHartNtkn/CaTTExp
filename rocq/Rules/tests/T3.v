From CaTTExp Require Import Dbg.
Local Notation v := var.
Definition G (D : list ty) := tel_ctx D.
Definition go Γ t := sh 4 (check_ [] Γ t).
Definition ctx_ok Γ := sh 4 (run [] 400 [] (j_ctx Γ)).
Definition ty_ok Γ A := match ctx_ok Γ with Ok => sh 4 (run [] 400 Γ (j_ty Γ A)) | r => r end.
(* arrow *)
Definition Ga := G [star;star;star;star;star; maps [v 0;v 1; v 2] (v 3); maps [v 0;v 1; v 2] (v 3); cell To 1 (maps [v 0;v 1; v 2] (v 3)) (v 5) (v 6)].
Definition a0 := arr [v 7] [v 6; v 5] (v 4) [] (v 2) (v 1) (v 0).
Time Compute map (go Ga) (map a0 [0;1;2;3]).
(* j = 1 *)
Definition H1x := arr_hom [v 0] [v 1] (v 2) [(v 3, v 4)].
Definition G1 := G [star;star;star; maps [v 0; I_; v 1] (v 2); maps [v 0; I_; v 1] (v 2);
  ty_of (arr_end 1 H1x false); ty_of (arr_end 1 H1x true); ty_of (tens (the_I 1) H1x (v 5) (v 6))].
Compute ctx_ok G1.
Definition a1 := arr [v 7] [v 6] (v 5) [(v 4, v 3)] (v 2) (v 1) (v 0).
Time Compute map (go G1) (map a1 [0;1;2;3]).
Time Compute (let E := eArr [v 7] [v 6] (v 5) [(v 4, v 3)] (v 2) (v 1) (v 0) in let C := cell Eq 1 (wk_ty 4 (ty_of (arr_hom [v 7] [v 6] (v 5) [(v 4, v 3)]))) (wk 4 (a1 0)) (v 3) in
  let p := refl (arr_hom [v 7] [v 6] (v 5) [(v 4, v 3)]) (a1 0) in map (go G1) [con E C p [a1 3; a1 2; a1 1; a1 0]; conb E C p]).
(* residual *)
Definition Gr := G [star;star;star;star; maps [v 0;v 1; v 2] (v 3)].
Time Compute map (go Gr) (map (res true (v 4) (v 1) [v 3; v 2] (v 0)) [0;1]).
Time Compute map (go Gr) (map (res false (v 2) (v 1) [v 4; v 3] (v 0)) [0;1]).
Time Compute (let E := eRes true (v 4) (v 1) [v 3; v 2] (v 0) in let T := maps [v 3; v 2] (resid true (v 4) (v 1)) in let r := res true (v 4) (v 1) [v 3; v 2] (v 0) in
  let C := eqT (wk_ty 2 T) (wk 2 (r 0)) (v 1) in let p := reflT T (r 0) in map (go Gr) [con E C p [r 1; r 0]; conb E C p]).
(* eqv *)
Definition Go := G [star;star; maps [v 0] (v 1); maps [v 1] (v 0);maps [v 1] (v 0); eqT (maps [v 1] (v 1)) (thenm (v 1) (v 0) (v 1) (v 3) (v 2)) (id_ob (v 1));
   eqT (maps [v 0] (v 0)) (thenm (v 0) (v 1) (v 0) (v 2) (v 4)) (id_ob (v 0))].
Time Compute map (go Go) [inv false 0 star (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0); inv true 0 star (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)].
Definition mm := maps [v 0; v 1] (v 2).
Definition H0 := Hom (Some ([v 0; v 1], v 2)) 1 [].
Definition cc a b t := Cel (with_face H0 To a b) t.
Definition Gc := G [star;star;star; mm; mm; cell To 1 mm (v 3) (v 4); cell To 1 mm (v 4) (v 3);cell To 1 mm (v 4) (v 3);
   eq_ (with_face H0 To (v 4) (v 4)) (term (seqc (cc (v 4) (v 3) (v 6)) (cc (v 3) (v 4) (v 5)))) (idt H0 (v 4));
   eq_ (with_face H0 To (v 3) (v 3)) (term (seqc (cc (v 3) (v 4) (v 5)) (cc (v 4) (v 3) (v 7)))) (idt H0 (v 3))].
Definition e1 b := inv b 1 (maps [v 9; v 8] (v 7)) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Time Compute map (go Gc) [e1 false; e1 true].
(* core *)
Time Compute map (go (G [star;star])) [proj1 (v 1) (v 0); proj2 (v 1) (v 0); can (v 1) (v 0)].
Time Compute map (go (G [star])) (map (gen (core_sg (v 0))) [0;1;2;3;4;5]).
Time Compute map (fun h => (ctx_ok (fst (kernel_symbol h)), ty_ok (fst (kernel_symbol h)) (snd (kernel_symbol h)))) [0;1;2;3].
Time Compute map (fun h => (ctx_ok (fst (kernel_symbol h)), ty_ok (fst (kernel_symbol h)) (snd (kernel_symbol h)))) [4;5].
