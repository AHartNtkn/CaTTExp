(* The notions that no rule mentions are well formed *)
From CaTTExp.Tests Require Export Common.
From CaTTExp.Facts Require Import VerticalGroupoidDatum.
Definition Y Γ A := J (j_ty Γ A).
Definition ob := G [star].
Definition arrow := G [star; star; maps [v 0] (v 1)].
Definition pr Γ (d : ty * (tm -> ty)) (d1 : ty * (tm -> ty)) := [Y Γ (fst d); Y (fst d :: Γ) (snd d1 (v 0))].
Definition okg Γ P := [signature_ok P; context_ok (sg_ctx (entries P) ++ Γ)].
Definition dsk := G [star; star; maps [v 0] (v 1); maps [v 0] (v 1); cell To 1 (maps [v 0] (v 1)) (v 2) (v 3)].
Definition FF := let o := Cocart in let s := After in sg_ctx [el o s; carrier; el o s; carrier].  (* X' = 8, F' = 0..7, X = 17, F = 9..16 *)
Example relative_truncation_inverse_equations X Y f s :
  snd (trunc_over 0 X Y f) s =
  [eqT (maps [X] X) (thenm X Y X f s) (id_ob X);
   eqT (maps [Y] Y) (thenm Y X Y s f) (id_ob Y)].
Proof. reflexivity. Qed.

Definition notions (_ : unit) : list test :=
  okg (G [star; maps [top] (v 0); maps [top] (v 0)]) (hom_sg (v 2) (v 1) (v 0)) ++ okg (G [star; star]) (functions_sg (v 1) (v 0)) ++ okg (G [star; star]) (sum_sg (v 1) (v 0))
  ++ okg (G [star; star; star; maps [v 0] (v 1); maps [v 0] (v 2)]) (pushout_sg (v 4) (v 3) (v 2) (v 1) (v 0)) ++ okg [] circle_sg ++ okg ob (streams_sg (v 0)) ++ okg [] (free_sg dsk)
  ++ okg ob (free_groupoid_sg (v 0))                                                                      (* 0-15 *)
  ++ flat_map (fun k => pr ob (grpd 1 k (v 0)) (grpd 1 k (v 1))) [1; 2; 3]                             (* 16-21 *)
  ++ flat_map (fun k => pr arrow (vertical_groupoid_datum 1 k (v 2) (v 1) (v 0))
      (vertical_groupoid_datum 1 k (v 3) (v 2) (v 1))) [0; 1]                            (* 22-25, ranks 1 and 2 *)
  ++ flat_map (fun m => pr ob (trunc 1 m (v 0)) (trunc 1 m (v 1))) [0; 1; 2; 3; 4]                    (* 26-35 *)
  ++ map (fun m => T ob (delta 1 m (v 0))) [0; 1; 2; 3; 4]                                           (* 36-40 *)
  ++ flat_map (fun m =>
      let A := fst (trunc_over m (v 2) (v 1) (v 0)) in
      Y arrow A :: map (Y (A :: arrow)) (firstn 1 (snd (trunc_over m (v 3) (v 2) (v 1)) (v 0)))) [0; 1; 2] (* 41-46 *)
  ++ (let t k := Cel (view (cell To 0 (maps [v (k + 3)] (v (k + 2))) (v (k + 1)) (v k))) (v 0) in
      let Γ := G [star; star; maps [v 0] (v 1); maps [v 0] (v 1); cell To 0 (maps [v 0] (v 1)) (v 2) (v 3)] in
      let t k := Cel (view (cell To 0 (maps [v (k + 4)] (v (k + 3))) (v (k + 2)) (v (k + 1)))) (v k) in pr Γ (pseudo (v 4) (t 0)) (pseudo (v 5) (t 1)))
  ++ (let Γ := maps [v 17] (v 8) :: FF in let f k := fib_map Cocart After (v (k + 18)) (v (k + 9)) (v k) (vs (k + 10) 8) (vs (k + 1) 8) in
      let A0 := nth 0 (fst (f 0 (v 0))) star in let A1 := nth 1 (fst (f 1 (v 0))) star in let A2 := nth 2 (fst (f 2 (v 1))) star in
      let A3 := snd (f 3 (v 2)) (v 0) in [Y Γ A0; Y (A0 :: Γ) A1; Y (A1 :: A0 :: Γ) A2; Y (A2 :: A1 :: A0 :: Γ) A3])
  ++ (let A := fst (trunc_over 0 (v 2) (v 1) (v 0)) in
      map (Y (A :: arrow)) (skipn 1 (snd (trunc_over 0 (v 3) (v 2) (v 1)) (v 0)))).
