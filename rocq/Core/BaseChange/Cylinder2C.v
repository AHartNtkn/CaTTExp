(* Maps out of the object D with two parallel arrows on W, and when two of them are equal. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.LaterInduction Core.BaseChange.FuseCongruent Core.BaseChange.Cylinder2 Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
(* The cell [σ] ; h ≡ [τ] for D depends only on the class of its components *)
Definition du_ a b i := if Nat.eqb i 0 then eqn (v 0) (v 6) (comp (v 0) (v 1) (v 2) (v 6) (v 11)) (v 7) a else eqn (v 0) (v 6) (comp (v 0) (v 1) (v 3) (v 6) (v 11)) (v 8) b.
Definition dK a x y := eqv (cl 0 6 7 8) (nicd a PY s6 t7 (v 11) (du_ x y)) (v (9 + a)).
Definition dtra a x y x' y' p q K := tr_ [v 0; v 6; comp (v 0) (v 1) (v 2) (v 6) (v 11); comp (v 0) (v 1) (v 3) (v 6) (v 11); iwd a PY s6 t7 (v 11); v 7; v 8; v (9 + a); x; y; x'; y'; p; q; K].
Definition DF_ x y K0 K1 := pf (Dfuse PY s6 t7 (v 11) (du_ x y) (fun a => if Nat.eqb a 0 then K0 else K1)).
Definition DFT := eq_ty DF.
Definition w0T := eq_ty (udv 0). Definition w1T := eq_ty (udv 1).
(* 16 u₀′, 17 p, 18 u₁′, 19 q, 20 21 K′, 22 23 r *)
Definition G1z := [w1T; eqv w1T (v 13) (v 18); dK 0 (v 16) (v 18); dK 1 (v 16) (v 18); eqv (dK 0 (v 12) (v 13)) (v 14) (dtra 0 (v 12) (v 13) (v 16) (v 18) (v 17) (v 19) (v 20)); eqv (dK 1 (v 12) (v 13)) (v 15) (dtra 1 (v 12) (v 13) (v 16) (v 18) (v 17) (v 19) (v 21))].
Definition GGl : list (Ty name) := MDl ++ [w0T; eqv w0T (v 12) (v 16)] ++ G1z.
Definition GGA := eqv DFT (DF_ (v 12) (v 13) (v 14) (v 15)) (DF_ (v 16) (v 18) (v 20) (v 21)).
(* stage 4: 16 K₁′ and c *)
Definition G4l := MDl ++ [dK 1 (v 12) (v 13); eqv (dK 1 (v 12) (v 13)) (v 15) (v 16)].
Definition G4A := eqv DFT (DF_ (v 12) (v 13) (v 14) (v 15)) (DF_ (v 12) (v 13) (v 14) (v 16)).
(* stage 3: 16 K₀′, 17 c, 18 K₁′, 19 c′ *)
Definition G3z := [dK 1 (v 12) (v 13); eqv (dK 1 (v 12) (v 13)) (v 15) (v 18)].
Definition G3l := MDl ++ [dK 0 (v 12) (v 13); eqv (dK 0 (v 12) (v 13)) (v 14) (v 16)] ++ G3z.
Definition G3A := eqv DFT (DF_ (v 12) (v 13) (v 14) (v 15)) (DF_ (v 12) (v 13) (v 16) (v 18)).
(* stage 2: 16 u₁′, 17 q, 18 19 K′, 20 21 r *)
Definition G2z := [dK 0 (v 12) (v 16); dK 1 (v 12) (v 16); eqv (dK 0 (v 12) (v 13)) (v 14) (dtra 0 (v 12) (v 13) (v 12) (v 16) (rf w0T (v 12)) (v 17) (v 18)); eqv (dK 1 (v 12) (v 13)) (v 15) (dtra 1 (v 12) (v 13) (v 12) (v 16) (rf w0T (v 12)) (v 17) (v 19))].
Definition G2l := MDl ++ [w1T; eqv w1T (v 13) (v 16)] ++ G2z.
Definition G2A := eqv DFT (DF_ (v 12) (v 13) (v 14) (v 15)) (DF_ (v 12) (v 16) (v 18) (v 19)).
(* over 0-15, 16 17 K′, 18 19 r *)
Definition G2b := let t a := dtra a (v 12) (v 13) (v 12) (v 13) (rf w0T (v 12)) (rf w1T (v 13)) (v (16 + a)) in MDl ++ [dK 0 (v 12) (v 13); dK 1 (v 12) (v 13); eqv (dK 0 (v 12) (v 13)) (v 14) (t 0); eqv (dK 1 (v 12) (v 13)) (v 15) (t 1)].
Definition deqc a := let C := eqv (cl 0 1 2 3) (v 4) (v 5) in let i := v (16 + a) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; C; C; C; eqv C (v 6) (v 7); eqv C (v 7) (v 8)] (eqv (cl 0 1 2 3) (v 4) (v 5)) (v 6) (v 8) [v 0; v 6; v 7; v 8; nicd a PY s6 t7 (v 11) (du_ (v 12) (v 13)); v (9 + a);
    v (14 + a); dtra a (v 12) (v 13) (v 12) (v 13) (rf w0T (v 12)) (rf w1T (v 13)) i; i; v (18 + a);
    trr [v 0; v 6; comp (v 0) (v 1) (v 2) (v 6) (v 11); comp (v 0) (v 1) (v 3) (v 6) (v 11); iwd a PY s6 t7 (v 11); v 7; v 8; v (9 + a); v 12; v 13; i]].
Lemma GG_ok : ok_ctx name T (ctx_of GGl). Proof. apply closed_sound. vmc. Qed.
Lemma GG4 : { t & ok_tm name T (ctx_of G4l) t G4A }.
Proof. refine (JL MDl (dK 1 (v 12) (v 13)) (v 15) [] G4A (rf DFT (DF_ (v 12) (v 13) (v 14) (v 15))) _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|apply ctm_sound; vmc]. Qed.
Lemma G4_ok : ok_ctx name T (ctx_of G4l). Proof. apply closed_sound; vmc. Qed.
Lemma GG3 : { t & ok_tm name T (ctx_of G3l) t G3A }.
Proof.
  destruct GG4 as [t4 h4]. refine (JL MDl (dK 0 (v 12) (v 13)) (v 14) G3z G3A t4 _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|].
  assert (e1 : jB MDl (dK 0 (v 12) (v 13)) (v 14) G3z = ctx_of G4l) by vmr. assert (e2 : jA MDl (dK 0 (v 12) (v 13)) (v 14) G3z G3A = G4A) by vmr. rewrite e1, e2. exact h4.
Qed.
Lemma deqc_ok : ok_tm name T (ctx_of G2b) (deqc 0) (eqv (dK 0 (v 12) (v 13)) (v 14) (v 16)) * ok_tm name T (ctx_of G2b) (deqc 1) (eqv (dK 1 (v 12) (v 13)) (v 15) (v 17)). Proof. split; apply ctm_sound; vmc. Qed.
Lemma GG2 : { t & ok_tm name T (ctx_of G2l) t G2A }.
Proof.
  destruct GG3 as [t3 h3]. refine (JL MDl w1T (v 13) G2z G2A (sub_ t3 (Row 0 17 ++ [deqc 0; v 17; deqc 1])) _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|].
  assert (e1 : jB MDl w1T (v 13) G2z = ctx_of G2b) by vmr. rewrite e1.
  apply (put_in _ (ctx_of G3l) _ _ G3A); [apply closed_sound; vmc|exact h3|vmc|vmr].
Qed.
Theorem dfuse_congruent : { t & ok_tm name T (ctx_of GGl) t GGA }.
Proof.
  destruct GG2 as [t2 h2]. refine (JL MDl w0T (v 12) G1z GGA t2 _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|].
  assert (e1 : jB MDl w0T (v 12) G1z = ctx_of G2l) by vmr. assert (e2 : jA MDl w0T (v 12) G1z GGA = G2A) by vmr. rewrite e1, e2. exact h2.
Qed.
