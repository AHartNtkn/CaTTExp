(* An arrow a → b into the base change P from its components α (in E), β (in X) and κ (over S), and its components computed. *)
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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues.
From CaTTExp Require Import Core.CoverPoints Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.AgreeAlong Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
Definition q1' (q0_ q1_ : trip) := stp [(0, G0); (1, G1); (2, G2); (1, G15); (3, G16)]
  [mk 0 3 M1 (fun g s => lp (g 0) [g 1; g 2]) q0_; mk 4 5 (S6) (fun g s => lp (tn (g 3)) [g 1; g 2; g 4]) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 3)) [tn (g 0); s 0; g 4]).
Lemma q1'_ok q0_ q1_ : tok OM M1 (lp ((G0)) [(G1); (G2)]) q0_ -> tok OM (S6) (lp (tn ((G15))) [(G1); (G2); (G16)]) q1_ -> tok OM (S6) (r1_) (q1' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold q1'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition q1 := q1' (lrf M1) (pS6).
Lemma q1_ok : tok OM (S6) (r1_) q1. Proof. exact (q1'_ok _ _ rM1 p6). Qed.
Definition q2' (q0_ q1_ q2_ : trip) := stp [(0, G0); (0, M1); (2, G3); (0, G13); (1, G15); (2, G16); (3, G17)]
  [mk 4 5 (S5) (fun g s => lp (tn (g 3)) [g 0; g 4]) q0_; mk 5 6 (S6) (fun g s => lp (tn (g 4)) [tn (g 0); g 1; g 5]) q1_; mk 6 7 (S7) (fun g s => lp (tn (g 5)) [g 2; g 6]) q2_]
  (fun g s => lp (s 0) [s 1; s 2]) (fun g s => lp (tn (g 3)) [g 1; g 2; g 6]).
Lemma q2'_ok q0_ q1_ q2_ : tok OM (S5) (lp (tn ((G13))) [(G0); (G15)]) q0_ -> tok OM (S6) (lp (tn ((G15))) [tn ((G0)); (M1); (G16)]) q1_ -> tok OM (S7) (lp (tn ((G16))) [(G3); (G17)]) q2_ -> tok OM (H1) (r2_) (q2' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold q2'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition q2 := q2' (pS5) (q1) (pS7).
Lemma q2_ok : tok OM (H1) (r2_) q2. Proof. exact (q2'_ok _ _ _ p5 q1_ok p7). Qed.
Definition q3' (q0_ q1_ q2_ q3_ : trip) := stp [(0, G4); (1, G5); (0, G17); (2, G18)]
  [mk 0 2 P6 (fun g s => lthn (g 0) (g 1)) q0_; mk 1 0 (S8) (fun g s => tn (g 0)) q1_; mk 4 3 (S9) (fun g s => lp (tn (g 3)) [tn (g 1); s 1; g 2]) q2_; mk 3 4 (S10) (fun g s => tn (s 2)) q3_]
  (fun g s => s 3) (fun g s => lp (tn (g 2)) [s 0; g 3]).
Lemma q3'_ok q0_ q1_ q2_ q3_ : tok OM P6 (lthn ((G4)) ((G5))) q0_ -> tok OM (S8) (tn ((G4))) q1_ -> tok OM (S9) (lp (tn ((G18))) [tn ((G5)); ((S8)); (G17)]) q2_ -> tok OM (S10) (tn (((S9)))) q3_ -> tok OM (S10) (r3_) (q3' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold q3'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition q3 := q3' (lrf P6) (pS8) (pS9) (pS10).
Lemma q3_ok : tok OM (S10) (r3_) q3. Proof. exact (q3'_ok _ _ _ _ rP6 p8 p9 p10). Qed.
Definition q4' (q0_ q1_ q2_ : trip) := stp [(0, G6); (0, G18); (1, G14)]
  [mk 1 0 (S2) (fun g s => tn (g 0)) q0_; mk 3 2 (S11) (fun g s => lp (tn (g 2)) [s 0; g 1]) q1_; mk 2 3 (S12) (fun g s => tn (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 1)) [g 0; g 2]).
Lemma q4'_ok q0_ q1_ q2_ : tok OM (S2) (tn ((G6))) q0_ -> tok OM (S11) (lp (tn ((G14))) [((S2)); (G18)]) q1_ -> tok OM (S12) (tn (((S11)))) q2_ -> tok OM (S12) (r4') (q4' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold q4'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition q4 := q4' (pS2) (pS11) (pS12).
Lemma q4_ok : tok OM (S12) (r4') q4. Proof. exact (q4'_ok _ _ _ p2 p11 p12). Qed.
Definition q5' (q0_ q1_ q2_ : trip) := stp [(0, P6); (1, G6); (0, G17); (1, G18); (2, G14)]
  [mk 0 2 M2 (fun g s => lthn (g 0) (g 1)) q0_; mk 3 4 (S10) (fun g s => lp (tn (g 2)) [g 0; g 3]) q1_; mk 4 5 (S12) (fun g s => lp (tn (g 3)) [g 1; g 4]) q2_]
  (fun g s => lthn (s 1) (s 2)) (fun g s => lp (tn (g 2)) [s 0; g 4]).
Lemma q5'_ok q0_ q1_ q2_ : tok OM M2 (lthn ((P6)) ((G6))) q0_ -> tok OM (S10) (lp (tn ((G17))) [(P6); (G18)]) q1_ -> tok OM (S12) (lp (tn ((G18))) [(G6); (G14)]) q2_ -> tok OM (H2) (r5_) (q5' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold q5'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition q5 := q5' (lrf M2) (q3) (q4).
Lemma q5_ok : tok OM (H2) (r5_) q5. Proof. exact (q5'_ok _ _ _ rM2 q3_ok q4_ok). Qed.
Definition q6a' (q0_ q1_ q2_ q3_ : trip) := stp [(0, S5); (1, S6); (2, S7); (3, S10); (4, S12)]
  [mk 0 3 H1 (fun g s => lp (g 0) [g 1; g 2]) q0_; mk 3 5 H2 (fun g s => lthn (g 3) (g 4)) q1_; mk 0 5 (S13) (fun g s => lp (g 0) [g 1; g 2; g 3; g 4]) q2_; mk 0 5 (S14) (fun g s => s 2) q3_]
  (fun g s => s 3) (fun g s => lthn (s 0) (s 1)).
Lemma q6a'_ok q0_ q1_ q2_ q3_ : tok OM H1 (lp ((S5)) [(S6); (S7)]) q0_ -> tok OM H2 (lthn ((S10)) ((S12))) q1_ -> tok OM (S13) (lp ((S5)) [(S6); (S7); (S10); (S12)]) q2_ -> tok OM (S14) (((S13))) q3_ -> tok OM (S14) (lthn H1 H2) (q6a' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold q6a'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition q6a := q6a' (lrf H1) (lrf H2) (pS13) (pS14).
Lemma q6a_ok : tok OM (S14) (lthn H1 H2) q6a. Proof. exact (q6a'_ok _ _ _ _ rH1 rH2 p13 p14). Qed.
Definition q6' (q0_ q1_ q2_ : trip) := stp [(0, M1); (1, G3); (2, M2); (0, G13); (2, G17); (3, G14)]
  [mk 4 5 H1 (fun g s => lp (tn (g 3)) [g 0; g 1; g 4]) q0_; mk 5 6 H2 (fun g s => lp (tn (g 4)) [g 2; g 5]) q1_; mk 4 6 (S14) (fun g s => lthn (s 0) (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 3)) [g 0; g 1; g 2; g 5]).
Lemma q6'_ok q0_ q1_ q2_ : tok OM H1 (lp (tn ((G13))) [(M1); (G3); (G17)]) q0_ -> tok OM H2 (lp (tn ((G17))) [(M2); (G14)]) q1_ -> tok OM (S14) (lthn ((H1)) ((H2))) q2_ -> tok OM (S14) (r6_) (q6' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold q6'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition q6 := q6' (q2) (q5) (q6a).
Lemma q6_ok : tok OM (S14) (r6_) q6. Proof. exact (q6'_ok _ _ _ q2_ok q5_ok q6a_ok). Qed.
Definition q7' (q0_ q1_ q2_ q3_ : trip) := stp [(0, G0); (1, G1); (2, G7); (3, G8)]
  [mk 0 2 M12 (fun g s => lthn (g 0) (g 1)) q0_; mk 2 4 A9 (fun g s => lthn (g 2) (g 3)) q1_; mk 1 2 (S0) (fun g s => g 1) q2_; mk 0 4 (S1) (fun g s => lp (g 0) [s 2; g 2; g 3]) q3_]
  (fun g s => s 3) (fun g s => lthn (s 0) (s 1)).
Lemma q7'_ok q0_ q1_ q2_ q3_ : tok OM M12 (lthn ((G0)) ((G1))) q0_ -> tok OM A9 (lthn ((G7)) ((G8))) q1_ -> tok OM (S0) ((G1)) q2_ -> tok OM (S1) (lp ((G0)) [((S0)); (G7); (G8)]) q3_ -> tok OM (S1) (r7_) (q7' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold q7'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition q7 := q7' (lrf M12) (lrf A9) (pS0) (pS1).
Lemma q7_ok : tok OM (S1) (r7_) q7. Proof. exact (q7'_ok _ _ _ _ rM12 rA9 p0 p1). Qed.
Definition q8' (q0_ q1_ q2_ q3_ q4_ : trip) := stp [(0, G5); (1, G6); (0, G9); (3, G10)]
  [mk 0 2 M56 (fun g s => lthn (g 0) (g 1)) q0_; mk 0 4 A11 (fun g s => lthn (g 2) (g 3)) q1_; mk 2 1 (S2) (fun g s => tn (g 1)) q2_; mk 1 0 (S3) (fun g s => tn (g 0)) q3_; mk 2 4 (S4) (fun g s => lp (s 2) [s 3; g 2; g 3]) q4_]
  (fun g s => s 4) (fun g s => lthn (tn (s 0)) (s 1)).
Lemma q8'_ok q0_ q1_ q2_ q3_ q4_ : tok OM M56 (lthn ((G5)) ((G6))) q0_ -> tok OM A11 (lthn ((G9)) ((G10))) q1_ -> tok OM (S2) (tn ((G6))) q2_ -> tok OM (S3) (tn ((G5))) q3_ -> tok OM (S4) (lp (((S2))) [((S3)); (G9); (G10)]) q4_ -> tok OM (S4) (r8_) (q8' q0_ q1_ q2_ q3_ q4_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_ h4_. unfold q8'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, (h4_, tt)))))|vmr|vmr|vmr]. Qed.
Definition q8 := q8' (lrf M56) (lrf A11) (pS2) (pS3) (pS4).
Lemma q8_ok : tok OM (S4) (r8_) q8. Proof. exact (q8'_ok _ _ _ _ _ rM56 rA11 p2 p3 p4). Qed.
Definition q9m' (q0_ : trip) := stp [(0, G4); (1, G5); (2, G6)]
  [mk 1 3 M56 (fun g s => lthn (g 1) (g 2)) q0_]
  (fun g s => lp (g 0) [g 1; g 2]) (fun g s => lthn (g 0) (s 0)).
Lemma q9m'_ok q0_ : tok OM M56 (lthn ((G5)) ((G6))) q0_ -> tok OM (M2) (lthn (G4) M56) (q9m' q0_).
Proof. destruct q0_ as [[? ?] ?]. intros h0_. unfold q9m'. apply stp_ok'; [vmr|vmr|knownv (h0_, tt)|vmr|vmr|vmr]. Qed.
Definition q9m := q9m' (lrf M56).
Lemma q9m_ok : tok OM (M2) (lthn (G4) M56) q9m. Proof. exact (q9m'_ok _ rM56). Qed.
Definition q9a' (q0_ q1_ q2_ : trip) := stp [(0, M12); (1, G2); (2, G3); (3, G4); (4, M56); (0, G13); (5, G14)]
  [mk 0 2 M1 (fun g s => lthn (g 0) (g 1)) q0_; mk 3 5 M2 (fun g s => lthn (g 3) (g 4)) q1_; mk 6 7 (S14) (fun g s => lp (tn (g 5)) [s 0; g 2; s 1; g 6]) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 5)) [g 0; g 1; g 2; g 3; g 4; g 6]).
Lemma q9a'_ok q0_ q1_ q2_ : tok OM M1 (lthn ((M12)) ((G2))) q0_ -> tok OM M2 (lthn ((G4)) ((M56))) q1_ -> tok OM (S14) (lp (tn ((G13))) [(M1); (G3); (M2); (G14)]) q2_ -> tok OM (S14) (r9a) (q9a' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold q9a'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition q9a := q9a' (lrf M1) (q9m) (q6).
Lemma q9a_ok : tok OM (S14) (r9a) q9a. Proof. exact (q9a'_ok _ _ _ rM1' q9m_ok q6_ok). Qed.
Definition q9c' (q0_ q1_ : trip) := stp [(0, M12); (1, G2); (2, G3); (3, G4); (4, M56); (0, G13); (5, G14)]
  [mk 1 4 CK (fun g s => lp (g 1) [g 2; g 3]) q0_; mk 6 7 (S14) (fun g s => lp (tn (g 5)) [g 0; g 1; g 2; g 3; g 4; g 6]) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 5)) [g 0; s 0; g 4; g 6]).
Lemma q9c'_ok q0_ q1_ : tok OM CK (lp ((G2)) [(G3); (G4)]) q0_ -> tok OM (S14) (lp (tn ((G13))) [(M12); (G2); (G3); (G4); (M56); (G14)]) q1_ -> tok OM (S14) (r9c) (q9c' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold q9c'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition q9c := q9c' (lrf CK) (q9a).
Lemma q9c_ok : tok OM (S14) (r9c) q9c. Proof. exact (q9c'_ok _ _ rCK q9a_ok). Qed.
Definition q9b' (q0_ q1_ q2_ q3_ : trip) := stp [(0, M12); (1, CK); (2, M56); (0, G13); (3, G14); (1, A9); (2, A11)]
  [mk 4 5 (S14) (fun g s => lp (tn (g 3)) [g 0; g 1; g 2; g 4]) q0_; mk 0 6 (S1) (fun g s => lthn (g 0) (g 5)) q1_; mk 3 7 (S4) (fun g s => lthn (tn (g 2)) (g 6)) q2_; mk 7 6 oK (fun g s => lp (tn (s 2)) [g 4; tn (s 0); tn (g 3); s 1]) q3_]
  (fun g s => s 3) (fun g s => lp (tn (g 6)) [tn (g 1); g 5]).
Lemma q9b'_ok q0_ q1_ q2_ q3_ : tok OM (S14) (lp (tn ((G13))) [(M12); (CK); (M56); (G14)]) q0_ -> tok OM (S1) (lthn ((M12)) ((A9))) q1_ -> tok OM (S4) (lthn (tn ((M56))) ((A11))) q2_ -> tok OM oK (lp (tn (((S4)))) [(G14); tn (((S14))); tn ((G13)); ((S1))]) q3_ -> tok OM (oK) (r9b) (q9b' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold q9b'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition q9b := q9b' (q9c) (q7) (q8) (pS15).
Lemma q9b_ok : tok OM (oK) (r9b) q9b. Proof. exact (q9b'_ok _ _ _ _ q9c_ok q7_ok q8_ok p15). Qed.
Definition qa_' (q0_ q1_ : trip) := stp [(0, G4); (1, G9); (0, G12)]
  [mk 1 0 (S8) (fun g s => tn (g 0)) q0_; mk 2 3 (S17) (fun g s => lp (tn (g 1)) [s 0; g 2]) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 1)) [tn (g 0); g 2]).
Lemma qa_'_ok q0_ q1_ : tok OM (S8) (tn ((G4))) q0_ -> tok OM (S17) (lp (tn ((G9))) [((S8)); (G12)]) q1_ -> tok OM (S17) (ra_) (qa_' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold qa_'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition qa_ := qa_' (pS8) (pS17).
Lemma qa__ok : tok OM (S17) (ra_) qa_. Proof. exact (qa_'_ok _ _ p8 p17). Qed.
Definition qb_' (q0_ q1_ : trip) := stp [(0, G3); (0, G11); (1, G12)]
  [mk 2 3 (S18) (fun g s => lp (tn (g 1)) [g 0; g 2]) q0_; mk 3 2 (S19) (fun g s => tn (s 0)) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 2)) [tn (g 0); g 1]).
Lemma qb_'_ok q0_ q1_ : tok OM (S18) (lp (tn ((G11))) [(G3); (G12)]) q0_ -> tok OM (S19) (tn (((S18)))) q1_ -> tok OM (S19) (rb_) (qb_' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold qb_'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition qb_ := qb_' (pS18) (pS19).
Lemma qb__ok : tok OM (S19) (rb_) qb_. Proof. exact (qb_'_ok _ _ p18 p19). Qed.
Definition qc_' (q0_ q1_ q2_ q3_ : trip) := stp [(0, G2); (1, G3); (2, G4); (0, G7); (3, G9); (1, G11); (2, G12)]
  [mk 0 3 CK (fun g s => lp (g 0) [g 1; g 2]) q0_; mk 4 6 (S16) (fun g s => lp (tn (g 3)) [g 0; g 5]) q1_; mk 5 7 (S17) (fun g s => lp (tn (g 4)) [tn (g 2); g 6]) q2_; mk 7 6 (S19) (fun g s => lp (tn (g 6)) [tn (g 1); g 5]) q3_]
  (fun g s => lp (s 2) [s 3; tn (s 1)]) (fun g s => lp (tn (g 4)) [tn (s 0); g 3]).
Lemma qc_'_ok q0_ q1_ q2_ q3_ : tok OM CK (lp ((G2)) [(G3); (G4)]) q0_ -> tok OM (S16) (lp (tn ((G7))) [(G2); (G11)]) q1_ -> tok OM (S17) (lp (tn ((G9))) [tn ((G4)); (G12)]) q2_ -> tok OM (S19) (lp (tn ((G12))) [tn ((G3)); (G11)]) q3_ -> tok OM (Nn) (rc') (qc_' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold qc_'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition qc_ := qc_' (lrf CK) (pS16) (qa_) (qb_).
Lemma qc__ok : tok OM (Nn) (rc') qc_. Proof. exact (qc_'_ok _ _ _ _ rCK p16 qa__ok qb__ok). Qed.
Definition qd_' (q0_ : trip) := stp [(0, G10); (0, S17); (2, S19); (3, tn (S16)); (4, G8)]
  [mk 0 4 Nn (fun g s => lp (g 1) [g 2; g 3]) q0_]
  (fun g s => lp (tn (g 0)) [s 0; g 4]) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4]).
Lemma qd_'_ok q0_ : tok OM Nn (lp ((S17)) [(S19); (tn (S16))]) q0_ -> tok OM (ld_) (oR) (qd_' q0_).
Proof. destruct q0_ as [[? ?] ?]. intros h0_. unfold qd_'. apply stp_ok'; [vmr|vmr|knownv (h0_, tt)|vmr|vmr|vmr]. Qed.
Definition qd_ := qd_' (lrf Nn).
Lemma qd__ok : tok OM (ld_) (oR) qd_. Proof. exact (qd_'_ok _ rNn). Qed.
Definition qe_' (q0_ q1_ q2_ q3_ : trip) := stp [(0, CK); (0, G7); (2, G8); (1, G9); (4, G10)]
  [mk 0 3 A9 (fun g s => lthn (g 1) (g 2)) q0_; mk 1 5 A11 (fun g s => lthn (g 3) (g 4)) q1_; mk 5 3 oK (fun g s => lp (tn (s 1)) [tn (g 0); s 0]) q2_; mk 4 2 Nn (fun g s => lp (tn (g 3)) [tn (g 0); g 1]) q3_]
  (fun g s => s 2) (fun g s => lp (tn (g 4)) [s 3; g 2]).
Lemma qe_'_ok q0_ q1_ q2_ q3_ : tok OM A9 (lthn ((G7)) ((G8))) q0_ -> tok OM A11 (lthn ((G9)) ((G10))) q1_ -> tok OM oK (lp (tn ((A11))) [tn ((CK)); (A9)]) q2_ -> tok OM Nn (lp (tn ((G9))) [tn ((CK)); (G7)]) q3_ -> tok OM (oK) (ld_) (qe_' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold qe_'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition qe_ := qe_' (lrf A9) (lrf A11) (q9b) (qc_).
Lemma qe__ok : tok OM (oK) (ld_) qe_. Proof. exact (qe_'_ok _ _ _ _ rA9 rA11 q9b_ok qc__ok). Qed.
Definition omega_' (q0_ q1_ : trip) := stp [(0, oR)]
  [mk 0 1 ld_ (fun g s => g 0) q0_; mk 0 1 oK (fun g s => s 0) q1_]
  (fun g s => s 1) (fun g s => g 0).
Lemma omega_'_ok q0_ q1_ : tok OM ld_ ((oR)) q0_ -> tok OM oK ((ld_)) q1_ -> tok OM (oK) (oR) (omega_' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold omega_'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition omega_ := omega_' (qd_) (qe_).
Lemma omega__ok : tok OM (oK) (oR) omega_. Proof. exact (omega_'_ok _ _ qd__ok qe__ok). Qed.
