(* Uniqueness: two arrows of the base change with the same components are equal (`same_arrows` in SameArrows.v). *)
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
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints.
From CaTTExp Require Import Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderLadder Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2C.
From CaTTExp Require Import Core.BaseChange.Cylinder2U Core.BaseChange.EndsOnly Core.BaseChange.TwoArrowsF.
Definition dCc c : eq_ (K := name) := eqn D5 (v 1) (tm (cmp (mp D5 (v 0) dEE) dp)) (tm (cmp (mp D5 (v 3) dXX) di)) c.
Definition mD a := liv (jw a) (path (assoc dH jup dp) [pre_ dH jcl; turn (assoc dH jdn di)]).
Definition eD' c1 c2 C := path (post_ (dE' c1) dp) [dCc C; turn (post_ (dX' c2) di)].
Definition eK := path (assoc dH jup dp) [pre_ dH jcl; turn (assoc dH jdn di)].
Lemma eK_ok : ok_tm name T U2 (pf eK) FGd. Proof. apply ctm_sound. vmc. Qed.
Definition U2h := U2l ++ [eq_ty (dE' (v 0)); eq_ty (dX' (v 0)); eq_ty (dCc (v 0))].
Lemma U2h_ok : ok_ctx name T (ctx_of U2h). Proof. apply closed_sound. vmc. Qed.
Lemma eDh : ok_tm name T (ctx_of U2h) (pf (eD' (v 21) (v 22) (v 23))) FGd. Proof. apply ctm_sound. vmc. Qed.
Section At.
Context (c1 c2 C : Tm name) (h1 : ok_tm name T U2 c1 (eq_ty (dE' c1))) (h2 : ok_tm name T U2 c2 (eq_ty (dX' c2))) (h3 : ok_tm name T U2 C (eq_ty (dCc C))).
Lemma eD'_ok : ok_tm name T U2 (pf (eD' c1 c2 C)) FGd.
Proof.
  refine (puts _ _ (Row 0 21 ++ [c1; c2; C]) _ _ _ U2h_ok _ eDh _); [|vmr]. apply (args_known _ _ [21; 22; 23]); [vmc|].
  exact (ok_eq _ _ _ _ h1 ltac:(vmr), (ok_eq _ _ _ _ h2 ltac:(vmr), (ok_eq _ _ _ _ h3 ltac:(vmr), tt))).
Qed.
Lemma agree_ x y z z' : ok_tm name T U2 x (lsa (mD 0) (liv (jw 0) (eD' c1 c2 C))) -> ok_tm name T U2 y (lsb (mD 0) (liv (jw 0) (eD' c1 c2 C))) -> ok_tm name T U2 z (lsw (mD 0) (liv (jw 0) (eD' c1 c2 C)) x y) ->
  ok_tm name T U2 z' (lsw (mD 1) (liv (jw 1) (eD' c1 c2 C)) x y) -> { t & ok_tm name T U2 t (eqt_ eK (eD' c1 c2 C)) }.
Proof.
  intros a b c c'. destruct same_along_both as [t ht]. exists (sub_ t (Row 0 21 ++ [pf eK; pf (eD' c1 c2 C); x; y; z; z'])).
  refine (puts _ _ _ _ _ _ U2c_ok _ ht _); [|vmr]. apply (args_known _ _ [21; 22; 23; 24; 25; 26]); [vmc|].
  refine (ok_eq _ _ _ _ eK_ok _, (ok_eq _ _ _ _ eD'_ok _, (ok_eq _ _ _ _ a _, (ok_eq _ _ _ _ b _, (ok_eq _ _ _ _ c _, (ok_eq _ _ _ _ c' _, tt)))))); vmr.
Qed.
Lemma K_is w : ok_tm name T U2 w (eqt_ eK (eD' c1 c2 C)) -> { t & ok_tm name T U2 t (eqv (hom D5 jP) (tm dH) (tm (Th C))) }.
Proof.
  intros hw. destruct K_is_Th as [t ht]. exists (sub_ t (Row 0 21 ++ [c1; c2; C; w])).
  refine (puts _ _ _ _ _ _ U2g_ok _ ht _); [|vmr]. apply (args_known _ _ [21; 22; 23; 24]); [vmc|].
  refine (ok_eq _ _ _ _ h1 _, (ok_eq _ _ _ _ h2 _, (ok_eq _ _ _ _ h3 _, (ok_eq _ _ _ _ hw _, tt)))); vmr.
Qed.
Lemma conclude_ e : ok_tm name T U2 e (eqv (hom D5 jP) (tm dH) (tm (Th C))) -> sub_ C s11 = C -> { t & ok_tm name T U2 t (eqv (arr (hom (v 5) jP) (v 6) (v 7)) (v 11) (v 14)) }.
Proof.
  intros he hC. exists (sub_ z4_ (Row 0 21 ++ [C; e; sub_ e s11])). refine (puts _ _ _ _ _ _ U4_ok _ z4_ok _); [|vmr]. apply (args_known _ _ [21; 22; 23]); [vmc|].
  refine (ok_eq _ _ _ _ h3 _, (ok_eq _ _ _ _ he _, (ok_eq _ _ _ _ (puts _ _ _ _ _ _ U2_ok s11_ok he eq_refl) _, tt))); [vmr|vmr|].
  rewrite <- hC at 2. vmr.
Qed.
End At.
Lemma in_scope_ m : (forall t : Tm name, tm_in m t = true -> forall x, In x (tm_vars t) -> x < m) /\ (forall r : Sub name, sub_in m r = true -> forall x, In x (sub_vars r) -> x < m).
Proof.
  pose proof (syntax_ind name (fun _ => True) (fun t => tm_in m t = true -> forall x, In x (tm_vars t) -> x < m) (fun r => sub_in m r = true -> forall x, In x (sub_vars r) -> x < m)) as all.
  destruct all as [_ all]; try exact all; auto; intros; cbn [tm_in sub_in tm_vars sub_vars] in *; eauto.
  - destruct H0 as [<-|[]]. now apply Nat.ltb_lt.
  - destruct H0.
  - apply andb_prop in H1 as [p q]. apply in_app_or in H2 as [i|i]; eauto.
Qed.
(* a term over AL is not changed by s11 *)
Lemma s11_AL t : tm_in 11 t = true -> sub_ t s11 = t.
Proof.
  intros h. unfold sub_. transitivity (subst_tm t (ids 11)); [|exact (proj1 (proj2 (subst_ids 11)) t)].
  apply (proj1 (agree_on _ _)). intros x hx. pose proof (proj1 (in_scope_ 11) t h x hx) as lt. do 11 (destruct x as [|x]; [reflexivity|]). lia.
Qed.
