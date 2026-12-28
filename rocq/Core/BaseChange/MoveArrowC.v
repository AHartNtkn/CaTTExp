(* An arrow of the base change moved along equations at its ends, with its components. *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.BaseChange.ThirdValue.
(* Both ways of using it: 28 the arrow λ′ : a → a′ is given (QB), or λ : m → m′ is (QF); 29 α, 30 β; 31 32 its components *)
Definition fld_ D l (L : led) := cohp D [] (lsph (lW L) (lS L) (ls L) (lt_ L)) (cdt (lW L) (lS L) (lr L) (ls L) (lt_ L)) (lr' L) l.
(* carrying an arrow back along M : s ≡ s′, N : t ≡ t′, r′ : s′ → t′ *)
Definition Dbk : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 3) (v 5); arr (ob 0 1) (v 4) (v 5)].
Definition bkM := eqn (v 0) (v 1) (v 2) (v 4) (v 6). Definition bkN := eqn (v 0) (v 1) (v 3) (v 5) (v 7).
Definition bkr := cdt (v 0) (v 1) (v 8) (turn bkM) (turn bkN).
Definition bkw := fld_ Dbk (Row 0 9) (lde (v 0) (v 1) bkr (v 8) bkM bkN (v 0)).
Definition fwr := cdt (v 0) (v 1) (v 8) bkM bkN.
(* the second component from the first through a ladder: 0-10 a ladder X from s, t, r to s′, t′, r′; 11 e, 12 s′ ≡ e, 13 e′, 14 t′ ≡ e′; 15 s ≡ e, 16 how it is the composite; 17 18 the same for t; 19 α : e → e′; 20 the ladder from r to α *)
Definition Div : list (Ty name) := let X := gl2 0 in let E0 i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in firstn 11 Dth ++ [ob 0 1; eq_ty (E0 5 11 12); ob 0 1; eq_ty (E0 7 13 14); eq_ty (E0 2 11 15); eqt_ (E0 2 11 15) (path (ls X) [E0 5 11 12]);
  eq_ty (E0 3 13 17); eqt_ (E0 3 13 17) (path (lt_ X) [E0 7 13 14]); arr (ob 0 1) (v 11) (v 13); lty (lde (v 0) (v 1) (v 4) (v 19) (E0 2 11 15) (E0 3 13 17) (v 20))].
Definition ivE i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
Definition ivU := lde (v 0) (v 1) (v 4) (v 19) (ivE 2 11 15) (ivE 3 13 17) (v 20).
Definition ivw := let L := lde (v 0) (v 1) (v 9) (v 19) (ivE 5 11 12) (ivE 7 13 14) (v 0) in cohp Div [10; 16; 18; 20] (lsph (lW L) (lS L) (ls L) (lt_ L)) (cdt (lW L) (lS L) (lr L) (ls L) (lt_ L)) (lr' L) (Row 0 21).
Definition ivV := lde (v 0) (v 1) (v 9) (v 19) (ivE 5 11 12) (ivE 7 13 14) ivw.
Definition ivc := let R := lp (gl2 0) [ivV] in cohp Div [] (lty ivU) (lw ivU) (ltr ivU R (v 16) (v 18)) (Row 0 21).
Lemma Div_ok : ok_ctx name T (ctx_of Div). Proof. apply closed_sound. vmc. Qed.
Lemma ivc_ok : ok_tm name T (ctx_of Div) ivw (lty ivV) * ok_tm name T (ctx_of Div) ivc (lsw ivU (lp (gl2 0) [ivV]) (v 16) (v 18)). Proof. split; apply ctm_sound; vmc. Qed.
Definition QEl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star] ++ qend 0 ++ qend 1.
Definition Ucm l (k u : nat) (q : nat -> eq_ (K := name)) (h : map_ (K := name)) := lde (v 5) (cod_ h) (ai (wh l h)) (v k) (turn (q 0)) (turn (q 1)) (v u).
Definition bl := aw (v 5) jP (v 9) (v 20) (v 28). Definition fl := aw (v 5) jP (v 8) (v 19) (v 28).
Definition QBl := QEl ++ [arr (hom (v 5) jP) (v 9) (v 20); arr (hom (v 5) (v 0)) (v 6) (v 17); arr (hom (v 5) (v 3)) (v 7) (v 18); lty (Ucm bl 29 31 qe' jup); lty (Ucm bl 30 32 qx' jdn)].
Definition QFl := QEl ++ [arr (hom (v 5) jP) (v 8) (v 19); arr (hom (v 5) (v 0)) (v 6) (v 17); arr (hom (v 5) (v 3)) (v 7) (v 18); lty (Ucm fl 29 31 qe jup); lty (Ucm fl 30 32 qx jdn)].
Lemma QB_ok : ok_ctx name T (ctx_of QBl). Proof. apply closed_sound. vmc. Qed.
Lemma QF_ok : ok_ctx name T (ctx_of QFl). Proof. apply closed_sound. vmc. Qed.
(* λ from λ′ *)
Definition abk := [v 5; jP; v 8; v 19; v 9; v 20; v 10; v 21; v 28].
Definition lm := sub_ bkr abk. Definition Lb := lde (v 5) jP lm (v 28) (qM 0) (qM 1) (sub_ bkw abk).
Definition rf_ (x : led) := refl_ n_cell (lty x) (lw x).
Definition cmU (x R : led) wa wb := lde (lW x) (lS x) (lr x) (lr' x) (ls x) (lt_ x) (ltr x R wa wb).
Definition lmi := aw (v 5) jP (v 8) (v 19) lm.
Definition bU := cmU (Ucm lmi 29 0 qe jup) (lp (lpo Lb jup) [Ucm bl 29 31 qe' jup]) (qhu 0) (qhu 1).
Definition bD := cmU (Ucm lmi 30 0 qx jdn) (lp (lpo Lb jdn) [Ucm bl 30 32 qx' jdn]) (qhd 0) (qhd 1).
Definition sB := Row 0 28 ++ [lm; v 28; lw Lb; v 29; v 30; lw bU; lw bD; v 31; v 32; rf_ bU; rf_ bD].
Lemma sB_ok : ok_sub name T (ctx_of QBl) (list_sub sB) QX. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* λ′ from λ *)
Definition afw := [v 5; jP; v 8; v 19; v 9; v 20; v 10; v 21; v 28].
Definition l0 := cdt (v 5) jP (v 28) (qM 0) (qM 1). Definition Lf := lde (v 5) jP (v 28) l0 (qM 0) (qM 1) (refl_ n_cell (arr (hom (v 5) jP) (v 9) (v 20)) l0).
Definition l0i := aw (v 5) jP (v 9) (v 20) l0.
Definition aiv (X U : led) (g h : eq_ (K := name)) z z' := xa X ++ [rhs g; pf g; rhs h; pf h; pf (ls U); z; pf (lt_ U); z'; lr' U; lw U].
Definition vU := aiv (lpo Lf jup) (Ucm fl 29 31 qe jup) (turn (qe' 0)) (turn (qe' 1)) (qhu 0) (qhu 1).
Definition vD := aiv (lpo Lf jdn) (Ucm fl 30 32 qx jdn) (turn (qx' 0)) (turn (qx' 1)) (qhd 0) (qhd 1).
Definition sF := Row 0 28 ++ [v 28; l0; lw Lf; v 29; v 30; v 31; v 32; sub_ ivw vU; sub_ ivw vD; sub_ ivc vU; sub_ ivc vD].
Lemma sF_ok : ok_sub name T (ctx_of QFl) (list_sub sF) QX. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
