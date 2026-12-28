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
From CaTTExp Require Import Core.BaseChange.ThirdValue Core.BaseChange.MoveArrow.
(* The end of the calculation as a cell over the data of one end: the arrows are units, and the other end is the same *)
Definition Qel : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star] ++ qend 0.
Definition Qe := ctx_of Qel.
Lemma Qe_ok : ok_ctx name T Qe. Proof. apply closed_sound. vmc. Qed.
(* 0 W, 1 P, 2 E, 3 m, 4 a, 5 M : m ≡ a, 6 up, 7 e, 8 m ; up ≡ e, 9 a ; up ≡ e, 10 the first through M *)
Definition uM := eqn (v 0) (v 1) (v 3) (v 4) (v 5). Definition uup := mpv 1 2 6.
Definition uh f h := eqn (v 0) (v 2) (tm (cmp (mp (v 0) (v 1) (v f)) uup)) (v 7) (v h).
Definition Dul : list (Ty name) := [star; star; star; ob 0 1; ob 0 1; eq_ty uM; ob 1 2; ob 0 2; eq_ty (uh 3 8); eq_ty (uh 4 9); eqt_ (uh 3 8) (path (post_ uM uup) [uh 4 9])].
Definition u1 a b f := unit_ (hom (v a) (v b)) (v f).
Definition fill (x : led) := cohp Dul [] (lsph (lW x) (lS x) (ls x) (lt_ x)) (cdt (lW x) (lS x) (lr x) (ls x) (lt_ x)) (lr' x) (Row 0 11).
Definition fld W S r r' a b := let L := lde W S r r' a b (v 0) in lde W S r r' a b (fill L).
Definition ui f := aw (v 0) (v 1) (v f) (v f) (u1 0 1 f).
Definition uL := fld (v 0) (v 1) (u1 0 1 3) (u1 0 1 4) uM uM.
Definition uU f h := fld (v 0) (v 2) (ai (wh (ui f) uup)) (u1 0 2 7) (uh f h) (uh f h).
Definition uW := let L := uU 3 8 in let R := lp (lpo uL uup) [uU 4 9] in cohp Dul [] (lty L) (lw L) (ltr L R (v 10) (v 10)) (Row 0 11).
Lemma Du_ok : ok_ctx name T (ctx_of Dul). Proof. apply closed_sound. vmc. Qed.
Lemma uW_ok : ok_tm name T (ctx_of Dul) uW (lsw (uU 3 8) (lp (lpo uL uup) [uU 4 9]) (v 10) (v 10)). Proof. apply ctm_sound. vmc. Qed.
Definition aup := [v 5; jP; v 0; v 8; v 9; v 10; tm jup; v 6; pf (turn (qe 0)); pf (turn (qe' 0)); qhu 0]. Definition adn := [v 5; jP; v 3; v 8; v 9; v 10; tm jdn; v 7; pf (turn (qx 0)); pf (turn (qx' 0)); qhd 0].
Definition rQ := Row 0 17 ++ Row 6 11 ++ [unit_ (hom (v 5) jP) (v 8); unit_ (hom (v 5) jP) (v 9); sub_ (lw uL) aup; unit_ (hom (v 5) (v 0)) (v 6); unit_ (hom (v 5) (v 3)) (v 7);
  sub_ (lw (uU 3 8)) aup; sub_ (lw (uU 3 8)) adn; sub_ (lw (uU 4 9)) aup; sub_ (lw (uU 4 9)) adn; sub_ uW aup; sub_ uW adn].
Lemma rQ_ok : ok_sub name T Qe (list_sub rQ) QX. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* The cell c ≡ [the agreement of f with the point], from a cell between the ends of the two calculations *)
Definition RA f (ue ux : eq_ (K := name)) := ls (ARg (aw (v 5) jP f f (v 0)) (lde (v 5) (v 0) (v 0) (v 0) (turn ue) (turn ue) (v 0)) (lde (v 5) (v 3) (v 0) (v 0) (turn ux) (turn ux) (v 0))).
Definition tcg (x y : eq_ (K := name)) p := let X := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in let Y := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  under [star; star; ob 0 1; ob 0 1; eq_ty X; eq_ty X; eqt_ X Y] (eq_ty (turn X)) (pf (turn X)) (pf (turn Y)) [from x; to x; lhs x; rhs x; pf x; pf y; p].
Definition asq (m : map_ (K := name)) (he hx : eq_ (K := name)) := path (post_ he ep) [assoc m jup ep; pre_ m jcl; turn (assoc m jdn ei); turn (post_ hx ei)].
Definition asq_RA (m : map_ (K := name)) (he hx : eq_ (K := name)) : Tm name :=
  calc [(0, true, post_ he ep); (1, true, assoc m jup ep); (2, true, pre_ m jcl); (3, false, assoc m jdn ei); (4, false, post_ hx ei)]
   [(1, 0, post_ (turn he) ep, (fun g s => turn (g 0)), pstT he ep);
    (4, 5, post_ (turn hx) ei, (fun g s => turn (g 4)), pstT hx ei);
    (3, 2, pre_ m (turn jcl), (fun g s => turn (g 2)), preT m jcl)]
   (fun g s => path (g 0) [g 1; g 2; turn (g 3); turn (g 4)]) (fun g s => turn (path (turn (s 1)) [g 3; s 2; turn (g 1); s 0])).
Definition KtXD := ctx_of (PIe ++ [eqt_ (RA (tm em) hl6 hl7) (RA (v 9) hue hux)]).
Lemma KtXD_ok : ok_ctx name T KtXD. Proof. apply closed_sound. vmc. Qed.
Lemma k2_ok : ok_tm name T KtXD (asq_RA em hl6 hl7) (eqt_ lsF (turn (RA (tm em) hl6 hl7))). Proof. apply ctm_sound. vmc. Qed.
Lemma k4_ok : ok_tm name T KtXD (asq_RA hf_ hue hux) (eqt_ hsl (turn (RA (v 9) hue hux))). Proof. apply ctm_sound. vmc. Qed.
Definition KtX X := let a := RA (tm em) hl6 hl7 in let b := RA (v 9) hue hux in
  jne hc (turn b) hsl (jne hc (turn a) (turn b) (jne hc lsF (turn a) (ls_ (Row 0 5) hsg) (asq_RA em hl6 hl7)) (tcg a b X))
    (csp (from hsl) (to hsl) (lhs hsl) (rhs hsl) (pf hsl) (pf (turn b)) (asq_RA hf_ hue hux)).
Lemma KtX_ok : ok_tm name T KtXD (KtX (v 16)) (eqt_ hc hsl). Proof. apply ctm_sound. vmc. Qed.
(* the two ends of the calculation, over the data of one end, and over that of a point and a map *)
Definition Xa := sub_ (fst3 yM) rQ. Definition Xb := sub_ (snd3 yM) rQ.
Definition Xty := eqt_ (RA (v 8) (qe 0) (qx 0)) (RA (v 9) (qe' 0) (qx' 0)).
Lemma yM3 : ok_tm name T QX (fst3 yM) (lsa (ARg qi qU qD) (ARg qi' qU' qD')) * ok_tm name T QX (snd3 yM) (lsb (ARg qi qU qD) (ARg qi' qU' qD')).
Proof. pose proof yM_ok as h. unfold fst3, snd3. destruct yM as [[a b] c]. destruct h as [[da db] _]. exact (da, db). Qed.
Lemma Xa_ok : ok_tm name T Qe Xa Xty. Proof. destruct yM3 as [d _]. unfold Xa. generalize dependent (fst3 yM). intros t d. refine (puts _ _ _ _ _ _ QX_ok rQ_ok d _). clear d. vmr. Qed.
Lemma Xb_ok : ok_tm name T Qe Xb Xty. Proof. destruct yM3 as [_ d]. unfold Xb. generalize dependent (snd3 yM). intros t d. refine (puts _ _ _ _ _ _ QX_ok rQ_ok d _). clear d. vmr. Qed.
Definition aE := Row 0 8 ++ [tm em; v 9; pf hth; pf hl6; pf hl7; v 10; v 11; hv6; hv7].
Lemma aE_ok : ok_sub name T (ctx_of PIe) (list_sub aE) Qe. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Section X.
Context (X : Tm name) (hX : ok_tm name T Qe X Xty).
Definition XP := sub_ X aE.
Lemma XP_ok : ok_tm name T (ctx_of PIe) XP (eqt_ (RA (tm em) hl6 hl7) (RA (v 9) hue hux)).
Proof. refine (puts _ _ _ _ _ _ Qe_ok aE_ok hX _). vmr. Qed.
Lemma KtX_at x : ok_tm name T (ctx_of PIe) x (eqt_ (RA (tm em) hl6 hl7) (RA (v 9) hue hux)) -> ok_tm name T (ctx_of PIe) (KtX x) (eqt_ hc hsl).
Proof. intros d. exact (put_last (ctx_of PIe) _ x (KtX (v 16)) _ _ PIe_ok d KtXD_ok KtX_ok ltac:(vm_compute; reflexivity)). Qed.
End X.
