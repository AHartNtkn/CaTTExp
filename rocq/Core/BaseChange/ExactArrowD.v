(* Existence: an arrow of the base change with exactly the given components (`exact_arrow` in ExactArrow.v). *)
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
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow Core.BaseChange.ThirdChoice Core.BaseChange.MoveArrowA Core.BaseChange.MoveArrow.
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly Core.BaseChange.ExactArrowC Core.BaseChange.MoveArrowEnds.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* The steps for ladders over any context; the frame W S s t r s′ t′ r′ is the same for all of them *)
Ltac kn l := match l with (?a, ?r) => refine (ok_eq _ _ _ _ a _, _); [vmr|kn r] | tt => exact tt end.
Section Gen.
Context (G : Ctx name) (W S s t r s' t' r' : Tm name).
Let L i j w := lde W S r r' (eqn W S s s' i) (eqn W S t t' j) w.
Context (dW : ok_tm name T G W star) (dS : ok_tm name T G S star) (ds : ok_tm name T G s (hom W S)) (dt : ok_tm name T G t (hom W S)) (dr : ok_tm name T G r (arr (hom W S) s t))
  (ds' : ok_tm name T G s' (hom W S)) (dt' : ok_tm name T G t' (hom W S)) (dr' : ok_tm name T G r' (arr (hom W S) s' t')).
Definition okl i j w := (ok_tm name T G i (eqv (hom W S) s s') * ok_tm name T G j (eqv (hom W S) t t') * ok_tm name T G w (lty (L i j w)))%type.
Definition fr_ i j w := [W; S; s; t; r; s'; i; t'; j; r'; w].
Lemma bk_ i j w i' j' w' a b c : okl i j w -> okl i' j' w' -> tok G (L i j w) (L i' j' w') (a, b, c) ->
  tok G (L i' j' w') (L i j w) (inv2 (ls (L i j w)) (ls (L i' j' w')) a, inv2 (lt_ (L i j w)) (lt_ (L i' j' w')) b, sub_ rvw (fr_ i j w ++ [i'; a; j'; b; w'; c])).
Proof.
  intros [[h1 h2] h3] [[k1 k2] k3] [[da db] dc]. assert (o : ok_sub name T G (list_sub (fr_ i j w ++ [i'; a; j'; b; w'; c])) (ctx_of Drv)).
  { apply (args_known _ _ (seq 0 17)); [vmr|]. kn (dW, (dS, (ds, (dt, (dr, (ds', (h1, (dt', (h2, (dr', (h3, (k1, (da, (k2, (db, (k3, (dc, tt))))))))))))))))). }
  repeat split; [| |refine (puts _ _ _ _ _ _ Drv_ok o rvw_ok _); vmr].
  - refine (puts _ _ [W; S; s; s'; i; i'; a] _ _ _ Dcsp_ok _ csp_ok _); [apply (args_known _ _ (seq 0 7)); [vmr|]; kn (dW, (dS, (ds, (ds', (h1, (k1, (da, tt)))))))|vmr].
  - refine (puts _ _ [W; S; t; t'; j; j'; b] _ _ _ Dcsp_ok _ csp_ok _); [apply (args_known _ _ (seq 0 7)); [vmr|]; kn (dW, (dS, (dt, (dt', (h2, (k2, (db, tt)))))))|vmr].
Qed.
Lemma tc_ i j w i1 j1 w1 i2 j2 w2 a b c a' b' c' : okl i j w -> okl i1 j1 w1 -> okl i2 j2 w2 -> tok G (L i j w) (L i1 j1 w1) (a, b, c) -> tok G (L i1 j1 w1) (L i2 j2 w2) (a', b', c') ->
  {x : Tm name & {y : Tm name & {z : Tm name & tok G (L i j w) (L i2 j2 w2) (x, y, z)}}}.
Proof.
  intros [[h1 h2] h3] [[k1 k2] k3] [[l1 l2] l3] [[da db] dc] [[da' db'] dc']. set (l := fr_ i j w ++ [i1; a; j1; b; w1; c; i2; a'; j2; b'; w2; c']).
  assert (o : ok_sub name T G (list_sub l) (ctx_of Dtc)).
  { apply (args_known _ _ (seq 0 23)); [vmr|]. unfold l. kn (dW, (dS, (ds, (dt, (dr, (ds', (h1, (dt', (h2, (dr', (h3, (k1, (da, (k2, (db, (k3, (dc, (l1, (da', (l2, (db', (l3, (dc', tt))))))))))))))))))))))). }
  assert (q : ok_tm name T (ctx_of Dtc) (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) (lsa lK (lR 17 19 21)) * ok_tm name T (ctx_of Dtc) (jnF (v 8) (v 13) (v 19) (v 14) (v 20)) (lsb lK (lR 17 19 21))) by (split; apply ctm_sound; vmc).
  destruct q as [qa qb]. exists (sub_ (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) l), (sub_ (jnF (v 8) (v 13) (v 19) (v 14) (v 20)) l), (sub_ tcw l). repeat split.
  - refine (puts _ _ _ _ _ _ Dtc_ok o qa _). vmr.
  - refine (puts _ _ _ _ _ _ Dtc_ok o qb _). vmr.
  - refine (puts _ _ _ _ _ _ Dtc_ok o tcw_ok _). vmr.
Qed.
Lemma asm k1 k2 kw p1 p2 pw m1 m2 mw o1 o2 ow a b c z z' x y zx zy cB x0 y0 zx0 zy0 cF a0 b0 : okl k1 k2 kw -> okl p1 p2 pw -> okl m1 m2 mw -> okl o1 o2 ow ->
  let e i := eqn W S s s' i in let e' i := eqn W S t t' i in
  tok G (L k1 k2 kw) (L p1 p2 pw) (a, b, c) -> ok_tm name T G z (eqt_ (e m1) (e k1)) -> ok_tm name T G z' (eqt_ (e' m2) (e' k2)) ->
  tok G (L m1 m2 mw) (L p1 p2 pw) (x, y, cB) -> ok_tm name T G zx (eqv (eqt_ (e m1) (e p1)) x (jne (e m1) (e k1) (e p1) z a)) -> ok_tm name T G zy (eqv (eqt_ (e' m2) (e' p2)) y (jne (e' m2) (e' k2) (e' p2) z' b)) ->
  ok_tm name T G a0 (eqt_ (e k1) (e o1)) -> ok_tm name T G b0 (eqt_ (e' k2) (e' o2)) ->
  tok G (L m1 m2 mw) (L o1 o2 ow) (x0, y0, cF) -> ok_tm name T G zx0 (eqv (eqt_ (e m1) (e o1)) x0 (jne (e m1) (e k1) (e o1) z a0)) -> ok_tm name T G zy0 (eqv (eqt_ (e' m2) (e' o2)) y0 (jne (e' m2) (e' k2) (e' o2) z' b0)) ->
  {w : Tm name & ok_tm name T G w (lsw (L k1 k2 kw) (L o1 o2 ow) a0 b0)}.
Proof.
  intros hk hp hm ho e e' [[da db] dc] dz dz' [[dx dy] dB] dzx dzy da0 db0 hF dzx0 dzy0. pose proof (bk_ _ _ _ _ _ _ _ _ _ hm ho hF) as [_ dF]. destruct hF as [[dx0 dy0] _].
  destruct hk as [[u1 u2] u3], hp as [[g1 g2] g3], hm as [[i1 i2] i3], ho as [[n1 n2] n3].
  set (cR := sub_ rvw _) in dF. set (l := fr_ k1 k2 kw ++ [p1; a; p2; b; pw; c; m1; z; x; zx; m2; z'; y; zy; mw; cB; o1; a0; x0; zx0; o2; b0; y0; zy0; ow; cR]).
  assert (o : ok_sub name T G (list_sub l) (ctx_of Das)).
  { apply (args_known _ _ (seq 0 37)); [vmr|]. unfold l. clearbody cR.
    kn (dW, (dS, (ds, (dt, (dr, (ds', (u1, (dt', (u2, (dr', (u3, (g1, (da, (g2, (db, (g3, (dc, (i1, (dz, (dx, (dzx, (i2, (dz', (dy, (dzy, (i3, (dB, (n1, (da0, (dx0, (dzx0, (n2, (db0, (dy0, (dzy0, (n3, (dF, tt))))))))))))))))))))))))))))))))))))). }
  exists (sub_ asw l). refine (puts _ _ _ _ _ _ Das_ok o asw_ok _). vmr.
Qed.
End Gen.
From CaTTExp Require Core.BaseChange.TwoEndsA.
(* The arrow with exactly the given components *)
Lemma sub_twice X D l s : tm_in (length l) X = true -> D = map (fun x => subst_tm x (list_sub s)) l -> sub_ (sub_ X l) s = sub_ X D.
Proof. intros h ->. unfold sub_. rewrite (proj1 (proj2 Syntax.assoc)) by now rewrite list_sub_len. now rewrite compose_list. Qed.
Lemma scope_yM : tm_in 39 (fst3 yM) = true /\ tm_in 39 (snd3 yM) = true. Proof. destruct yM3 as [a b]. split; [exact (tm_scope name T QX _ _ a)|exact (tm_scope name T QX _ _ b)]. Qed.
Section Ends.
Context (Mk1 w61 w71 Mk2 w62 w72 : Tm name).
Definition two_ends := aXt (v 6) Mk1 w61 w71 ++ skipn 6 (aXt (v 7) Mk2 w62 w72).
(* a list of arguments for QX that starts with the two ends gives the two cells *)
Lemma at_ends l : length l = 11 -> sub_ (fst3 yM) (two_ends ++ l) = sub_ Xa (aXt (v 6) Mk1 w61 w71) /\ sub_ (snd3 yM) (two_ends ++ l) = sub_ Xb (aXt (v 7) Mk2 w62 w72).
Proof.
  intros h. do 11 (destruct l as [|? l]; [discriminate h|]). destruct l; [|discriminate h]. clear h. destruct scope_yM as [sa sb]. split; unfold Xa, Xb.
  - transitivity (sub_ (fst3 yM) (map (fun x => subst_tm x (list_sub (aXt (v 6) Mk1 w61 w71))) rQ)); [|symmetry; exact (sub_twice (fst3 yM) _ rQ _ sa eq_refl)]. apply (CaTTExp.Core.BaseChange.TwoEndsA.free_at BXa); [exact yM_fa|reflexivity|]. match goal with |- Forall _ ?x => let y := eval vm_compute in x in change x with y end. repeat (apply Forall_cons; [vmr|]). apply Forall_nil.
  - transitivity (sub_ (snd3 yM) (map (fun x => subst_tm x (list_sub (aXt (v 7) Mk2 w62 w72))) rQ)); [|symmetry; exact (sub_twice (snd3 yM) _ rQ _ sb eq_refl)]. apply (CaTTExp.Core.BaseChange.TwoEndsA.free_at BXb); [exact yM_fb|reflexivity|]. match goal with |- Forall _ ?x => let y := eval vm_compute in x in change x with y end. repeat (apply Forall_cons; [vmr|]). apply Forall_nil.
Qed.
End Ends.
