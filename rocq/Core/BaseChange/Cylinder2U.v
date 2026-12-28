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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.LaterInduction Core.BaseChange.FuseCongruent Core.BaseChange.CylinderUnique Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2C Core.ConstantTargets Core.CircleExamples.
From CaTTExp Require Import Core.PushMaps Core.PullLifts.
(* The universal cell of D followed by e : F ≡ G; and two cells F ≡ G that agree at both ends and along both arrows are equal *)
Definition ud := cyd [v 0].
Definition ue4 := upd [v 0].
Definition gd i := nt ue4 (S i).
Definition ud_ := rmd [v 0] ue4.
Definition wd a G := whisker (v 0) ud (gd 0) (gd 1) (gd (2 + a)) (v 1) G.
Definition tdG G := [v 1; comp (v 0) ud (gd 0) (v 1) G; comp (v 0) ud (gd 1) (v 1) G; wd 0 G; wd 1 G].
Definition dE F G e := eqn ud (v 1) F G e.
Definition vsE F G e i := pre_ (mp (v 0) ud (gd i)) (dE F G e).
Definition wcd a F G e := let k i G := comp (v 0) (v 1) (v i) (v 5) (v G) in let w G := whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v G) in let p i := pf (pre_ (mpv 0 1 i) (eqn (v 1) (v 5) (v 6) (v 7) (v 8))) in
  under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 1 5; eqv (ob 1 5) (v 6) (v 7)] (arr (ob 0 5) (k 2 7) (k 3 7)) (cd_ (v 0) (v 5) (k 2 6) (k 3 6) (w 6) (k 2 7) (p 2) (k 3 7) (p 3)) (w 7) [v 0; ud; gd 0; gd 1; gd (2 + a); v 1; F; G; e].
Definition fdE F G x y K := Dfuse [v 0] ue4 (tdG G) F (fun i => if Nat.eqb i 0 then eqn (v 0) (v 1) (lhs (vsE F G (v 0) 0)) (rhs (vsE F G (v 0) 0)) x else eqn (v 0) (v 1) (lhs (vsE F G (v 0) 1)) (rhs (vsE F G (v 0) 1)) y) K.
Definition fde F G e := fdE F G (pf (vsE F G e 0)) (pf (vsE F G e 1)) (fun a => wcd a F G e).
Definition HD := hom ud (v 1).
Definition Vl := [star; star; HD; HD; eqv HD (v 2) (v 3)].
Definition VeA := eqt_ (path (pre_ ud_ (dE (v 2) (v 3) (v 4))) [fde (v 3) (v 3) (rf HD (v 3))]) (fde (v 2) (v 3) (v 4)).
Lemma Vl_ok : ok_ctx name T (ctx_of Vl). Proof. apply closed_sound. vmc. Qed.
Definition e0 := let f := mpv 0 1 3 in let z := eqn (v 0) (v 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5) (v 6) in
  let F := fde (v 2) (v 2) (rf HD (v 2)) in 
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty z] (eq_ty z) (pf (path (pre_ f (eqn (v 1) (v 2) (v 4) (v 4) (rf (ob 1 2) (v 4)))) [z])) (v 6) [ud; ud; v 1; tm ud_; v 2; rhs F; pf F].
Lemma V_e : { t & ok_tm name T (ctx_of Vl) t VeA }.
Proof. refine (JL [star; star; HD] HD (v 2) [] VeA e0 _ _ _ _ _ _ _); [vmc|vmc|vmc|vmc|reflexivity|vmc|apply ctm_sound; vmc]. Qed.
Definition udi := unid [v 0].
(* 4 5 e, e′ : F ≡ G, 6 7 they agree along s and t, 8 9 and along the two arrows *)
Definition trD a F G x y x' y' p q K := tr_ [v 0; v 1; comp (v 0) ud (gd 0) (v 1) F; comp (v 0) ud (gd 1) (v 1) F; iwd a [v 0] ue4 (tdG G) F; nt (tdG G) 1; nt (tdG G) 2; nt (tdG G) (3 + a); x; y; x'; y'; p; q; K].
Definition tE i e := vsE (v 2) (v 3) (v e) i.
Definition wdT a := eqv (arr (hom (v 0) (v 1)) (rhs (tE 0 4)) (rhs (tE 1 4))) (nicd a [v 0] ue4 (tdG (v 3)) (v 2) (fun i => tE i 4)) (nt (tdG (v 3)) (3 + a)).
Definition DUl := [star; star; HD; HD; eqv HD (v 2) (v 3); eqv HD (v 2) (v 3); eqt_ (tE 0 4) (tE 0 5); eqt_ (tE 1 4) (tE 1 5)] ++
   map (fun a => eqv (wdT a) (wcd a (v 2) (v 3) (v 4)) (trD a (v 2) (v 3) (pf (tE 0 4)) (pf (tE 1 4)) (pf (tE 0 5)) (pf (tE 1 5)) (v 6) (v 7) (wcd a (v 2) (v 3) (v 5)))) [0; 1].
Lemma DU_ok : ok_ctx name T (ctx_of DUl). Proof. apply closed_sound. vmc. Qed.
Lemma V_at e : (e = 4 \/ e = 5) -> { t & ok_tm name T (ctx_of DUl) t (subst_ty VeA (list_sub [v 0; v 1; v 2; v 3; v e])) }.
Proof. intros h. destruct V_e as [t ht]. exists (sub_ t [v 0; v 1; v 2; v 3; v e]). apply (put_in _ (ctx_of Vl) _ _ VeA _ Vl_ok ht); [destruct h as [-> | ->]; vmc|reflexivity]. Qed.
Definition dgA := [v 0; ud; gd 0; gd 1; gd 2; gd 3] ++ tdG (v 3) ++ [v 2; pf (tE 0 4); pf (tE 1 4); wcd 0 (v 2) (v 3) (v 4); wcd 1 (v 2) (v 3) (v 4); pf (tE 0 5); v 6; pf (tE 1 5); v 7; wcd 0 (v 2) (v 3) (v 5); wcd 1 (v 2) (v 3) (v 5); v 8; v 9].
Lemma DGat : { t & ok_tm name T (ctx_of DUl) t (eqt_ (fde (v 2) (v 3) (v 4)) (fde (v 2) (v 3) (v 5))) }.
Proof. destruct dfuse_congruent as [t ht]. exists (sub_ t dgA). apply (put_in _ (ctx_of GGl) _ _ GGA _ GG_ok ht); [vmc|vmr]. Qed.
Definition f3d := fde (v 3) (v 3) (rf HD (v 3)).
Definition md_ i := fde (v 2) (v 3) (v i).
Definition vd_ i := path (pre_ ud_ (dE (v 2) (v 3) (v i))) [f3d].
Definition n5d t5 cg := co3 (vd_ 5) (md_ 5) (md_ 4) t5 cg.
Definition phdm i n := phe [ud; v 1; v 2; v 3; v i; tm ud_; udi; rhs f3d; pf f3d; pf (md_ 4); n].
Definition phdv := subst_tm ph_ (list_sub [ud; v 1; v 2; v 3; tm ud_; udi; rhs f3d; pf f3d; pf (md_ 4)]).
Definition cdu_ t4 t5 cg := cos_ star [ud; v 1; v 2; v 3; v 4; phdv; v 5; phdm 4 t4; phdm 5 (n5d t5 cg)].
Definition DUx := DUl ++ [eqt_ (vd_ 4) (md_ 4); eqt_ (vd_ 5) (md_ 5); eqt_ (md_ 4) (md_ 5)].
Definition DUA := eqv (eqv HD (v 2) (v 3)) (v 4) (v 5).
Lemma cdu_ok : ok_tm name T (ctx_of DUx) (cdu_ (v 10) (v 11) (v 12)) DUA. Proof. apply ctm_sound. vmc. Qed.
Theorem out_of_two_arrows_unique : { t & ok_tm name T (ctx_of DUl) t DUA }.
Proof.
  destruct (V_at 4 (or_introl eq_refl)) as [t4 h4]. destruct (V_at 5 (or_intror eq_refl)) as [t5 h5]. destruct DGat as [cg hc].
  exists (sub_ (cdu_ (v 10) (v 11) (v 12)) (Row 0 10 ++ [t4; t5; cg])).
  assert (w : ok_ctx name T (ctx_of DUx)) by (apply closed_sound; vmc).
  refine (tm_subst name T _ _ _ _ (ctx_scope name T _ w) _ _ cdu_ok).
  apply (args_known _ _ [10; 11; 12]); [vmc|].
  cbn [known]. repeat split; [refine (ok_eq _ _ _ _ h4 _)|refine (ok_eq _ _ _ _ h5 _)|refine (ok_eq _ _ _ _ hc _)]; vmr.
Qed.
