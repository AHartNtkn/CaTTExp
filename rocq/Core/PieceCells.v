(* Two cells a ; in ≡ y into L, for a map a into one piece, are equal when their composites with can are
   ([cells_over_E]). This is Core/PieceFaithful.v at the point (a ; up, a ; down, …), moved along
   [a ; up, a ; down, …] ≡ a. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover.
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations Core.PieceUnique Core.PieceFaithful Core.PieceInclusion Core.PieceMaps Core.PieceEndo.
Local Notation esb := LoopOverCover.esb.
(* 2. Two cells: OSe, 19 W, 20 a : W → P, 21 y : W → L, 22 23 g, g′ : a ; in ≡ y, 24 g ▹ can ≡ g′ ▹ can *)
Definition qa := mp (v 19) aP (v 20). Definition qg n : eq_ (K := name) := eqn (v 19) (v 5) (tm (cmp qa ain)) (v 21) (v n).
Definition OGl : list (Ty name) := OSe ++ [star; hom (v 19) aP; ob 19 5; eq_ty (qg 22); eq_ty (qg 23); eqt_ (post_ (qg 22) acn) (post_ (qg 23) acn)]. Definition OG := ctx_of OGl.
Definition qe := cmp qa aup. Definition qk := cmp qa adn. Definition qc := path (assoc qa aup ap) [pre_ qa acl; turn (assoc qa adn aio)].
Definition qsg := [v 19; tm qe; tm qk; pf qc]. Definition qpt := [aP; tm aup; tm adn; pf acl].
Definition qs := path (post_ (rfl (v 19) (v 1) (tm qe)) ap) [assoc qa aup ap; pre_ qa acl; turn (assoc qa adn aio); turn (post_ (rfl (v 19) (v 3) (tm qk)) aio)].
(* 1_f ▹ g ≡ assoc · assoc⁻¹ at f = a ; b *)
Definition rfa (a b g : map_ (K := name)) : Tm name := let A := mpv 0 1 4 in let B := mpv 1 2 5 in let G := mpv 2 3 6 in let l := post_ (rfl (v 0) (v 2) (tm (cmp A B))) G in let r := path (assoc A B G) [turn (assoc A B G)] in
  under [star; star; star; star; ob 0 1; ob 1 2; ob 2 3] (eq_ty l) (pf l) (pf r) [dom a; cod_ a; cod_ b; cod_ g; tm a; tm b; tm g].
Definition qr : Tm name := calc [(0, true, assoc qa aup ap); (1, true, pre_ qa acl); (2, false, assoc qa adn aio)]
  [(0, 3, qc, (fun g s => path (g 0) [g 1; turn (g 2)]), rfl2 qc); (0, 0, post_ (rfl (v 19) (v 1) (tm qe)) ap, (fun g s => path (g 0) [turn (g 0)]), rfa qa aup ap); (3, 3, post_ (rfl (v 19) (v 3) (tm qk)) aio, (fun g s => path (g 2) [turn (g 2)]), rfa qa adn aio)]
  (fun g s => s 0) (fun g s => path (s 1) [g 0; g 1; turn (g 2); turn (s 2)]).
Definition qx := mp (v 19) aP (lft 5 PS aPs qsg).
Definition qkp : eq_ (K := name) := eqn (v 19) aP (tm (cmp qa oj)) (tm qx) (sub_ PFs (aPs ++ qsg ++ qpt ++ [v 20; pf (rfl (v 19) (v 1) (tm qe)); pf (rfl (v 19) (v 3) (tm qk)); qr])).
Definition qth := path (turn qkp) [pre_ qa oep; one_r qa].
Definition qb6 : eq_ (K := name) := lk 5 PS aPs qsg 6 (v 1).
Definition qwd := [v 19; aP; v 5; v 1; tm ain; v 7; tm qx; v 20; pf qth; v 21; v 22; v 23; v 24; tm aup; v 10; tm qe; pf qb6].
Definition qh n := sub_ (pf (dh n)) qwd.
Definition qun := Row 0 10 ++ [v 17; v 19; tm qe; tm qk; pf qc; v 10; v 21; qh 10; qh 11; sub_ dt qwd].
Lemma OG_ok : ok_ctx name T OG. Proof. apply closed_sound. vmc. Qed.
(* two cells *)
Lemma qwd_ok : ok_sub name T OG (list_sub qwd) (ctx_of WDl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma qun19 : ok_tm name T OG (sub_ dt qwd) (typ UN 19 qun). Proof. refine (put _ _ _ _ _ _ (fst WD_ok) qwd_ok (snd WD_ok) _). vm_compute. reflexivity. Qed.
Lemma qun_ok : ok_sub name T OG (list_sub qun) UN. Proof. apply (args_known _ _ [19]); [vmc|exact (qun19, tt)]. Qed.
Definition qcn := [v 19; v 5; tm (cmp qx ain); tm (cmp qa ain); sub_ (pf (post_ dth di)) qwd; v 21; v 22; v 23; sub_ (sub_ c13 a13) qun].
Lemma qcn8 : ok_tm name T OG (sub_ (sub_ c13 a13) qun) (typ (ctx_of Dcn) 8 qcn). Proof. refine (put _ _ _ _ _ _ UN_ok qun_ok unique_in_piece _). vm_compute. reflexivity. Qed.
Lemma qcn_ok : ok_sub name T OG (list_sub qcn) (ctx_of Dcn). Proof. apply (args_known _ _ [8]); [vmc|exact (qcn8, tt)]. Qed.
Theorem cells_over_E : ok_tm name T OG (sub_ cn_t qcn) (eqv (eq_ty (qg 22)) (v 22) (v 23)).
Proof. refine (put _ _ _ _ _ _ (fst Dcn_ok) qcn_ok (snd Dcn_ok) _). vm_compute. reflexivity. Qed.
Print Assumptions cells_over_E.
