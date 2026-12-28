(* The cells of Core/PieceEquations.v are the only ones: every γ : [e, k, c] ; in ≡ y is φ(x, 1)⁻¹ · φ(y, γ ▹ can),
   where φ is [same_in_piece] and x is the source of γ ([unique_eta]). By induction on γ. *)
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
From CaTTExp Require Import Core.PullUnit Core.PieceEquations.
(* the cell is the only one: γ ≡ φ(x, 1)⁻¹ · φ(y, γ after can), by induction on γ : [e, k, c] ; in ≡ y. Over 0-14 of UF and 15 : in ; can ≡ up *)
Definition ax := tm (cmp ax0 ain).
Definition uci : eq_ (K := name) := eqn aP (v 1) (tm (cmp ain acn)) (tm aup) (v 15).
Definition UPl : list (Ty name) := firstn 15 UF ++ [eq_ty uci].
Definition UP := ctx_of UPl.
Definition uq y t : eq_ (K := name) := eqn (v 11) (v 5) ax y t.
Definition uback (q : eq_ (K := name)) := path a6e [turn (pre_ ax0 uci); turn (assoc ax0 ain acn); post_ q acn].
Definition uphi y a := uq y (sub_ (pf aphi) (Row 0 15 ++ [y; a])).
Definition urf := uq ax (refl_ n_cell (ob 11 5) ax).
Definition uphi' y a := path (turn (uphi ax (pf (uback urf)))) [uphi y a].
Definition UM := eqv (eqv (ob 11 5) ax (v 16)) (pf (uphi' (v 16) (pf (uback (uq (v 16) (v 17)))))) (v 17).
Definition ucan (k : eq_ (K := name)) : Tm name := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 3) (v 3)) (pf (path (turn (eqn (v 0) (v 1) (v 2) (v 3) (v 4))) [eqn (v 0) (v 1) (v 2) (v 3) (v 4)])) (refl_ n_cell (ob 0 1) (v 3)) [from k; to k; lhs k; rhs k; pf k].
Definition ud := ucan (uphi ax (pf (uback urf))).
Definition ueta := InductionEvery.J n_cell UP (ob 11 5) ax UM (list_sub (Row 0 16)) ud (v 16) (v 17).
(* φ respects cells *)
Definition UP2 := ctx_of (firstn 15 UF ++ [ob 11 5; eq_ty aal]).
Definition UM2 := eqv (eqv (ob 11 5) ax (v 15)) (sub_ (pf aphi) (Row 0 17)) (sub_ (pf aphi) (Row 0 16 ++ [v 17])).
Definition ucg := InductionEvery.J n_cell UP2 (eq_ty aal) (v 16) UM2 (list_sub (Row 0 17)) (refl_ n_cell (eqv (ob 11 5) ax (v 15)) (sub_ (pf aphi) (Row 0 17))) (v 17) (v 18).
Definition Umo := motive_ctx UP (ob 11 5) ax.
Lemma UP_ok : ok_ctx name T UP. Proof. apply closed_sound. vmc. Qed.
Lemma UMx_ok : ok_ctx name T (extend Umo UM). Proof. apply closed_sound. vmc. Qed.
Lemma UM_ok : ok_ty name T Umo UM. Proof. pose proof UMx_ok as x. inversion x. assumption. Qed.
Lemma ax_ok : ok_tm name T UP ax (ob 11 5). Proof. apply ctm_sound. vmc. Qed.
Lemma oax_ok : ok_ty name T UP (ob 11 5). Proof. assert (x : ok_ctx name T (extend UP (ob 11 5))) by (apply closed_sound; vmc). inversion x. assumption. Qed.
Lemma ud_ok : ok_tm name T UP ud (at_refl n_cell UP (ob 11 5) ax UM). Proof. apply ctm_sound. vmc. Qed.
Theorem unique_eta : forall G s y g, ok_sub name T G s UP -> ok_tm name T G y (subst_ty (ob 11 5) s) -> ok_tm name T G g (eqv (subst_ty (ob 11 5) s) (subst_tm ax s) y) ->
  ok_tm name T G (InductionEvery.J n_cell UP (ob 11 5) ax UM s (subst_tm ud s) y g) (subst_ty UM (sub_extend (sub_extend s y) g)).
Proof.
  intros G s y g hs hy hg. refine (ind_rule UP (ob 11 5) ax UM UP_ok oax_ok ax_ok eq_refl UM_ok eq_refl eq_refl G s _ y g hs _ hy hg).
  exact (Kernel.kernel_subst _ _ UP G _ _ _ UP_ok hs ud_ok).
Qed.
Print Assumptions unique_eta.
