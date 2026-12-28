(* The base change of a transport, over X.

   T(r) : u*E → E lies over X by a cell T(r) ; p ≡ down ; w ([over_]). Core/TransportBaseChange.v has T(h ◃ r) ≡ b_h ; T(r).
   Here: this cell goes to the cells over X ([over_base_change_ok]). So it is an equation between maps over X. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.PullLifts Core.CommaMaps Core.TransportBaseChange.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation TC := TransportBaseChange.TC.
(* The cell of the transport over X: T(r) ; p ≡ down ; w, from o : α ; p ≡ cod *)
Definition pm := mp (v 1) (v 0) (v 2).
Definition oe := eqn TC (v 0) (comp TC (v 1) (v 3) (v 0) (v 2)) (cod n_st (v 1) (v 0) (v 2)) (v 4).
Definition lm s := mp (nt s 0) TC (lC s).
Definition over_ s : eq_ := path (assoc (lm s) al_ pm) [pre_ (lm s) oe; turn (lk 3 CS psC s 5 (v 0))].
(* T(h ◃ r) ; p ≡ (b ; T(r)) ; p ≡ b ; (T(r) ; p) ≡ b ; (down ; w) ≡ k ; w ≡ down′ ; (h ; w), for k = down′ ; h *)
Definition hbm := mp P' P_ hb.
Definition via : eq_ := let kw := mp P' (v 0) (nt sC0 2) in
  path (post_ base_change pm) [assoc hbm (tr_ tC) pm; pre_ hbm (over_ tC); turn ux1; turn (one_l kw); turn ux2].
(* 0 P′, 1 P, 2 T, 3 E, 4 X; 5 b, 6 l, 7 α, 8 p; 9 cod, 10 α ; p ≡ cod; 11 l₀, 12 b ; l ≡ l₀; 13 l′, 14 1 ; l₀ ≡ l′;
   15 x, 16 x ≡ l ; cod; 17 x₀, 18 x₀ ≡ b ; x; 19 x₀ ≡ l₀ ; cod, 20 what it is; 21 x′, 22 x′ ≡ 1 ; x₀; 23 x′ ≡ l′ ; cod, 24 what it is *)
Definition cat_ (h l : map_ (K := name)) (F : eq_) (cd : map_) (Lt U Ls : eq_) : (eq_ * eq_) := (post_ F cd, path (path (assoc h l cd) [pre_ h (turn Lt)]) [turn U; Ls]).
Definition same_cell (es : eq_ * eq_) : Ty name := eqv (eq_ty (fst es)) (pf (fst es)) (pf (snd es)).
(* the same, solved for the last cell *)
Definition back_ (h l : map_ (K := name)) (F : eq_) (cd : map_) (Lt U : eq_) : eq_ := path U [turn (pre_ h (turn Lt)); turn (assoc h l cd); post_ F cd].
Definition solved_cell h l F cd Lt U Ls := eqv (eq_ty Ls) (pf Ls) (pf (back_ h l F cd Lt U)).
(* 0 A, 1 X; 2 to 6 maps n₀ … n₄; 7 n₀ ≡ n₁, 8 n₁ ≡ n₂, 9 n₃ ≡ n₂, 10 n₃ ≡ n₄, 11 n₀ ≡ n₄, 12 it is the composite *)
Definition ch a b c := eqn (K := name) (v 0) (v 1) (v a) (v b) (v c).
Definition Dsv : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eq_ty (ch 2 3 7); eq_ty (ch 3 4 8); eq_ty (ch 5 4 9); eq_ty (ch 5 6 10); eq_ty (ch 2 6 11);
  eqv (eq_ty (ch 2 6 11)) (v 11) (pf (path (ch 2 3 7) [ch 3 4 8; turn (ch 5 4 9); ch 5 6 10]))].
Definition solve_ s := under Dsv (eq_ty (ch 5 6 10)) (v 10) (pf (path (ch 5 4 9) [turn (ch 3 4 8); turn (ch 2 3 7); ch 2 6 11])) s.
Definition gm a b f := mp (K := name) (v a) (v b) (v f). Definition ge a b l r c := eqn (K := name) (v a) (v b) l r (v c).
Definition gb_ := gm 0 1 5. Definition gl := gm 1 2 6. Definition gal := gm 2 3 7. Definition gp_ := gm 3 4 8. Definition gcd := gm 2 4 9.
Definition gl0 := gm 0 2 11. Definition gl1 := gm 0 2 13. Definition g1 := id_ (v 0).
Definition go_ := ge 2 4 (tm (cmp gal gp_)) (v 9) 10.
Definition gF1 := ge 0 2 (tm (cmp gb_ gl)) (v 11) 12. Definition gF2 := ge 0 2 (tm (cmp g1 gl0)) (v 13) 14.
Definition gLt := ge 1 4 (v 15) (tm (cmp gl gcd)) 16. Definition gu1 := ge 0 4 (v 17) (tm (cmp gb_ (gm 1 4 15))) 18. Definition gL0 := ge 0 4 (v 17) (tm (cmp gl0 gcd)) 19.
Definition gu2 := ge 0 4 (v 21) (tm (cmp g1 (gm 0 4 17))) 22. Definition gL1 := ge 0 4 (v 21) (tm (cmp gl1 gcd)) 23.
Definition gov l0 L := path (assoc l0 gal gp_) [pre_ l0 go_; turn L].
Definition gbc := path (post_ (turn gF2) gal) [assoc g1 gl0 gal; one_l (cmp gl0 gal); post_ (turn gF1) gal; assoc gb_ gl gal].
Definition gvia := path (post_ gbc gp_) [assoc gb_ (cmp gl gal) gp_; pre_ gb_ (gov gl gLt); turn gu1; turn (one_l (gm 0 4 17)); turn gu2].
Definition Dov : list (Ty name) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 4; eq_ty go_; ob 0 2; eq_ty gF1; ob 0 2; eq_ty gF2;
  ob 1 4; eq_ty gLt; ob 0 4; eq_ty gu1; eq_ty gL0; solved_cell gb_ gl gF1 gcd gLt gu1 gL0; ob 0 4; eq_ty gu2; eq_ty gL1; solved_cell g1 gl0 gF2 gcd gL0 gu2 gL1].
Definition over_goes := eqv (eq_ty (gov gl1 gL1)) (pf (gov gl1 gL1)) (pf gvia).
Definition over_coh s := under Dov (eq_ty (gov gl1 gL1)) (pf (gov gl1 gL1)) (pf gvia) s.
Definition solve_at h l F cd Lt U Ls hyp := let A := assoc h l cd in let M := pre_ h (turn Lt) in
  solve_ [dom h; cod_ cd; lhs A; rhs A; rhs M; lhs U; rhs Ls; pf A; pf M; pf U; pf Ls; pf (post_ F cd); hyp].
Definition cdm := mp TC (v 0) (cod n_st (v 1) (v 0) (v 2)).
Definition lkc s := lk 3 CS psC s 5 (v 0).
Definition at1 := solve_at hbm (lm tC) F1 cdm (lkc tC) ux1 (lkc sC0) (cod_at psC sC0 tC hb ue1 ux1 KK1).
Definition at2 := solve_at (id_ P') (lm sC0) F2 cdm (lkc sC0) ux2 (lkc sC) (cod_at psC sC sC0 (unit_ star P') ue2 ux2 KK2).
Definition over_args := [P'; P_; TC; v 1; v 0; hb; lC tC; v 3; v 2; cod n_st (v 1) (v 0) (v 2); v 4; lC sC0; pf F1; lC sC; pf F2;
  nt tC 2; pf (lkc tC); nt sC0 2; pf ux1; pf (lkc sC0); at1; nt sC 2; pf ux2; pf (lkc sC); at2].
Definition over_base_change := over_coh over_args.
Definition over_ty := eqv (eq_ty (over_ sC)) (pf (over_ sC)) (pf via).
Theorem dov_ok : ok_ctx name T (ctx_of Dov). Proof. apply closed_sound. vmc. Qed.
Theorem over_base_change_ok : ok_tm name T Bc over_base_change over_ty. Proof. apply ctm_sound. vmc. Qed.
Print Assumptions over_base_change_ok.
