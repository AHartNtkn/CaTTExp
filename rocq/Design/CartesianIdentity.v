(* The identity of a map p : E → X, as a square with 1 on both sides, is cartesian.

   Over E, X, p and any s : 1 ; p ≡ p ; 1, the map m = [1, p, s] : E → E ×_X X into the base change along
   1_X is invertible, with the first projection as its inverse. This is the evidence that the identity of a
   structure over ⋆ preserves its family (Design/OverSort.v): there E is the total object of El.
     up ; m  ≡  [up, down, c]  ≡  1       a map followed by a lift is a lift ([PFs] of Core/PullLiftLoops.v), (unit)
     m ; up  ≡  1                         the cell of the lift *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.FibDataExamples Core.GroupoidFibrations Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.Equations Core.PointMorphisms Core.PullLifts Core.CoverPoints Core.PullLiftLoops Core.InductionEvery.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_r := (one_r n_cell).

Definition one1 (a : Tm name) := unit_ star a.
Definition Ids : list (Ty name) := [star; star; ob 0 1; eqv (ob 0 1) (comp (v 0) (v 0) (one1 (v 0)) (v 1) (v 2)) (comp (v 0) (v 1) (v 2) (v 1) (one1 (v 1)))].
Definition iargs := [v 0; v 1; v 2; v 1; one1 (v 1)].
Definition iP := pull n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1)).
Definition iup := mp iP (v 0) (p_up n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1))).
Definition idn := mp iP (v 1) (p_down n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1))).
Definition ip := mpv 0 1 2. Definition i1E := id_ (v 0). Definition i1X := id_ (v 1).
Definition icl : eq_ := eqn iP (v 1) (tm (cmp iup ip)) (tm (cmp idn i1X)) (p_cell n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1))).
Definition is_ : eq_ := eqn (v 0) (v 1) (tm (cmp i1E ip)) (tm (cmp ip i1X)) (v 3).
Definition im := mp (v 0) iP (pair_ n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1)) (v 0) (one1 (v 0)) (v 2) (v 3)).
(* up ≡ up ; 1 and down ≡ up ; p, the second through the cells c and s *)
Definition iUE : eq_ := turn (one_r iup).
Definition iR : eq_ := path (post_ iUE ip) [assoc iup i1E ip; pre_ iup is_; turn (assoc iup ip i1X)].
Definition iUX : eq_ := path (turn (one_r idn)) [turn icl; iR; one_r (cmp iup ip)].
(* e ; 1 is e between the unit cells *)
Definition post_one (e : eq_ (K := name)) : Tm name :=
  let e0 := eqvv 0 1 (v 2) (v 3) 4 in let i := id_ (v 1) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eq_ty (post_ e0 i)) (pf (post_ e0 i)) (pf (path (one_r (lhs_m e0)) [e0; turn (one_r (rhs_m e0))]))
    [from e; to e; lhs e; rhs e; pf e].
(* so c is the composite that [PFs] asks for *)
Definition isol : Tm name := calc [(0, true, icl); (0, true, iR); (1, true, one_r idn); (2, true, one_r (cmp iup ip))]
  [(3, 4, iUX, (fun g s => path (turn (g 2)) [turn (g 0); g 1; g 3]), refl_ n_cell (eq_ty iUX) (pf iUX));
   (1, 2, post_ iUX i1X, (fun g s => path (g 2) [s 0; turn (g 3)]), post_one iUX)]
  (fun g s => g 0) (fun g s => path (g 1) [turn (s 1)]).
Definition ifuse : Tm name := sub_ PFs (iargs ++ [iP; tm iup; tm idn; pf icl; v 0; one1 (v 0); v 2; v 3; tm iup; pf iUE; pf iUX; isol]).
Definition iself := pair_ n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1)) iP (tm iup) (tm idn) (pf icl).
Definition iunit := last_unit n_st n_cell Kernel.bare_same Kernel.multimap 5 PS iargs.
Definition up_m : eq_ := path (eqn iP iP (tm (cmp iup im)) iself ifuse) [eqn iP iP iself (one1 iP) iunit].
Definition m_up : eq_ := turn (eqn (v 0) (v 0) (one1 (v 0)) (tm (cmp im iup))
  (pair_up n_st n_cell (v 0) (v 1) (v 2) (v 1) (one1 (v 1)) (v 0) (one1 (v 0)) (v 2) (v 3))).
Definition id_inv : Tm name := inverse_of n_cell (v 0) iP (tm im) (tm iup) (pf up_m) (pf m_up).
Definition id_arrow : Tm name := inverse_arrow n_cell (v 0) iP (tm im) (tm iup) (pf up_m) (pf m_up).

Definition Idc : Ctx name := ctx_of Ids.
Lemma Idc_ok : ok_ctx name T Idc. Proof. apply ctx_checked. vm_compute. reflexivity. Qed.
Lemma isol_ok : ctm Idc isol (eqv (eq_ty icl) (pf icl) (pf (path iR [turn (post_ iUX i1X)]))) = true. Proof. vm_compute. reflexivity. Qed.
Lemma ifuse_ok : ctm Idc ifuse (eqv (hom iP iP) (tm (cmp iup im)) iself) = true. Proof. vm_compute. reflexivity. Qed.
Theorem id_inv_ok : ok_tm name T Idc id_inv (eqv star (v 0) iP). Proof. apply ctm_sound. vm_compute. reflexivity. Qed.
Theorem id_arrow_ok : ok_tm name T Idc id_arrow (eqv (hom (v 0) iP) (arrow_of n_cell star (v 0) iP id_inv) (tm im)). Proof. apply ctm_sound. vm_compute. reflexivity. Qed.

(* The same along a map i : X → X with a cell 1 ≡ i: over E, X, p, i, c, an equivalence E ≡ E ×_X X along i *)
Definition Along : Ctx name := ctx_of [star; star; ob 0 1; ob 1 1; eqv (ob 1 1) (one1 (v 1)) (v 3)].
Definition along_ty := eqv star (v 0) (pull n_st (v 0) (v 1) (v 2) (v 1) (v 3)).
Definition along : Tm name :=
  let s := under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 0) (one1 (v 0)) (v 1) (v 2)) (comp (v 0) (v 1) (v 2) (v 1) (one1 (v 1))) [v 0; v 1; v 2] in
  InductionEvery.J n_cell (ctx_of [star; star; ob 0 1]) (ob 1 1) (one1 (v 1)) along_ty (list_sub [v 0; v 1; v 2]) (sub_ id_inv [v 0; v 1; v 2; s]) (v 3) (v 4).
Theorem along_ok : ok_tm name T Along along along_ty. Proof. apply ctm_sound. vm_compute. reflexivity. Qed.
