(* The equivalence [along] of Design/CartesianIdentity.v, E ≡ E ×_X X along a map i with 1 ≡ i, followed by the first
   projection is 1. This is S(1) ≡ 1 at a function object in Design/OverSort.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.FibDataExamples Core.GroupoidFibrations Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.Equations Core.PointMorphisms Core.PullLifts Core.CoverPoints Core.PullLiftLoops Core.InductionEvery Design.CartesianIdentity.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Definition st : list (Ty name) := [star; star; ob 0 1].
Definition ups (i d : Tm name) := let P := pull n_st (v 0) (v 1) (v 2) (v 1) i in
  eqv (ob 0 0) (comp (v 0) P (arrow_of n_cell star (v 0) P d) (v 0) (p_up n_st (v 0) (v 1) (v 2) (v 1) i)) (one1 (v 0)).
(* the arrow of id_inv, then up, is 1 *)
Definition s_ := under st (ob 0 1) (comp (v 0) (v 0) (one1 (v 0)) (v 1) (v 2)) (comp (v 0) (v 1) (v 2) (v 1) (one1 (v 1))) [v 0; v 1; v 2].
Definition ar_id := eqn (v 0) iP (arrow_of n_cell star (v 0) iP id_inv) (tm im) id_arrow.
Definition up_id : eq_ := path (post_ n_cell ar_id iup) [m_up].

Definition base_ := sub_ id_inv [v 0; v 1; v 2; s_].
(* J at refl is its base *)
Definition J1 := J_comp n_cell (ctx_of st) (ob 1 1) (one1 (v 1)) (eqv star (v 0) (pull n_st (v 0) (v 1) (v 2) (v 1) (v 3))) (list_sub [v 0; v 1; v 2]) base_.
Definition along1 := subst_tm along (subs [v 0; v 1; v 2; one1 (v 1); refl_ n_cell (ob 1 1) (one1 (v 1))]).
(* a cell of ≡ between objects moves its arrow, here before a map back *)
Definition move_ (a b d d' u : Tm name) (c : Tm name) := eqn a a (comp a b (arrow_of n_cell star a b d) a u) (comp a b (arrow_of n_cell star a b d') a u)
  (under [star; star; eqv star (v 0) (v 1); eqv star (v 0) (v 1); eqv (eqv star (v 0) (v 1)) (v 2) (v 3); star; ob 1 5] (ob 0 5)
    (comp (v 0) (v 1) (arrow_of n_cell star (v 0) (v 1) (v 2)) (v 5) (v 6)) (comp (v 0) (v 1) (arrow_of n_cell star (v 0) (v 1) (v 3)) (v 5) (v 6)) [a; b; d; d'; c; a; u]).
Definition up1 : eq_ := path (move_ (v 0) (pull n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1))) along1 base_ (p_up n_st (v 0) (v 1) (v 2) (v 1) (one1 (v 1))) J1)
  [eqn (v 0) (v 0) (v 0) (one1 (v 0)) (sub_ (pf up_id) [v 0; v 1; v 2; s_])].
Definition along_up : Tm name := InductionEvery.J n_cell (ctx_of st) (ob 1 1) (one1 (v 1)) (ups (v 3) along) (list_sub [v 0; v 1; v 2]) (pf up1) (v 3) (v 4).
Theorem along_up_ok : ok_tm name T Along along_up (ups (v 3) along). Proof. apply ctm_sound. vm_compute. reflexivity. Qed.
