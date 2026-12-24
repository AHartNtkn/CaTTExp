(* Whiskering a directed arrow along a path of postcompositions. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.GroupoidFibrations
  Core.InductionEvery.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation W := (v 0).
Local Abbreviation L := (v 1).
Local Abbreviation M := (v 2).
Local Definition a := mp W L (v 3).
Local Definition b := mp W L (v 4).
Local Definition h := mp L M (v 6).
Local Definition k := mp L M (v 7).
Local Definition alpha := v 5.
Local Definition change := eqn L M (tm h) (tm k) (v 8).
Local Definition left := pre_ cell a change.
Local Definition right := pre_ cell b change.
Local Definition read m := whisker W L (tm a) (tm b) alpha M m.
Local Definition target := arr (hom W M) (lhs left) (lhs right).
Local Definition expected := carry W M (lhs left) (lhs right) (rhs left) (rhs right)
  (pf left) (pf right) (read (tm k)).
Local Definition motive := eqv target (read (tm h)) expected.
Local Definition prefix := ctx_of [star; star; star; ob 0 1; ob 0 1;
  arr (ob 0 1) (v 3) (v 4); ob 1 2].
Definition postcomposition_arrow_path_context :=
  extend (extend prefix (hom L M)) (eq_ty change).
Local Definition at_centre := sub_extend (sub_extend (ids 7) (tm h)) (refl_ cell (hom L M) (tm h)).
Local Definition base := FibData.under cell
  [star; star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 3) (v 4); ob 1 2]
  (subst_ty target at_centre) (subst_tm (read (tm h)) at_centre) (subst_tm expected at_centre)
  (map v (seq 0 7)).
Definition postcomposition_arrow_path :=
  InductionEvery.J cell prefix (hom L M) (tm h) motive (ids 7) base (tm k) (pf change).
Theorem postcomposition_arrow_path_ok :
  ok_tm K bare_kernel postcomposition_arrow_path_context postcomposition_arrow_path motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions postcomposition_arrow_path_ok.
