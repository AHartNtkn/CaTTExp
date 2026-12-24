(* A comma and the ordinary pullback of its span over a groupoid
   are identified by the two comparison maps. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.Desc Core.LastLifts Core.Subst
  Core.Structures Core.StructureNames Core.GroupoidPullback Core.CommaPullbackInverse.
From CaTTExp Require Import Core.CommaPullbackOtherInverse.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := groupoid_span_context.
Local Definition E := ext_head st true (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition P := pull st (v 0) (v 1) (v 2) (v 3) (v 4).

Local Definition inv_context :=
  ctx_of [star; star; ob 0 1; ob 1 0;
    eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1));
    eqv (ob 0 0) (comp (v 0) (v 1) (v 2) (v 0) (v 3)) (unit_ star (v 0))].
Local Definition inv := inverse_of cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition inv_arrow := inverse_arrow cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Definition inv_arrow_type :=
  eqv (ob 0 1) (arrow_of cell star (v 0) (v 1) inv) (v 2).
Local Lemma inv_ok : ok_tm K bare_kernel inv_context inv (eqv star (v 0) (v 1)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma inv_arrow_ok : ok_tm K bare_kernel inv_context inv_arrow inv_arrow_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition prefix := subs [E; P; comma_to_pullback; pullback_to_comma].
Local Lemma prefix_ok : ok_sub K bare_kernel G prefix (Brep.take 4 inv_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Theorem comma_pullback_equivalence :
  { c : Tm K & (ok_tm K bare_kernel G c (eqv star E P) *
     { law : Tm K & ok_tm K bare_kernel G law
         (eqv (hom E P) (arrow_of cell star E P c) comma_to_pullback) })%type }.
Proof.
  destruct pullback_comma_round_trip as [left typed_left].
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend prefix left) comma_pullback_round_trip) inv_context).
  { apply ok_snoc; [apply ok_snoc; [exact prefix_ok|exact typed_left]|exact comma_pullback_round_trip_ok]. }
  exists (subst_tm inv (sub_extend (sub_extend prefix left) comma_pullback_round_trip)).
  split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ inv_ok).
  - exact (existT _ _ (tm_subst K bare_kernel _ _ _ args eq_refl _ _ inv_arrow_ok)).
Qed.

Print Assumptions comma_pullback_equivalence.
