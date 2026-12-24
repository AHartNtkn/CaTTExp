(* A pair of compatible squares induces a map of ordinary pullbacks.
   Both projection comparisons refer to the displayed input maps. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation P := (v 1).
Local Abbreviation S0 := (v 2).
Local Abbreviation B := (v 3).
Local Abbreviation Q := (v 4).
Local Abbreviation R := (v 5).
Local Definition a := mp A P (v 6).
Local Definition d := mp S0 P (v 7).
Local Definition b := mp B Q (v 8).
Local Definition e := mp R Q (v 9).
Local Definition h := mp A B (v 10).
Local Definition k := mp P Q (v 11).
Local Definition u := mp S0 R (v 12).
Local Definition upper := eqn A Q (tm (cmp h b)) (tm (cmp a k)) (v 13).
Local Definition lower := eqn S0 Q (tm (cmp d k)) (tm (cmp u e)) (v 14).
Definition pullback_square_map_context : Ctx K :=
  ctx_of [star; star; star; star; star; star; ob 0 1; ob 2 1; ob 3 4; ob 5 4;
    ob 0 3; ob 1 4; ob 2 5; eq_ty upper; eq_ty lower].
Local Definition X := pull st A P (tm a) S0 (tm d).
Local Definition Y := pull st B Q (tm b) R (tm e).
Local Definition l := mp X A (p_up st A P (tm a) S0 (tm d)).
Local Definition r := mp X S0 (p_down st A P (tm a) S0 (tm d)).
Local Definition l' := mp Y B (p_up st B Q (tm b) R (tm e)).
Local Definition r' := mp Y R (p_down st B Q (tm b) R (tm e)).
Local Definition source_triangle := eqn X P (tm (cmp l a)) (tm (cmp r d))
  (p_cell st A P (tm a) S0 (tm d)).
Local Definition leg_left := cmp l h.
Local Definition leg_right := cmp r u.
Local Definition cone :=
  path cell (assoc cell l h b)
    [pre_ cell l upper; turn cell (assoc cell l a k); post_ cell source_triangle k;
      assoc cell r d k; pre_ cell r lower; turn cell (assoc cell r u e)].

Definition pullback_square_map :=
  pair_ st B Q (tm b) R (tm e) X (tm leg_left) (tm leg_right) (pf cone).
Definition pullback_square_left :=
  pair_up st cell B Q (tm b) R (tm e) X (tm leg_left) (tm leg_right) (pf cone).
Definition pullback_square_right :=
  pair_down st cell B Q (tm b) R (tm e) X (tm leg_left) (tm leg_right) (pf cone).

Theorem pullback_square_map_ok :
  (ok_tm K bare_kernel pullback_square_map_context pullback_square_map (hom X Y) *
   ok_tm K bare_kernel pullback_square_map_context pullback_square_left
     (eqv (hom X B) (tm leg_left) (comp X Y pullback_square_map B (tm l'))) *
   ok_tm K bare_kernel pullback_square_map_context pullback_square_right
     (eqv (hom X R) (tm leg_right) (comp X Y pullback_square_map R (tm r'))))%type.
Proof. repeat split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_square_map_ok.
