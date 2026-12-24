(* Change the test in an ordinary pullback over a fixed family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Import Core.PullbackTestConeChange.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation R := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation W := (v 3).
Local Abbreviation V := (v 5).
Local Definition u := mp R S0 (v 2).
Local Definition w := mp W S0 (v 4).
Local Definition t := mp V S0 (v 6).
Local Definition g := mp W V (v 7).
Local Definition label := eqn W S0 (tm w) (tm (cmp g t)) (v 8).
Definition pullback_test_change_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 1; ob 3 5; eq_ty label].
Local Definition P := pull st R S0 (tm u) W (tm w).
Local Definition Q := pull st R S0 (tm u) V (tm t).
Local Definition l := mp P R (p_up st R S0 (tm u) W (tm w)).
Local Definition r := mp P W (p_down st R S0 (tm u) W (tm w)).
Local Definition l' := mp Q R (p_up st R S0 (tm u) V (tm t)).
Local Definition r' := mp Q V (p_down st R S0 (tm u) V (tm t)).
Local Definition d := eqn P S0 (tm (cmp l u)) (tm (cmp r w)) (p_cell st R S0 (tm u) W (tm w)).
Local Definition changed := pullback_test_changed_cone r g t d label.
Definition pullback_test_change :=
  pair_ st R S0 (tm u) V (tm t) P (tm l) (tm (cmp r g)) (pf changed).
Definition pullback_test_change_family :=
  pair_up st cell R S0 (tm u) V (tm t) P (tm l) (tm (cmp r g)) (pf changed).
Definition pullback_test_change_test :=
  pair_down st cell R S0 (tm u) V (tm t) P (tm l) (tm (cmp r g)) (pf changed).
Local Definition h := mp P Q pullback_test_change.

Theorem pullback_test_change_ok :
  (ok_tm K bare_kernel pullback_test_change_context pullback_test_change (hom P Q) *
   ok_tm K bare_kernel pullback_test_change_context pullback_test_change_family
     (eqv (hom P R) (tm l) (tm (cmp h l'))) *
   ok_tm K bare_kernel pullback_test_change_context pullback_test_change_test
     (eqv (hom P V) (tm (cmp r g)) (tm (cmp h r'))))%type.
Proof. repeat split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_test_change_ok.
