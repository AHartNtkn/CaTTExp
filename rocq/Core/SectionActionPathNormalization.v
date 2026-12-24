(* The path calculus for a comma comparison with a change of test map.
   Moving the right endpoint along the test triangle and then undoing
   that change leaves the usual pullback cone comparison. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.GroupoidArrowBoundary.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition W := v 0.
Local Definition S0 := v 1.
Local Definition H : Ty K := ob 0 1.
Local Definition edge i j k := eqn W S0 (v i) (v j) (v k).
Local Definition left := edge 2 3 10.
Local Definition associator := edge 3 4 11.
Local Definition upper := edge 4 5 12.
Local Definition middle := edge 4 5 13.
Local Definition label_change := edge 6 7 14.
Local Definition reposition := edge 7 8 15.
Local Definition right := edge 8 9 16.
Local Definition untwist := edge 9 5 17.
Local Definition arrow_path := edge 2 6 18.
Local Definition path_through :=
  GroupoidArrowBoundary.path_with_endpoint_changes W S0 (v 2) (v 4) (v 5) (v 6)
    (pf (thn cell left associator)) (pf upper)
    (pf (path cell label_change [reposition; right; untwist])).
Local Definition starting := path cell arrow_path [label_change; reposition].
Local Definition ending := path cell left [associator; middle; turn cell untwist; turn cell right].

Definition section_action_path_normalization_context :=
  ctx_of [star; star; H; H; H; H; H; H; H; H;
    eq_ty left; eq_ty associator; eq_ty upper; eq_ty middle; eq_ty label_change;
    eq_ty reposition; eq_ty right; eq_ty untwist; eq_ty arrow_path;
    eqv (eq_ty arrow_path) path_through (pf arrow_path);
    eqv (eq_ty upper) (pf middle) (pf upper)].
Definition section_action_path_normalization_type :=
  eqv (eq_ty starting) (pf starting) (pf ending).
Definition section_action_path_normalization :=
  coh_ cell section_action_path_normalization_context section_action_path_normalization_type (ids 21).
Theorem section_action_path_normalization_ok :
  ok_tm K bare_kernel section_action_path_normalization_context
    section_action_path_normalization section_action_path_normalization_type.
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_action_path_normalization_ok.
