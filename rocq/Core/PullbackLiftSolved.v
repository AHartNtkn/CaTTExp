(* The comparison of a pullback lift with its displayed cone, written
   as the path used by ordinary pullback lift composition. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations
  Core.PointMorphisms Core.GroupoidFibrations.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops Core.PullbackCompositeRoundTrip
  Core.CommaPullbackInverse.
Import ListNotations.
Module Lift := PullLifts.
Module Loops := PullLiftLoops.
Module Trip := PullbackCompositeRoundTrip.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation W := (v 3).
Local Abbreviation X := (v 5).
Local Definition a := mp A S0 (v 2).
Local Definition w := mp W S0 (v 4).
Local Definition l := mp X A (v 6).
Local Definition r := mp X W (v 7).
Local Definition d := eqn X S0 (tm (cmp l a)) (tm (cmp r w)) (v 8).
Local Definition P := pull st A S0 (tm a) W (tm w).
Local Definition p := mp P A (p_up st A S0 (tm a) W (tm w)).
Local Definition q := mp P W (p_down st A S0 (tm a) W (tm w)).
Local Definition dP := eqn P S0 (tm (cmp p a)) (tm (cmp q w)) (p_cell st A S0 (tm a) W (tm w)).
Local Definition parameters := [A; S0; tm a; W; tm w].
Local Definition cone := [X; tm l; tm r; pf d].
Local Definition h := mp X P (pair_ st A S0 (tm a) W (tm w) X (tm l) (tm r) (pf d)).
Local Definition left := lk 5 Lift.PS parameters cone 6 A.
Local Definition right := lk 5 Lift.PS parameters cone 7 W.
Local Definition s_left := side A S0 (tm a) h left p.
Local Definition s_right := side W S0 (tm w) h right q.
Local Definition whiskered := pre_ cell h dP.
Local Definition carried := path cell s_left [whiskered; turn cell s_right].
Local Definition solved :=
  path cell (post_ cell left a)
    [assoc cell h p a; whiskered; turn cell (assoc cell h q w); turn cell (post_ cell right w)].
Definition pullback_lift_solved_type := eqv (eq_ty d) (pf d) (pf solved).
Local Definition from_raw :=
  Trip.solved_to_paste d s_left s_right (buq h dP) (Lift.lift_agree parameters cone).
Local Definition left_beta := Loops.sdq (tm l) (tm h) (tm p) (tm a) (pf left) [X; P; A; S0].
Local Definition right_beta := Loops.sdq (tm r) (tm h) (tm q) (tm w) (pf right) [X; P; W; S0].

Local Definition normalize :=
  let e i j p := eqn (v 0) (v 1) (v i) (v j) (v p) in
  let H := ob 0 1 in
  let before := path cell (e 2 4 13) [e 4 5 10; turn cell (e 7 5 14)] in
  let after := path cell (e 2 3 8) [e 3 4 9; e 4 5 10; turn cell (e 6 5 11); turn cell (e 7 6 12)] in
  FibData.under cell [star; star; H; H; H; H; H; H;
    eq_ty (e 2 3 8); eq_ty (e 3 4 9); eq_ty (e 4 5 10); eq_ty (e 6 5 11); eq_ty (e 7 6 12);
    eq_ty (e 2 4 13); eq_ty (e 7 5 14);
    eqv (eq_ty (e 2 4 13)) (v 13) (pf (thn cell (e 2 3 8) (e 3 4 9)));
    eqv (eq_ty (e 7 5 14)) (v 14) (pf (thn cell (e 7 6 12) (e 6 5 11)))]
    (eq_ty before) (pf before) (pf after)
    [X; S0; lhs d; rhs (post_ cell left a); lhs whiskered; rhs whiskered;
     rhs (post_ cell right w); rhs d; pf (post_ cell left a); pf (assoc cell h p a);
     pf whiskered; pf (assoc cell h q w); pf (post_ cell right w); pf s_left; pf s_right; left_beta; right_beta].
Local Lemma normalize_ok :
  ok_tm K bare_kernel Lift.PS normalize (eqv (eq_ty d) (pf carried) (pf solved)).
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition pullback_lift_solved :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)]
    H (v 4) (v 6) [X; S0; lhs d; rhs d; pf d; pf carried; pf solved; from_raw; normalize].
Theorem pullback_lift_solved_ok :
  ok_tm K bare_kernel Lift.PS pullback_lift_solved pullback_lift_solved_type.
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_lift_solved_ok.
