(* Whiskering along a map identified with the identity and changing
   the two endpoints along that comparison preserves the arrow. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.InductionEvery
  Core.GroupoidFibrations.
From CaTTExp Require Core.OverIdentity.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition Z := v 0.
Local Definition S0 := v 1.
Local Definition a := mp Z S0 (v 2).
Local Definition b := mp Z S0 (v 3).
Local Definition D := arr (hom Z S0) (tm a) (tm b).
Local Definition identity := id_ Z.
Local Definition H := hom Z Z.
Local Definition params := ctx_of [star; star; ob 0 1; ob 0 1; D].

Definition arrow_whisker_identity_endpoint (p : map_ (K := K)) (h : eq_ (K := K)) :=
  thn cell (turn cell (one_l cell p)) (post_ cell h p).
Local Definition endpoint := arrow_whisker_identity_endpoint.
Local Definition moved h q :=
  carry Z S0 (tm a) (tm b) (rhs (endpoint a q)) (rhs (endpoint b q))
    (pf (endpoint a q)) (pf (endpoint b q))
    (lwhisker Z Z h S0 (tm a) (tm b) (v 4)).
Local Definition law t q := eqv D (v 4) (moved t (eqn Z Z (tm identity) t q)).
Local Definition base_at := same cell identity.
Local Definition unit_endpoint (p : map_ (K := K)) :=
  let q := mp (v 0) (v 1) (v 2) in
  FibData.under cell [star; star; ob 0 1]
    (eq_ty (endpoint q (same cell (id_ (v 0)))))
    (pf (endpoint q (same cell (id_ (v 0))))) (unit_r (v 0) (v 1) (v 2))
    [dom p; cod_ p; tm p].
Local Definition base :=
  OverIdentity.base_m [Z; S0; tm a; tm b; v 4; pf (endpoint a base_at); unit_endpoint a;
    pf (endpoint b base_at); unit_endpoint b].
Local Lemma base_ok :
  ok_tm K bare_kernel params base (law (tm identity) (pf base_at)).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition arrow_whisker_identity_context := motive_ctx params H (tm identity).
Definition arrow_whisker_identity_type := law (v 5) (v 6).
Definition arrow_whisker_identity :=
  InductionEvery.J cell params H (tm identity) arrow_whisker_identity_type (ids 5) base (v 5) (v 6).
Theorem arrow_whisker_identity_ok :
  ok_tm K bare_kernel arrow_whisker_identity_context arrow_whisker_identity arrow_whisker_identity_type.
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions arrow_whisker_identity_ok.
