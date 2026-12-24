(* Transport a comma arrow along its family leg and its test triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.Structures Core.StructureNames Core.GroupoidFibrations.
From CaTTExp Require Import Core.ArrowWhiskerIdentity.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Local Definition left_endpoint (u l' h : map_ (K := K)) (left : eq_ (K := K)) :=
  thn cell (post_ cell left u) (assoc cell h l' u).
Local Definition right_endpoint (w' r r' h g : map_ (K := K)) (label right : eq_ (K := K)) :=
  path cell (pre_ cell r label)
    [turn cell (assoc cell r g w'); post_ cell right w'; assoc cell h r' w'].
Definition extension_action_transport (u w w' l r l' r' h g : map_ (K := K))
    (left label right : eq_ (K := K)) (arrow : Tm K) :=
  let Z := dom h in let Z' := cod_ h in let S0 := cod_ u in
  let start := left_endpoint u l' h left in
  let finish := right_endpoint w' r r' h g label right in
  carry Z S0 (tm (cmp l u)) (tm (cmp r w)) (rhs start) (rhs finish) (pf start) (pf finish)
    (lwhisker Z Z' (tm h) S0 (tm (cmp l' u)) (tm (cmp r' w')) arrow).

Module NormalizeLeft.
Local Definition l := mp (v 0) (v 1) (v 3).
Local Definition u := mp (v 1) (v 2) (v 4).
Local Definition h := mp (v 0) (v 0) (v 5).
Local Definition unit_h := eqn (v 0) (v 0) (tm h) (tm (id_ (v 0))) (v 6).
Local Definition left := eqn (v 0) (v 1) (tm l) (tm (cmp h l)) (v 7).
Local Definition left_center := turn cell (thn cell (post_ cell unit_h l) (one_l cell l)).
Local Definition actual := left_endpoint u l h left.
Local Definition normalized := arrow_whisker_identity_endpoint (cmp l u) (turn cell unit_h).
Local Definition context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 0; eq_ty unit_h; eq_ty left;
    eqv (eq_ty left) (pf left) (pf left_center)].
Local Definition type := eqv (eq_ty actual) (pf actual) (pf normalized).
Definition proof := coh_ cell context type (ids 9).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End NormalizeLeft.

Module NormalizeRight.
Local Definition r := mp (v 0) (v 1) (v 3).
Local Definition w := mp (v 1) (v 2) (v 4).
Local Definition h := mp (v 0) (v 0) (v 5).
Local Definition g := id_ (v 1).
Local Definition unit_h := eqn (v 0) (v 0) (tm h) (tm (id_ (v 0))) (v 6).
Local Definition label_center := turn cell (one_l cell w).
Local Definition label := eqn (v 1) (v 2) (lhs label_center) (rhs label_center) (v 7).
Local Definition right_center :=
  thn cell (one_r cell r) (turn cell (thn cell (post_ cell unit_h r) (one_l cell r))).
Local Definition right := eqn (v 0) (v 1) (lhs right_center) (rhs right_center) (v 9).
Local Definition actual := right_endpoint w r r h g label right.
Local Definition normalized := arrow_whisker_identity_endpoint (cmp r w) (turn cell unit_h).
Local Definition context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 0; eq_ty unit_h;
    eq_ty label; eqv (eq_ty label) (pf label) (pf label_center);
    eq_ty right; eqv (eq_ty right) (pf right) (pf right_center)].
Local Definition type := eqv (eq_ty actual) (pf actual) (pf normalized).
Definition proof := coh_ cell context type (ids 11).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End NormalizeRight.

Module AtIdentity.
Local Definition Z := v 0.
Local Definition R := v 1.
Local Definition W := v 2.
Local Definition S0 := v 3.
Local Definition u := mp R S0 (v 4).
Local Definition w := mp W S0 (v 5).
Local Definition l := mp Z R (v 6).
Local Definition r := mp Z W (v 7).
Local Definition g := id_ W.
Local Definition a := tm (cmp l u).
Local Definition b := tm (cmp r w).
Local Definition H := hom Z S0.
Local Definition D := arr H a b.
Local Definition h := mp Z Z (v 9).
Local Definition unit_h := eqn Z Z (tm h) (tm (id_ Z)) (v 10).
Local Definition left_center := turn cell (thn cell (post_ cell unit_h l) (one_l cell l)).
Local Definition left := eqn Z R (tm l) (tm (cmp h l)) (v 11).
Local Definition label_center := turn cell (one_l cell w).
Local Definition label := eqn W S0 (lhs label_center) (rhs label_center) (v 13).
Local Definition right_center :=
  thn cell (one_r cell r) (turn cell (thn cell (post_ cell unit_h r) (one_l cell r))).
Local Definition right := eqn Z W (lhs right_center) (rhs right_center) (v 15).
Definition context : Ctx K :=
  ctx_of [star; star; star; star; ob 1 3; ob 2 3; ob 0 1; ob 0 2; D;
    ob 0 0; eq_ty unit_h; eq_ty left; eqv (eq_ty left) (pf left) (pf left_center);
    eq_ty label; eqv (eq_ty label) (pf label) (pf label_center);
    eq_ty right; eqv (eq_ty right) (pf right) (pf right_center)].
Definition type :=
  eqv D (v 8) (extension_action_transport u w w l r l r h g left label right (v 8)).
Local Definition left_now := left_endpoint u l h left.
Local Definition right_now := right_endpoint w r r h g label right.
Local Definition left_done := arrow_whisker_identity_endpoint (cmp l u) (turn cell unit_h).
Local Definition right_done := arrow_whisker_identity_endpoint (cmp r w) (turn cell unit_h).
Local Definition left_comparison :=
  subst_tm NormalizeLeft.proof (subs [Z; R; S0; tm l; tm u; tm h; pf unit_h; pf left; v 12]).
Local Definition right_comparison :=
  subst_tm NormalizeRight.proof
    (subs [Z; W; S0; tm r; tm w; tm h; pf unit_h; pf label; v 14; pf right; v 16]).
Local Definition from_identity :=
  subst_tm arrow_whisker_identity (subs [Z; S0; a; b; v 8; tm h; pf (turn cell unit_h)]).
Local Definition carry_comparison :=
  let W0 := v 0 in let B0 := v 1 in let F := ob 0 1 in
  let L := eqv F (v 2) (v 4) in let R0 := eqv F (v 3) (v 5) in
  let D0 := arr F (v 2) (v 3) in
  let carry_here l r := carry W0 B0 (v 2) (v 3) (v 4) (v 5) (v l) (v r) (v 6) in
  FibData.under cell [star; star; F; F; F; F; arr F (v 4) (v 5); L; L; R0; R0;
    eqv L (v 7) (v 8); eqv R0 (v 9) (v 10); D0; eqv D0 (v 13) (carry_here 8 10)]
    D0 (v 13) (carry_here 7 9)
    [Z; S0; a; b; rhs left_now; rhs right_now; lwhisker Z Z (tm h) S0 a b (v 8);
     pf left_now; pf left_done; pf right_now; pf right_done; left_comparison; right_comparison; v 8; from_identity].
Definition proof := carry_comparison.
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End AtIdentity.
Print Assumptions AtIdentity.proof_ok.
