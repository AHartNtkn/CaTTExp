(* Read the two ways around a based section square at the ambient
   groupoid, using the same label for both composite tests. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Cells Core.Subst Core.Equations Core.PullbackTestComposeCone.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition D := v 0.
Local Definition X := v 1.
Local Definition Y := v 2.
Local Definition B := v 3.
Local Definition S := v 4.
Local Definition source := mp D X (v 5).
Local Definition base := mp D B (v 6).
Local Definition forget := mp X Y (v 7).
Local Definition choose := mp B Y (v 8).
Local Definition pX := mp X S (v 9).
Local Definition pY := mp Y S (v 10).
Local Definition b := mp B S (v 11).
Local Definition forget_over := eqn X S (tm pX) (tm (cmp forget pY)) (v 12).
Local Definition choose_over := eqn B S (tm b) (tm (cmp choose pY)) (v 13).
Local Definition square := eqn D Y (tm (cmp source forget)) (tm (cmp base choose)) (v 14).
Definition based_section_test_triangle_context :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 0 3; ob 1 2; ob 3 2;
    ob 1 4; ob 2 4; ob 3 4; eq_ty forget_over; eq_ty choose_over; eq_ty square].

Definition ambient := path cell (pre_ cell base choose_over)
  [turn cell (assoc cell base choose pY); turn cell (post_ cell square pY);
    assoc cell source forget pY; pre_ cell source (turn cell forget_over)].
Definition left_triangle := pullback_test_composite_label source forget pY ambient forget_over.
Definition right_triangle := thn cell (pre_ cell base choose_over) (turn cell (assoc cell base choose pY)).
Definition transported := thn cell left_triangle (post_ cell square pY).
Definition based_section_test_triangle_type :=
  eqv (eq_ty right_triangle) (pf transported) (pf right_triangle).
Theorem left_triangle_ok : ok_tm K bare_kernel based_section_test_triangle_context
  (pf left_triangle) (eq_ty left_triangle).
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem right_triangle_ok : ok_tm K bare_kernel based_section_test_triangle_context
  (pf right_triangle) (eq_ty right_triangle).
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.

Module WhiskerInverse.
Local Definition f := mp (v 0) (v 1) (v 3).
Local Definition d := eqn (v 1) (v 2) (v 4) (v 5) (v 6).
Local Definition direction := pre_ cell f (turn cell d).
Definition context := ctx_of [star; star; star; ob 0 1; ob 1 2; ob 1 2; eq_ty d].
Definition type := eqv (eq_ty direction) (pf direction) (pf (turn cell (pre_ cell f d))).
Definition proof := coh_ cell context type (ids 7).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End WhiskerInverse.

Module Cancel.
Local Definition H : Ty K := ob 0 1.
Local Definition e i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
Local Definition a := e 2 3 7.
Local Definition d := e 4 3 8.
Local Definition l := e 4 5 9.
Local Definition f := e 6 5 10.
Local Definition r := e 5 6 11.
Local Definition start := path cell a [turn cell d; l; r; f; turn cell l; d].
Definition context := ctx_of [star; star; H; H; H; H; H; eq_ty a; eq_ty d; eq_ty l;
  eq_ty f; eq_ty r; eqv (eq_ty r) (pf r) (pf (turn cell f))].
Definition type := eqv (eq_ty a) (pf start) (pf a).
Definition proof := coh_ cell context type (ids 13).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Cancel.

Local Definition whisker_args := subs [D; X; S; tm source; lhs forget_over; rhs forget_over; pf forget_over].
Local Definition whisker := subst_tm WhiskerInverse.proof whisker_args.
Local Lemma whisker_ok : ok_tm K bare_kernel based_section_test_triangle_context whisker
  (eqv (eq_ty (pre_ cell source (turn cell forget_over))) (pf (pre_ cell source (turn cell forget_over)))
    (pf (turn cell (pre_ cell source forget_over)))).
Proof.
  assert (args : ok_sub K bare_kernel based_section_test_triangle_context whisker_args WhiskerInverse.context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ WhiskerInverse.proof_ok).
Qed.
Local Definition cancel_args :=
  let a := right_triangle in let d := post_ cell square pY in
  let l := assoc cell source forget pY in let f := pre_ cell source forget_over in
  subs [D; S; lhs a; rhs a; lhs d; rhs l; lhs f; pf a; pf d; pf l; pf f;
    pf (pre_ cell source (turn cell forget_over)); whisker].
Definition based_section_test_triangle := subst_tm Cancel.proof cancel_args.
Theorem based_section_test_triangle_ok :
  ok_tm K bare_kernel based_section_test_triangle_context
    based_section_test_triangle based_section_test_triangle_type.
Proof.
  assert (args : ok_sub K bare_kernel based_section_test_triangle_context cancel_args Cancel.context).
  { apply ok_snoc; [|exact whisker_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ Cancel.proof_ok).
Qed.
Print Assumptions left_triangle_ok.
Print Assumptions right_triangle_ok.
Print Assumptions based_section_test_triangle_ok.
