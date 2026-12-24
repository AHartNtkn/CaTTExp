(* Compare restriction along a composite label with the ordinary test
   change that uses the reflexive comparison of that label. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.Subst Core.Equations Core.FibData.
From CaTTExp Require Core.PullbackComposition Core.PullbackTestChangeMap Core.PullbackTestConeChange.
From CaTTExp Require Core.PullbackConeCellChange.
Import ListNotations.
Import PullbackTestConeChange.

Module Cone := PullbackConeCellChange.
Module Change := PullbackTestChangeMap.
Module Composition := PullbackComposition.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Module IdentityLabel.
Local Definition A := v 0.
Local Definition D := v 1.
Local Definition B := v 2.
Local Definition S := v 3.
Local Definition r := mp A D (v 4).
Local Definition g := mp D B (v 5).
Local Definition b := mp B S (v 6).
Local Definition d := eqn A S (v 7) (tm (cmp r (cmp g b))) (v 8).
Definition pullback_test_identity_label_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 0 3; eq_ty d].
Definition ordinary := pullback_test_changed_cone r g b d (same cell (cmp g b)).
Definition canonical := thn cell d (turn cell (assoc cell r g b)).
Definition pullback_test_identity_label_type :=
  eqv (eq_ty canonical) (pf ordinary) (pf canonical).
Definition pullback_test_identity_label :=
  coh_ cell pullback_test_identity_label_context pullback_test_identity_label_type (ids 9).
Theorem pullback_test_identity_label_ok :
  ok_tm K bare_kernel pullback_test_identity_label_context
    pullback_test_identity_label pullback_test_identity_label_type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End IdentityLabel.

Local Abbreviation G := Composition.consecutive_restriction_context.
Local Abbreviation A := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation B := (v 3).
Local Abbreviation D := (v 5).
Local Definition u := mp A S0 (v 2).
Local Definition b := mp B S0 (v 4).
Local Definition g := mp D B (v 6).
Local Definition w := cmp g b.
Local Definition F := pull st A S0 (tm u) D (tm w).
Local Definition P := pull st A S0 (tm u) B (tm b).
Local Definition on_A := mp F A (p_up st A S0 (tm u) D (tm w)).
Local Definition on_D := mp F D (p_down st A S0 (tm u) D (tm w)).
Local Definition d := eqn F S0 (tm (cmp on_A u)) (tm (cmp on_D w)) (p_cell st A S0 (tm u) D (tm w)).
Local Definition unit_label := same cell w.
Local Definition test_args := subs [A; S0; tm u; D; tm w; B; tm b; tm g; pf unit_label].
Local Definition test_map := mp F P (subst_tm Change.pullback_test_change test_args).
Local Definition restriction := mp F P Composition.composite_restriction_first_leg.
Local Definition ordinary := PullbackTestConeChange.pullback_test_changed_cone on_D g b d unit_label.
Local Definition canonical := Composition.composite_cone.
Local Definition reading_args := subs [F; D; B; S0; tm on_D; tm g; tm b; lhs d; pf d].
Local Definition reading := subst_tm IdentityLabel.pullback_test_identity_label reading_args.
Local Lemma reading_ok :
  ok_tm K bare_kernel G reading (eqv (eq_ty ordinary) (pf ordinary) canonical).
Proof.
  assert (args : ok_sub K bare_kernel G reading_args IdentityLabel.pullback_test_identity_label_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ IdentityLabel.pullback_test_identity_label_ok).
Qed.
Local Definition prefix := subs [A; S0; tm u; B; tm b; F; tm on_A; tm (cmp on_D g); pf ordinary; canonical].
Local Definition cone_args := sub_extend prefix reading.
Local Lemma cone_args_ok : ok_sub K bare_kernel G cone_args Cone.pullback_cone_cell_change_context.
Proof.
  apply ok_snoc; [|exact reading_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity.
Qed.
Definition pullback_test_composite_restriction :=
  subst_tm Cone.pullback_cone_cell_change cone_args.
Theorem pullback_test_composite_restriction_ok :
  ok_tm K bare_kernel G pullback_test_composite_restriction (eqv (hom F P) (tm test_map) (tm restriction)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ Cone.pullback_cone_cell_change_ok).
Qed.
Local Definition comparison := eqn F P (tm test_map) (tm restriction) pullback_test_composite_restriction.
Local Definition output (right : bool) :=
  if right then mp P B (p_down st A S0 (tm u) B (tm b)) else mp P A (p_up st A S0 (tm u) B (tm b)).
Local Definition leg (right : bool) := if right then tm (cmp on_D g) else tm on_A.
Local Definition test_triangle right :=
  eqn F (cod_ (output right)) (leg right) (tm (cmp test_map (output right)))
    (subst_tm (if right then Change.pullback_test_change_test else Change.pullback_test_change_family) test_args).
Local Definition restriction_triangle right :=
  eqn F (cod_ (output right)) (leg right) (tm (cmp restriction (output right)))
    (if right then Composition.composite_restriction_first_over_right else Composition.composite_restriction_first_over_left).
Local Definition actual right := post_ cell comparison (output right).
Local Definition prescribed right := thn cell (turn cell (test_triangle right)) (restriction_triangle right).
Definition pullback_test_composite_restriction_at_type right :=
  eqv (eq_ty (actual right)) (pf (actual right)) (pf (prescribed right)).
Definition pullback_test_composite_restriction_at right :=
  subst_tm (Cone.pullback_cone_cell_change_at right) cone_args.
Theorem pullback_test_composite_restriction_at_ok right :
  ok_tm K bare_kernel G (pullback_test_composite_restriction_at right) (pullback_test_composite_restriction_at_type right).
Proof.
  destruct right; exact (tm_subst K bare_kernel _ _ _ cone_args_ok eq_refl _ _ (Cone.pullback_cone_cell_change_at_ok _)).
Qed.
Print Assumptions pullback_test_composite_restriction_ok.
Print Assumptions pullback_test_composite_restriction_at_ok.
