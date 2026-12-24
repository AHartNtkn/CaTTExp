(* Project an indexed tensor to any factor, with its triangle over S. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.Equations
  Core.BinaryProductGroupoid.
From CaTTExp Require Import Core.OrderedProductDiagonals Core.IndexedTensorFormation
  Core.IndependentTensorCoordinates Core.PullbackLabelComparison.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).

Section Projections.
Context (G : Ctx K) (wf : ok_ctx K bare_kernel G) (base : groupoid_at G).
Local Abbreviation S0 := (groupoid_object base).
Local Abbreviation families := (list (family_over G S0)).
Local Abbreviation tensor := (tensor_over_groupoid G base).

Record indexed_factor_map (xs : families) (factor : family_over G S0) := {
  indexed_factor_projection : Tm K;
  indexed_factor_triangle : Tm K;
  indexed_factor_projection_ok :
    ok_tm K bare_kernel G indexed_factor_projection (hom (family_total (tensor xs)) (family_total factor));
  indexed_factor_triangle_ok :
    let T := family_total (tensor xs) in
    ok_tm K bare_kernel G indexed_factor_triangle
      (eqv (hom T S0) (comp T (family_total factor) indexed_factor_projection S0 (family_projection factor))
        (family_projection (tensor xs)))
}.

Definition indexed_tensor_factor (xs : families) i a :
  nth_error xs i = Some a -> indexed_factor_map xs a.
Proof.
  intros found. destruct xs as [|b [|c xs]].
  - now destruct i.
  - destruct i as [|i]; [|now destruct i].
    cbn [nth_error] in found. injection found as ->.
    pose (p := mp (family_total a) S0 (family_projection a)).
    pose proof (good_one_l G p
      ((family_total_ok a, groupoid_object_ok _ base), family_projection_ok a)) as [[left _] _].
    refine {| indexed_factor_projection := unit_ star (family_total a);
              indexed_factor_triangle := pf (one_l cell p) |}.
    + exact (snd (good_id G _ (family_total_ok a))).
    + exact left.
  - set (whole := b :: c :: xs) in *.
    set (n := length whole).
    assert (bound : i < n).
    { apply (proj1 (nth_error_Some whole i)). now rewrite found. }
    pose (independent := independently_labelled_tensor G base whole).
    pose (X := family_total independent).
    pose (Q := ordered_power base n).
    pose (f := family_projection independent).
    pose (d := ordered_diagonal base n).
    pose (P := family_total (tensor whole)).
    pose (coordinate := ordered_power_coordinate base n i).
    pose (p := p_up st X Q f S0 d).
    pose (q := family_projection (tensor whole)).
    destruct (independently_labelled_tensor_factor G wf base whole i a found) as [r over dr dover].
    pose (r' := mp X (family_total a) r).
    pose (a' := mp (family_total a) S0 (family_projection a)).
    pose (u := mp S0 Q d).
    pose (coord := mp Q S0 coordinate).
    pose proof (groupoid_object_ok _ base) as s.
    pose proof (groupoid_object_ok _ (finite_groupoid_product G (repeat base n))) as q_ok.
    pose proof (family_total_ok independent) as x_ok.
    pose proof (family_total_ok (tensor whole)) as p_ok.
    pose proof (family_projection_ok (tensor whole)) as q_typed.
    pose proof (ordered_diagonal_ok G base n) as dd.
    pose proof (ordered_power_coordinate_ok G base n i bound) as dc.
    pose (diag := eqn S0 S0 (unit_ star S0) (tm (cmp u coord)) (ordered_diagonal_coordinate base n i)).
    assert (diag_ok : good G diag) by exact (ordered_diagonal_coordinate_ok G base n i wf bound).
    pose proof (good_cmp G r' a' ((x_ok, family_total_ok a), dr)
      ((family_total_ok a, s), family_projection_ok a) eq_refl) as composed.
    pose proof (pullback_label_at G X Q S0 S0 f d coordinate (tm (cmp r' a')) (unit_ star S0)
      over (pf (turn cell diag)) x_ok q_ok s s (family_projection_ok independent) dd dc
      (snd composed) (snd (good_id G _ s)) dover (good_turn G wf _ diag_ok)) as [up checked].
    pose (step := mp P X p).
    pose (proj := mp P S0 q).
    pose proof (good_assoc G step r' a' ((p_ok, x_ok), up)
      ((x_ok, family_total_ok a), dr) ((family_total_ok a, s), family_projection_ok a)
      eq_refl eq_refl) as preliminary.
    pose (bridge := subst_tm pullback_label_comparison
      (subs [X; Q; f; S0; d; S0; coordinate; tm (cmp r' a'); unit_ star S0; over; pf (turn cell diag)])).
    pose (bridge_eq := eqn P S0 (tm (cmp step (cmp r' a'))) (tm (cmp proj (id_ S0))) bridge).
    pose proof (good_thn G wf _ bridge_eq preliminary checked eq_refl eq_refl eq_refl) as start.
    pose proof (good_one_l G proj ((p_ok, s), q_typed)) as [[_ finish] _].
    refine {| indexed_factor_projection := tm (cmp step r');
              indexed_factor_triangle := pf (thn cell (thn cell (assoc cell step r' a') bridge_eq)
                (one_r cell proj)) |}.
    + exact (snd (good_cmp G step r' ((p_ok, x_ok), up)
        ((x_ok, family_total_ok a), dr) eq_refl)).
    + exact (good_thn G wf _ _ start finish eq_refl eq_refl eq_refl).
Defined.
End Projections.

Print Assumptions indexed_tensor_factor.
