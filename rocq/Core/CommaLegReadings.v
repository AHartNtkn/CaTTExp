(* Compare the projection path used to describe the carried comma
   arrow with the ordinary constant-target projection path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Structures Core.StructureNames
  Core.Subst Core.GroupoidFibrations Core.FamilySections Core.PointMorphisms Core.CommaMorphismComparison.
From CaTTExp Require Import Core.CommaLiftComparison.
From CaTTExp Require Core.ConeLegReadings.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition S := ext_sig true (K := K).

Section Leg.
Variable right : bool.
Local Definition j := if right then 2 else 1.
Local Definition i := 5 + j.
Local Definition codomain := v (tgX j).
Local Definition ps := Row 0 5.
Local Definition sg := Row 5 4.
Local Definition ta := Row 9 4.
Local Definition hs := Row 13 4.
Local Definition center_args := one_sub st cell bare_same (@multimap Empty_set) 5 S 9.
Local Definition nat_projection := enX j sg ta hs ps.
Local Definition ordinary_projection := pf (usual_op 5 S i ps sg ta hs codomain).
Definition comma_constant_leg_comparison_type :=
  eqv (comma_leg_comparison_type j) nat_projection ordinary_projection.

Local Definition std_unit := pf (turn cell (one_l cell (mp (v 5) codomain (v i)))).
Local Definition std_nat_unit := bX j sg ps.
Local Definition equal_units :=
  let f := mp (v 0) (v 1) (v 2) in
  let u := turn cell (one_l cell f) in
  FibData.under cell [star; star; ob 0 1] (eq_ty u)
    (GroupoidFibrations.unit_r (v 0) (v 1) (v 2)) (pf u) [v 5; codomain; v i].
Local Definition center :=
  let cod := hom (v 0) (v 1) in
  let P := eqv cod (v 2) (v 3) in
  FibData.under cell [star; star; cod; cod; P; P; P; P;
    eqv P (v 4) (v 5); eqv P (v 5) (v 6); eqv P (v 7) (v 6)]
    P (v 4) (v 7)
    [v 5; codomain; v i; tm (cmp (id_ (v 5)) (mp (v 5) codomain (v i)));
     subst_tm nat_projection center_args; std_nat_unit; std_unit;
     subst_tm ordinary_projection center_args;
     ebX j sg ps; equal_units; usual_one 5 S i ps sg codomain].
Definition comma_constant_leg_comparison :=
  former (st (mk_st s_nat true 5 0))
    (d_ctx S [] (d_ty comma_constant_leg_comparison_type d_nil))
    (sub_extend (ids 17) center).
End Leg.

Theorem comma_constant_leg_comparison_ok right :
  ok_tm K bare_kernel comma_morphism_context (comma_constant_leg_comparison right)
    (comma_constant_leg_comparison_type right).
Proof. destruct right; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions comma_constant_leg_comparison_ok.

(* At a comma lift the naturality reading agrees with the projection
   used by the executable ordinary row. *)

Local Definition generated := gen_sub st false 5 (sig_ix S) S.
Local Definition lift_component k :=
  at_head st (if Nat.eqb k 5 then s_lift else s_lift_cell) false 5 k (sig_ix S) (ids 9).
Local Definition lift_morphism_args :=
  subs (Row 0 9 ++ map (sub_lookup generated) [5; 6; 7; 8] ++ map lift_component [5; 6; 7; 8]).

Local Definition chosen (right : bool) := if right then groupoid_comma_lift_right else groupoid_comma_lift_left.
Local Definition common_projection_type right := ConeLegReadings.projection_type true right.
Local Definition common_reading right := ConeLegReadings.displayed_lift_leg true right.
Local Definition standard_reading right := ConeLegReadings.standard_lift_leg true right.

Local Definition combine_args (right : bool) :=
  let j := if right then 7 else 6 in
  let X := if right then v 3 else v 0 in
  subs [v 5; X; v j; comp (v 5) (sub_lookup generated 5) (lift_component 5) X (sub_lookup generated j);
    chosen right; common_reading right; standard_reading right;
    subst_tm (comma_constant_leg_comparison right) lift_morphism_args; ConeLegReadings.cone_lift_leg_agreement true right].
Local Definition combine_context :=
  let P := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; P; P; P; eqv P (v 4) (v 5); eqv P (v 6) (v 5)].
Local Definition combine_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6).
Local Definition combine := coh_ cell combine_context combine_type (ids 9).

Definition comma_lift_leg_readings_comparison right := subst_tm combine (combine_args right).
Theorem comma_lift_leg_readings_comparison_ok right :
  ok_tm K bare_kernel groupoid_comma_lift_context (comma_lift_leg_readings_comparison right)
    (eqv (common_projection_type right) (chosen right) (standard_reading right)).
Proof. destruct right; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions comma_lift_leg_readings_comparison_ok.
