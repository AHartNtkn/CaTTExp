(* The projection law of the ordinary last unit. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.Desc Core.LastLifts
  Core.Structures Core.StructureNames Core.PointMorphisms.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).

Section Unit.
Variable directed right : bool.
Local Definition E := if directed then ext_sig true (K := K) else pull_sig (K := K).
Local Definition ix := sig_ix E.
Local Definition W := v 5.
Local Definition j := if right then 7 else 6.
Local Definition X := if right then v 3 else v 0.
Local Definition U := at_head st s_form false 5 5 ix (ids 5).
Local Definition projection := mp U X (at_head st s_gen false 5 j ix (ids 5)).
Local Definition lifting := at_head st s_lift false 5 5 ix (ids 9).
Local Definition motive := eqv (hom W U) lifting (v 9).
Local Definition unit_ix := d_ctx E [] (d_ty motive d_nil).
Local Definition centre := refl_ cell (hom W U) lifting.
Local Definition unit := former (st (mk_st s_unit false 5 0)) unit_ix (sub_extend (ids 13) centre).
Local Definition beta := former (st (mk_st s_unit_beta false 5 0)) unit_ix (sub_extend (ids 9) centre).
Local Definition substitution_at_lift := lift_sub st false 5 ix E.
Local Definition unit_at_lift := subst_tm unit substitution_at_lift.
Local Definition params := Row 0 5.
Local Definition source := Row 5 4.
Local Definition target := last_all st 5 E params.
Local Definition components := Row 9 4.
Local Definition usual := usual_op 5 E j params source target components X.
Local Definition canonical := lk 5 E params source j X.

Local Definition at_centre :=
  let s := mp (v 0) (v 1) (v 3) in let p := mp (v 1) (v 2) (v 4) in
  let a := eqn (v 0) (v 1) (tm s) (tm s) (v 5) in
  let L := eqn (v 0) (v 2) (v 7) (tm (cmp s p)) (v 8) in
  let projected := post_ cell a p in
  FibData.under cell
    [star; star; star; ob 0 1; ob 1 2; eq_ty a;
     eqv (eq_ty a) (v 5) (refl_ cell (ob 0 1) (v 3)); ob 0 2; eq_ty L]
    (eq_ty projected) (pf projected) (pf (thn cell (turn cell L) L))
    [W; U; X; lifting; tm projection; unit_at_lift; beta; lhs canonical; pf canonical].

Definition cone_unit_context := ucx st cell bare_same (@multimap Empty_set) false 5 ix E.
Local Definition at_projection := post_ cell (eqn W U lifting (v 9) unit) projection.
Definition cone_unit_projection_type :=
  eqv (eq_ty at_projection) (pf at_projection) (pf (thn cell (turn cell canonical) usual)).
Definition cone_unit_projection :=
  former (st (mk_st s_unit false 5 0))
    (d_ctx E [] (d_ty cone_unit_projection_type d_nil)) (sub_extend (ids 13) at_centre).

Local Definition generators := gen_sub st false 5 ix E.
Local Definition generated_unit := usual_unit st cell bare_same (@multimap Empty_set) false 5 5 ix.
Local Definition generated_arguments :=
  match generated_unit with
  | former _ _ args => subs (map (sub_lookup args) (seq 0 13))
  | _ => sub_empty
  end.
Local Definition generated_lift := subst_tm lifting generators.
Local Definition generated_leg := subst_tm (tm projection) generators.
Local Definition generated_canonical := subst_tm (pf canonical) generators.
Local Definition generated_usual := subst_tm (pf usual) generated_arguments.
Local Definition generated_projection := post_ cell
  (eqn U U generated_lift (unit_ star U) generated_unit) projection.
Local Definition generated_leg_unit := turn cell (one_l cell (mp U X generated_leg)).
Local Definition chosen_right := eqn U X generated_leg (lhs generated_projection) generated_canonical.
Local Definition expected_projection := thn cell (turn cell chosen_right) generated_leg_unit.
Local Definition generated_usual_comparison :=
  subst_tm (usual_one 5 E j params source X) generators.

Local Definition combine_context :=
  let H := ob 0 1 in
  let L := eqv H (v 3) (v 2) in
  let R := eqv H (v 3) (v 4) in
  let T := eqv H (v 2) (v 4) in
  let e i := thn cell (turn cell (eqn (v 0) (v 1) (v 3) (v 2) (v 5)))
    (eqn (v 0) (v 1) (v 3) (v 4) (v i)) in
  ctx_of [star; star; H; H; H; L; R; R; T;
    eqv T (v 8) (pf (e 6)); eqv R (v 6) (v 7)].
Local Definition combine :=
  let H := ob 0 1 in
  let C := eqv H (v 2) (v 4) in
  let target := pf (thn cell (turn cell (eqn (v 0) (v 1) (v 3) (v 2) (v 5)))
    (eqn (v 0) (v 1) (v 3) (v 4) (v 7))) in
  coh_ cell combine_context (eqv C (v 8) target) (ids 11).

Definition generated_cone_unit_projection :=
  subst_tm combine (subs [U; X; lhs generated_projection; generated_leg; rhs generated_projection;
    generated_canonical; generated_usual; pf generated_leg_unit; pf generated_projection;
    subst_tm cone_unit_projection generated_arguments; generated_usual_comparison]).
Definition generated_cone_unit_projection_type :=
  eqv (eq_ty generated_projection) (pf generated_projection) (pf expected_projection).
End Unit.

Theorem cone_unit_projection_ok directed right :
  ok_tm K bare_kernel (cone_unit_context directed) (cone_unit_projection directed right)
    (cone_unit_projection_type directed right).
Proof. destruct directed, right; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Theorem generated_cone_unit_projection_ok directed right :
  ok_tm K bare_kernel (Brep.take 5 (E directed)) (generated_cone_unit_projection directed right)
    (generated_cone_unit_projection_type directed right).
Proof. destruct directed, right; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions cone_unit_projection_ok.
Print Assumptions generated_cone_unit_projection_ok.
