(* Change of base for comma extensions, through ordinary pullbacks. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.Subst Core.LastLifts
  Core.Desc Core.CarrierData Core.Structures Core.StructureNames Core.GroupoidPullback
  Core.CommaPullbackInverse Core.CommaPullbackOtherInverse
  Core.PullbackComposition Core.PullbackCompositeRoundTrip.
From CaTTExp Require Import Core.ConsecutiveOuterRoundTrip Core.InverseCompositionOverBase.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 3).
Local Abbreviation S := (v 5).
Local Abbreviation p := (v 2).
Local Abbreviation u := (v 4).
Local Abbreviation w := (v 6).
Local Definition composite := comp S R w B u.
Local Definition P := pull st A B p R u.
Local Definition r := p_down st A B p R u.
Local Definition F := pull st A B p S composite.
Local Definition Q := pull st P R r S w.
Definition composite_comma := ext_head st true A B p S composite.
Definition consecutive_comma := ext_head st true P R r S w.
Local Abbreviation E := composite_comma.
Local Abbreviation D := consecutive_comma.

Definition comma_consecutive_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 3;
    datum_c st B; datum_r st cell B 7; datum_c st R; datum_r st cell R 9].
Local Abbreviation G := comma_consecutive_context.
Local Definition bspan := [A; B; p; S; composite].
Local Definition rspan := [P; R; r; S; w].
Local Definition bargs := subs (bspan ++ [v 7; v 8]).
Local Definition rargs := subs (rspan ++ [v 9; v 10]).
Local Lemma bargs_ok : ok_sub K bare_kernel G bargs groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma rargs_ok : ok_sub K bare_kernel G rargs groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma restriction_args_ok : ok_sub K bare_kernel G (ids 7) consecutive_restriction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Local Definition comma_projection span :=
  at_head st s_gen false 5 7 (sig_ix (ext_sig true (K := K))) (subs span).
Definition composite_comma_projection := comma_projection bspan.
Definition consecutive_comma_projection := comma_projection rspan.
Local Definition f := p_down st A B p S composite.
Local Definition q := p_down st P R r S w.

Local Definition ef := subst_tm comma_to_pullback bargs.
Local Definition fe := subst_tm pullback_to_comma bargs.
Local Definition fq := composite_restriction_map.
Local Definition qf := consecutive_restriction_map.
Local Definition qd := subst_tm pullback_to_comma rargs.
Local Definition dq := subst_tm comma_to_pullback rargs.
Local Definition eft := subst_tm comma_to_pullback_right bargs.
Local Definition fet := subst_tm pullback_to_comma_right bargs.
Local Definition fqt := composite_restriction_over_base.
Local Definition qft := consecutive_restriction_over_base.
Local Definition qdt := subst_tm pullback_to_comma_right rargs.
Local Definition dqt := subst_tm comma_to_pullback_right rargs.

Local Definition ef_id := subst_tm comma_pullback_round_trip bargs.
Local Definition fe_id := subst_tm (projT1 pullback_comma_round_trip) bargs.
Local Definition fq_id := subst_tm composite_pullback_round_trip (ids 7).
Local Definition qf_id := subst_tm consecutive_pullback_round_trip (ids 7).
Local Definition qd_id := subst_tm (projT1 pullback_comma_round_trip) rargs.
Local Definition dq_id := subst_tm comma_pullback_round_trip rargs.

(* Compose the comparison for B with the comparison of pullbacks. *)
Local Definition first_maps := [E; F; Q; S; ef; fe; fq; qf].
Local Definition first_args :=
  subs (first_maps ++ [ef_id; fe_id; fq_id; qf_id;
    composite_comma_projection; f; q; eft; fet; fqt; qft]).
Local Lemma first_prefix_ok :
  ok_sub K bare_kernel G (subs first_maps) (Brep.take 8 inverse_composition_over_base_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma first_args_ok :
  ok_sub K bare_kernel G first_args inverse_composition_over_base_context.
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ consecutive_restriction_over_base_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ composite_restriction_over_base_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ bargs_ok eq_refl _ _ pullback_to_comma_right_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ bargs_ok eq_refl _ _ comma_to_pullback_right_ok)].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G q (hom Q S)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G f (hom F S)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G composite_comma_projection (hom E S)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ consecutive_pullback_round_trip_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction_args_ok eq_refl _ _ composite_pullback_round_trip_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ bargs_ok eq_refl _ _ (projT2 pullback_comma_round_trip))].
  apply ok_snoc.
  - exact first_prefix_ok.
  - exact (tm_subst K bare_kernel _ _ _ bargs_ok eq_refl _ _ comma_pullback_round_trip_ok).
Qed.

Local Definition eq_map := comp E F ef Q fq.
Local Definition qe_map := comp Q F qf E fe.
(* Then use the comparison for R in the opposite direction. *)
Local Definition second_maps := [E; Q; D; S; eq_map; qe_map; qd; dq].
Local Definition second_args :=
  subs (second_maps ++ [
    subst_tm forward_backward first_args; subst_tm backward_forward first_args; qd_id; dq_id;
    composite_comma_projection; q; consecutive_comma_projection;
    subst_tm composed_forward_over_base first_args; subst_tm composed_backward_over_base first_args;
    qdt; dqt]).
Local Lemma second_prefix_ok :
  ok_sub K bare_kernel G (subs second_maps) (Brep.take 8 inverse_composition_over_base_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma second_args_ok :
  ok_sub K bare_kernel G second_args inverse_composition_over_base_context.
Proof.
  destruct inverse_composition_over_base_ok as [[[forward_id backward_id] forward_triangle] backward_triangle].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ rargs_ok eq_refl _ _ comma_to_pullback_right_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ rargs_ok eq_refl _ _ pullback_to_comma_right_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ backward_triangle)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ forward_triangle)].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G consecutive_comma_projection (hom D S)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G q (hom Q S)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G composite_comma_projection (hom E S)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ rargs_ok eq_refl _ _ comma_pullback_round_trip_ok)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ rargs_ok eq_refl _ _ (projT2 pullback_comma_round_trip))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ backward_id)].
  apply ok_snoc; [exact second_prefix_ok|exact (tm_subst K bare_kernel _ _ _ first_args_ok eq_refl _ _ forward_id)].
Qed.

Definition comma_restriction_to_consecutive := comp E Q eq_map D qd.
Definition comma_restriction_to_composite := comp D Q dq E qe_map.
Definition comma_composite_round_trip := subst_tm forward_backward second_args.
Definition comma_consecutive_round_trip := subst_tm backward_forward second_args.
Definition comma_to_consecutive_over_base := subst_tm composed_forward_over_base second_args.
Definition comma_to_composite_over_base := subst_tm composed_backward_over_base second_args.

Theorem comma_consecutive_restriction_ok :
  (ok_tm K bare_kernel G comma_restriction_to_consecutive (hom E D) *
   ok_tm K bare_kernel G comma_restriction_to_composite (hom D E) *
   ok_tm K bare_kernel G comma_composite_round_trip
    (eqv (hom E E) (comp E D comma_restriction_to_consecutive E comma_restriction_to_composite)
      (unit_ star E)) *
   ok_tm K bare_kernel G comma_consecutive_round_trip
    (eqv (hom D D) (comp D E comma_restriction_to_composite D comma_restriction_to_consecutive)
      (unit_ star D)) *
   ok_tm K bare_kernel G comma_to_consecutive_over_base
    (eqv (hom E S) composite_comma_projection
      (comp E D comma_restriction_to_consecutive S consecutive_comma_projection)) *
   ok_tm K bare_kernel G comma_to_composite_over_base
    (eqv (hom D S) consecutive_comma_projection
      (comp D E comma_restriction_to_composite S composite_comma_projection)))%type.
Proof.
  destruct inverse_composition_over_base_ok as [[[forward_id backward_id] forward_triangle] backward_triangle].
  repeat split.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - exact (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ forward_id).
  - exact (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ backward_id).
  - exact (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ forward_triangle).
  - exact (tm_subst K bare_kernel _ _ _ second_args_ok eq_refl _ _ backward_triangle).
Qed.

Print Assumptions comma_consecutive_restriction_ok.
