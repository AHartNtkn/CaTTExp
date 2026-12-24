(* Read the round trips using the same family triangles as dependent
   product evaluation and lifting. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations Core.Structures
  Core.Desc Core.GroupoidPullback Core.PointMorphisms.
From CaTTExp Require Core.ConeLegReadings Core.CommaLegReadings Core.CommaPullbackInverse
  Core.CommaPullbackOtherInverse Core.CommaRoundTripProjection Core.PullbackRoundTripProjection Core.PullLifts.
From CaTTExp Require Core.SectionMapProjection Core.SectionConeReconstruction.
Import ListNotations.
Module Comma := CommaRoundTripProjection.
Module Pull := PullbackRoundTripProjection.
Module PtoC := CommaPullbackInverse.
Module CtoP := CommaPullbackOtherInverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := groupoid_span_context.
Local Lemma span_ok : ok_ctx K bare_kernel G.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition A := v 0.
Local Definition C := CtoP.E.
Local Definition P := CtoP.P.
Local Definition c := mp C A CtoP.left.
Local Definition p := mp P A CtoP.e.
Local Definition z := CtoP.p.
Local Definition q := CtoP.q.
Local Definition z_standard := eqn C A (tm c) (tm (cmp z p)) comma_to_pullback_left.
Local Definition q_standard := eqn P A (tm p) (tm (cmp q c)) pullback_to_comma_left.
Local Definition z_displayed := CtoP.left_change.
Local Definition q_displayed := Comma.q_beta false.
Local Definition q_carried := Pull.q_beta false.

Local Definition z_args := subs (CtoP.span ++ [C; CtoP.left; CtoP.right; CtoP.pi]).
Local Definition q_args := GroupoidPullback.lift_arguments.
Local Definition z_law := subst_tm (ConeLegReadings.cone_lift_leg_agreement false false) z_args.
Local Definition q_law := subst_tm (ConeLegReadings.cone_lift_leg_agreement true false) q_args.
Local Definition q_carried_law := subst_tm (CommaLegReadings.comma_lift_leg_readings_comparison false) PtoC.comma_args.

Local Lemma z_law_ok : ok_tm K bare_kernel G z_law
  (eqv (eq_ty z_standard) (pf z_standard) (pf z_displayed)).
Proof.
  assert (args : ok_sub K bare_kernel G z_args (ConeLegReadings.cone_signature false)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (ConeLegReadings.cone_lift_leg_agreement_ok false false)).
Qed.
Local Lemma q_law_ok : ok_tm K bare_kernel G q_law
  (eqv (eq_ty q_standard) (pf q_standard) (pf q_displayed)).
Proof.
  assert (args : ok_sub K bare_kernel G q_args (ConeLegReadings.cone_signature true)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (ConeLegReadings.cone_lift_leg_agreement_ok true false)).
Qed.
Local Lemma q_carried_law_ok : ok_tm K bare_kernel G q_carried_law
  (eqv (eq_ty q_standard) (pf q_carried) (pf q_standard)).
Proof. exact (tm_subst K bare_kernel _ _ _ PtoC.comma_args_ok eq_refl _ _
  (CommaLegReadings.comma_lift_leg_readings_comparison_ok false)). Qed.

Module LegCongruence.
Local Definition H := ob (K := K) 0 1.
Local Definition F := ob (K := K) 1 2.
Local Definition g := mp (v 0) (v 1) (v 3).
Local Definition left i := eqn (v 0) (v 2) (v 6) (tm (cmp g (mp (v 1) (v 2) (v 4)))) (v i).
Local Definition right i := eqn (v 1) (v 2) (v 4) (v 5) (v i).
Local Definition base := eqn (v 0) (v 2) (v 7) (tm (cmp g (mp (v 1) (v 2) (v 5)))) (v 8).
Local Definition tail := eqn (v 0) (v 2) (v 6) (v 9) (v 10).
Local Definition combine i j := path cell base [pre_ cell g (turn cell (right j)); turn cell (left i); tail].
Definition context :=
  ctx_of [star; star; star; H; F; F; ob 0 2; ob 0 2; eq_ty base; ob 0 2; eq_ty tail;
    eq_ty (left 11); eq_ty (left 12); eq_ty (right 13); eq_ty (right 14);
    eqv (eq_ty (left 11)) (v 11) (v 12); eqv (eq_ty (right 13)) (v 13) (v 14)].
Definition type := eqv (eq_ty (combine 11 13)) (pf (combine 11 13)) (pf (combine 12 14)).
Definition proof := coh_ cell context type (ids 17).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End LegCongruence.

Local Definition reverse_args (a b : @eq_ K) k := subs [from a; to a; lhs a; rhs a; pf a; pf b; k].
Local Definition z_reverse := subst_tm SectionMapProjection.inverse_comparison
  (reverse_args z_standard z_displayed z_law).
Local Definition q_reverse := subst_tm SectionMapProjection.inverse_comparison
  (reverse_args q_standard q_displayed q_law).
Local Lemma z_reverse_ok : ok_tm K bare_kernel G z_reverse
  (eqv (eq_ty z_standard) (pf z_displayed) (pf z_standard)).
Proof.
  assert (args : ok_sub K bare_kernel G (reverse_args z_standard z_displayed z_law) SectionMapProjection.inverse_context).
  { apply ok_snoc; [|exact z_law_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ SectionMapProjection.inverse_comparison_ok).
Qed.
Local Lemma q_reverse_ok : ok_tm K bare_kernel G q_reverse
  (eqv (eq_ty q_standard) (pf q_displayed) (pf q_standard)).
Proof.
  assert (args : ok_sub K bare_kernel G (reverse_args q_standard q_displayed q_law) SectionMapProjection.inverse_context).
  { apply ok_snoc; [|exact q_law_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ SectionMapProjection.inverse_comparison_ok).
Qed.

Section Direction.
Variable on_comma : bool.
Local Definition g := if on_comma then z else q.
Local Definition h := if on_comma then q else z.
Local Definition pX := if on_comma then c else p.
Local Definition gamma := if on_comma then z_standard else q_standard.
Local Definition delta := if on_comma then q_standard else z_standard.
Local Definition gamma_raw := if on_comma then z_displayed else q_carried.
Local Definition delta_raw := if on_comma then q_displayed else z_displayed.
Local Definition gamma_law := if on_comma then z_reverse else q_carried_law.
Local Definition delta_law := if on_comma then q_reverse else z_reverse.
Local Definition start := assoc cell g h pX.
Local Definition tail := turn cell (one_l cell pX).
Local Definition projected := if on_comma then Comma.projected false else Pull.projected false.
Local Definition raw_path :=
  if on_comma then thn cell (Comma.front false) (Comma.back false)
  else thn cell (Pull.front false) (Pull.back false).
Local Definition usual_path := path cell start [pre_ cell g (turn cell delta); turn cell gamma; tail].
Local Definition raw_law := if on_comma then Comma.comma_round_trip_at_projection false else Pull.pullback_round_trip_at_projection false.
Local Definition congr_args :=
  subs [dom g; cod_ g; A; tm g; lhs delta; rhs delta; lhs gamma; lhs start; pf start;
    rhs tail; pf tail; pf gamma_raw; pf gamma; pf delta_raw; pf delta; gamma_law; delta_law].
Local Definition converted := subst_tm LegCongruence.proof congr_args.
Local Definition join_args := subs [dom g; A; lhs projected; rhs projected; pf projected;
  pf raw_path; raw_law; pf usual_path; converted].
Definition comma_pullback_family_round_trip := subst_tm SectionConeReconstruction.join_proof join_args.
End Direction.

Local Lemma congr_args_ok on_comma : ok_sub K bare_kernel G (congr_args on_comma) LegCongruence.context.
Proof.
  destruct on_comma.
  - apply ok_snoc; [|exact q_reverse_ok].
    apply ok_snoc; [|exact z_reverse_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply ok_snoc; [|exact z_reverse_ok].
    apply ok_snoc; [|exact q_carried_law_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma compared_endpoints T a b : ok_ty K bare_kernel G (eqv T a b) ->
  (ok_tm K bare_kernel G a T * ok_tm K bare_kernel G b T)%type.
Proof. inversion 1; subst; auto. Qed.

Theorem comma_pullback_family_round_trip_ok on_comma :
  ok_tm K bare_kernel G (comma_pullback_family_round_trip on_comma)
    (eqv (eq_ty (projected on_comma)) (pf (projected on_comma)) (pf (usual_path on_comma))).
Proof.
  assert (args : ok_sub K bare_kernel G (join_args on_comma) SectionConeReconstruction.join_rule).
  { apply ok_snoc.
    2: { destruct on_comma.
         - exact (tm_subst K bare_kernel _ _ _ (congr_args_ok true) eq_refl _ _ LegCongruence.proof_ok).
         - exact (tm_subst K bare_kernel _ _ _ (congr_args_ok false) eq_refl _ _ LegCongruence.proof_ok). }
    destruct on_comma.
    - apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity].
      apply ok_snoc; [|exact (Comma.comma_round_trip_at_projection_ok false)].
      pose proof (typed_type K bare_kernel G _ _ span_ok
        (Comma.comma_round_trip_at_projection_ok false)) as typed.
      apply ok_snoc.
      2: { exact (snd (compared_endpoints _ _ _ typed)). }
      apply ok_snoc.
      2: { exact (fst (compared_endpoints _ _ _ typed)). }
      apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
        (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
    - apply ok_snoc; [|refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity].
      apply ok_snoc; [|exact (Pull.pullback_round_trip_at_projection_ok false)].
      pose proof (typed_type K bare_kernel G _ _ span_ok
        (Pull.pullback_round_trip_at_projection_ok false)) as typed.
      apply ok_snoc.
      2: { exact (snd (compared_endpoints _ _ _ typed)). }
      apply ok_snoc.
      2: { exact (fst (compared_endpoints _ _ _ typed)). }
      apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
        (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  destruct on_comma;
    exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ SectionConeReconstruction.join_proof_ok).
Qed.
Print Assumptions comma_pullback_family_round_trip_ok.
