(* The incoming endpoint of the identity precomposition equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  Presupposition SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRightIdentityTransportAction.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Geometry.
Context (W E a z b d f alpha back source unit : tm).
Local Abbreviation id := (id_ob W).
Local Definition pre_obj Y x := thenm W W Y id x.
Local Definition a0 := pre_obj E a.
Local Definition z0 := pre_obj E z.
Local Definition z_back := inv W E z0 z (unit_l W E z).
Local Definition fixed x := reflT (mapT W E) x.
Local Definition src := chain W E f b d source back.
Local Definition dst := chain W E f b a source unit.
Definition join_type := eqq W E b a unit
  (chain W E b d a back (chain W E d a0 a alpha (unit_l W E a))).

Section FirstField.
Context (variance : sign) (side : side) (m : tm).
Local Abbreviation move_E := (move variance side W E).
Local Definition raw := pre_lift_cell variance side W W E id a z m.
Local Definition m0 := move_E a0 z0 d z0 alpha (fixed z0) raw.
Local Definition m1 := move_E d z0 f z0 src (fixed z0) m0.
Local Definition m2 := move_E f z0 f z (fixed f) z_back m1.
Local Definition result := move_E a z f z dst (fixed z) m.
Definition incoming_identity_field_type := eqT (arrv variance side W E f z) m2 result.
End FirstField.

Section Routes.
Context (X p : tm).
Local Definition on a := thenm W E X a p.
Local Definition post_eq a b h := post W E X p a b h.
Local Definition flat a := assoc3 W W E X id a p.
Local Definition l2 := flat a.
Local Definition r2 := flat z.
Local Definition l3 := post_eq d a0 alpha.
Local Definition r3 := post_eq z0 z0 (fixed z0).
Local Definition l4 := post_eq f d src.
Local Definition r4 := r3.
Local Definition l5 := post_eq f f (fixed f).
Local Definition r5 := post_eq z z0 z_back.
Local Definition L := post_eq f a dst.
Local Definition R := post_eq z z (fixed z).
Local Abbreviation chain_X := (chain W X).
Local Definition longer_l := chain_X (on f) (on f) (on a) l5
  (chain_X (on f) (on d) (on a) l4
    (chain_X (on d) (on a0) (on a) l3
      (chain_X (on a0) (pre_obj X (on a)) (on a) l2 (unit_l W X (on a))))).
Local Definition longer_r := chain_X (on z) (on z0) (on z) r5
  (chain_X (on z0) (on z0) (on z) r4
    (chain_X (on z0) (on z0) (on z) r3
      (chain_X (on z0) (pre_obj X (on z)) (on z) r2 (unit_l W X (on z))))).
Definition incoming_identity_source_type := eqq W X (on f) (on a) longer_l L.
Definition incoming_identity_target_type := eqq W X (on z) (on z) longer_r R.
End Routes.
End Geometry.

Local Definition geometry_parameters :=
  let obj := mapT (v 0) (v 1) in
  [star;star;obj;obj;obj;obj;obj;
   eqm (v 0) (v 1) (v 5) (pre_obj (v 0) (v 1) (v 2));
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 6) (v 4);
   eqm (v 0) (v 1) (v 4) (v 2);
   join_type (v 0) (v 1) (v 2) (v 4) (v 5) (v 7) (v 8) (v 10)].
Local Definition field_parameters variance side := geometry_parameters ++
  [arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition field_template variance side := lower_ty 13
  (incoming_identity_field_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) variance side (v 12)).
Definition incoming_identity_field variance side W E a z b d f alpha back source unit joined m :=
  coh (tel_ctx (field_parameters variance side)) (field_template variance side)
    [m;joined;unit;source;back;alpha;f;d;b;z;a;E;W].

Local Definition source_parameters :=
  let obj := mapT (v 0) (v 1) in
  [star;star;obj;obj;obj;obj;
   eqm (v 0) (v 1) (v 4) (pre_obj (v 0) (v 1) (v 2));
   eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 3) (v 2);
   join_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7) (v 9);
   star;mapT (v 1) (v 11)].
Local Definition source_template := lower_ty 13
  (incoming_identity_source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (v 6) (v 7) (v 8) (v 9) (v 11) (v 12)).
Definition incoming_identity_source W E a b d f alpha back source unit joined X p :=
  coh (tel_ctx source_parameters) source_template
    [p;X;joined;unit;source;back;alpha;f;d;b;a;E;W].

Local Definition target_parameters := [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2)].
Local Definition target_template := lower_ty 5
  (incoming_identity_target_type (v 0) (v 1) (v 3) (v 2) (v 4)).
Definition incoming_identity_target W E X z p :=
  coh (tel_ctx target_parameters) target_template [p;z;X;E;W].

Lemma incoming_identity_field_typed Sigma Gamma variance side W E a z b d f alpha back source unit joined m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d (pre_obj W E a))) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) -> derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma (incoming_identity_field variance side W E a z b d f alpha back source unit joined m)
    (incoming_identity_field_type W E a z b d f alpha back source unit variance side m)).
Proof.
  intros W_type E_type a_type z_type b_type d_type f_type alpha_type back_type source_type unit_type joined_type m_type.
  set (args := [m;joined;unit;source;back;alpha;f;d;b;z;a;E;W]).
  assert (shape : (field_template variance side)[^args] =
    incoming_identity_field_type W E a z b d f alpha back source unit variance side m).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx (field_parameters variance side)) (field_template variance side) args 135 105).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, field_parameters, geometry_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Lemma incoming_identity_source_typed Sigma Gamma W E X a b d f p alpha back source unit joined :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (mapT W E)) -> derivable Sigma (j_tm Gamma f (mapT W E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d (pre_obj W E a))) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) -> derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma (incoming_identity_source W E a b d f alpha back source unit joined X p)
    (incoming_identity_source_type W E a b d f alpha back source unit X p)).
Proof.
  intros W_type E_type X_type a_type b_type d_type f_type p_type alpha_type back_type source_type unit_type joined_type.
  set (args := [p;X;joined;unit;source;back;alpha;f;d;b;a;E;W]).
  assert (shape : source_template[^args] = incoming_identity_source_type W E a b d f alpha back source unit X p).
  { lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx source_parameters) source_template args 130 105).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, source_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Lemma incoming_identity_target_typed Sigma Gamma W E X z p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma (incoming_identity_target W E X z p) (incoming_identity_target_type W E z X p)).
Proof.
  intros W_type E_type X_type z_type p_type.
  set (args := [p;z;X;E;W]).
  assert (shape : target_template[^args] = incoming_identity_target_type W E z X p).
  { lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx target_parameters) target_template args 95 100).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, target_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
