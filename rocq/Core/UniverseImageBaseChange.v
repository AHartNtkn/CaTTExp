(* Pull back the unit of a relative image along a map into its base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Subst Core.Desc Core.FibData Core.Equations
  Core.RelativeImage Core.UniverseImageSignature Core.Cells Core.MonicCancellation.
From CaTTExp Require Core.Structures.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation I := (relative_image st cell A B f).
Local Abbreviation i := (relative_image_projection st cell A B f).
Local Abbreviation eta := (relative_image_factor st cell A B f).

Definition image_restriction_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1].

Definition image_restriction_span : Sub K :=
  subs [B; A; R; f; u; I; R; i; u; eta; unit_ star R;
    relative_image_factor_comparison st cell A B f; pf (one_l cell (mp R B u))].

Lemma image_restriction_span_ok :
  ok_sub K bare_kernel image_restriction_context image_restriction_span pullback_map_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition restricted_image_unit : Tm K :=
  subst_tm induced_pullback_map image_restriction_span.

Local Abbreviation F := (pull st A B f R u).
Local Abbreviation P := (pull st I B i R u).

Theorem restricted_image_unit_ok :
  ok_tm K bare_kernel image_restriction_context restricted_image_unit (hom F P).
Proof.
  assert (scope : ctx_in pullback_map_context = true) by (vm_compute; reflexivity).
  exact (tm_subst K bare_kernel _ _ _ image_restriction_span_ok scope
    _ _ induced_pullback_map_ok).
Qed.

Local Abbreviation left := (p_up st A B f R u).
Local Abbreviation right := (p_down st A B f R u).
Local Abbreviation restrict_left := (p_up st I B i R u).
Local Abbreviation restrict_right := (p_down st I B i R u).

Definition restricted_image_unit_right : Tm K :=
  let '(l, r, c) := induced_pullback_cone in
  let S := pullback_map_source in
  let comparison := pair_down st cell (v 5) (v 0) (v 7) (v 6) (v 8) S (tm l) (tm r) (pf c) in
  let right_composite := comp F R right R (unit_ star R) in
  let image_over_R := comp F P restricted_image_unit R restrict_right in
  pf (path cell (turn cell (one_r cell (mp F R right)))
    [eqn F R right_composite image_over_R (subst_tm comparison image_restriction_span)]).

Theorem restricted_image_unit_right_ok :
  ok_tm K bare_kernel image_restriction_context restricted_image_unit_right
    (eqv (hom F R) right (comp F P restricted_image_unit R restrict_right)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Definition restricted_image_unit_left : Tm K :=
  let '(l, r, c) := induced_pullback_cone in
  subst_tm (pair_up st cell (v 5) (v 0) (v 7) (v 6) (v 8)
    pullback_map_source (tm l) (tm r) (pf c)) image_restriction_span.

Theorem restricted_image_unit_left_ok :
  ok_tm K bare_kernel image_restriction_context restricted_image_unit_left
    (eqv (hom F I) (comp F A left I eta) (comp F P restricted_image_unit I restrict_left)).
Proof.
  pose proof (proj1 induced_pullback_map_legs_checked) as checked.
  assert (scope : ctx_in pullback_map_context = true) by (vm_compute; reflexivity).
  exact (tm_subst K bare_kernel _ _ _ image_restriction_span_ok scope
    _ _ (snd (checks_sound K bare_kernel 60 _ _ _ checked))).
Qed.

Print Assumptions restricted_image_unit_ok.
Print Assumptions restricted_image_unit_right_ok.
Print Assumptions restricted_image_unit_left_ok.

(* The diagonal law of a relative image gives cancellation with the
   prescribed projection, uniformly in the two maps into the image. *)
Definition image_monic_arguments : Sub K :=
  subs [I; B; i; v 3; v 4; v 5; v 6;
    relative_image_diagonal st cell A B f;
    relative_image_diagonal_comparison st cell A B f].

Lemma image_monic_arguments_ok :
  ok_sub K bare_kernel image_cancellation_context
    image_monic_arguments monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition image_monic_cancellation := subst_tm monic_cancellation_path image_monic_arguments.
Definition image_monic_cancellation_comparison :=
  subst_tm monic_cancellation_over_base image_monic_arguments.

Theorem image_monic_cancellation_ok :
  let left := v 4 in
  let right := v 5 in
  let W := v 3 in
  (ok_tm K bare_kernel image_cancellation_context
    image_monic_cancellation (eqv (hom W I) left right) *
   ok_tm K bare_kernel image_cancellation_context image_monic_cancellation_comparison
     (eqv (eqv (hom W B) (comp W I left B i) (comp W I right B i))
       (Structures.post_eq cell W I left right image_monic_cancellation B i) (v 6)))%type.
Proof. exact (monic_cancellation_at _ _ image_monic_arguments_ok). Qed.

Print Assumptions image_monic_cancellation_ok.
