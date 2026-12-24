(* S139, literal mere closure. A representation projection r : R → P
   gives the two old entries Inv(Im_P(r) → P). In particular the first
   field of membership identifies the image with P.

   This file starts the port at the output of the representation cone.
   The image is the one from Fill.v, with the same current limitation on
   its signature. There is no rule here that supplies either field. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells
  Core.Contract Core.Brep Core.FibData Core.Equations Core.Fill.
From CaTTExp Require Core.FillImage.
Import ListNotations.

Local Abbreviation term := (Tm Fill.K).
Local Abbreviation ty := (Ty Fill.K).
Local Abbreviation context := (Ctx Fill.K).
Local Abbreviation v := (@var Fill.K).

Definition image_comparison_type (R P r : term) : ty :=
  eqv star (Im R P r) P.

Definition image_arrow_type (R P r c : term) : ty :=
  eqv (hom (Im R P r) P)
      (bar_ (Im R P r) P c)
      (im im_to R P r).

Definition projection_context : context :=
  ctx [star; star; ob 0 1].

Definition membership_context : context :=
  extend (extend projection_context (image_comparison_type (v 0) (v 1) (v 2)))
    (image_arrow_type (v 0) (v 1) (v 2) (v 3)).

Lemma membership_context_ok : ok_ctx Fill.K Fill.T membership_context.
Proof.
  apply (check_ctx_sound Fill.K Fill.T (check_premises Fill.K Fill.T 60)
    (check_premises_sound Fill.K Fill.T 60)).
  vm_compute. reflexivity.
Qed.

Definition projection_substitution (R P r : term) : Sub Fill.K :=
  subs [R; P; r].

Lemma projection_substitution_ok G R P r :
  ok_tm Fill.K Fill.T G R star ->
  ok_tm Fill.K Fill.T G P star ->
  ok_tm Fill.K Fill.T G r (hom R P) ->
  ok_sub Fill.K Fill.T G (projection_substitution R P r) projection_context.
Proof.
  intros typed_R typed_P typed_r.
  change (ok_sub Fill.K Fill.T G (sub_extend (sub_extend (sub_extend sub_empty R) P) r)
    (extend (extend (extend empty star) star) (ob 0 1))).
  apply ok_snoc; [|exact typed_r].
  apply ok_snoc; [|exact typed_P].
  apply ok_snoc; [constructor|exact typed_R].
Qed.

(* This theorem is also usable at P = 1, the form of a slot or seed witness.
   The same raw representation projection is used in both fields. *)
Theorem membership_substitution G R P r c d :
  ok_sub Fill.K Fill.T G (projection_substitution R P r) projection_context ->
  ok_tm Fill.K Fill.T G c (image_comparison_type R P r) ->
  ok_tm Fill.K Fill.T G d (image_arrow_type R P r c) ->
  ok_sub Fill.K Fill.T G (subs [R; P; r; c; d]) membership_context.
Proof.
  intros projection comparison arrow.
  apply ok_snoc; [|exact arrow].
  apply ok_snoc; [exact projection|exact comparison].
Qed.

Definition split_projection_membership : Sub Fill.K :=
  subs [v 0; v 1; v 2; FillImage.inv_c; FillImage.inv_d].

Theorem split_projection_membership_ok :
  ok_sub Fill.K Fill.T FillImage.Dim split_projection_membership membership_context.
Proof.
  apply membership_substitution.
  - apply projection_substitution_ok; apply ok_var; reflexivity.
  - exact (snd (accepted _ _ _ FillImage.inv_c_ok)).
  - exact (snd (accepted _ _ _ FillImage.inv_d_ok)).
Qed.
