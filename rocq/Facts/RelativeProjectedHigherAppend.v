(* Append the original-projection fields to a first signature. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField DiagonalComparedFields OrdinaryProjectedCarrier
  RelativeProjectedHigherCorrectness RelativeProjectedHigherSubstitution RelativeProjectedHigherSyntax RelativeProjectedOpenSpine
  RelativeProjectedTowerSyntax RelativeTruncationProjectedFields.
Import ListNotations.
Local Opaque pull diagonal.

Definition append_relative_higher depth es i B p :=
  append_projected_unary_field es (ty_of (relative_higher_projected_hom depth (var i) B p))
    (relative_higher_projected_base depth (var i) B p).

Local Lemma relative_spine_kinds spine :
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (relative_spine_faces spine).
Proof.
  induction spine; cbn [relative_spine_faces].
  - repeat constructor.
  - apply Forall_app. split; [assumption|repeat constructor].
Qed.

Local Lemma relative_spine_positive spine : relative_spine_faces spine <> [].
Proof.
  destruct spine; cbn [relative_spine_faces]; [discriminate|].
  intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.

Local Lemma higher_apex depth X B p :
  relative_higher_apex (relative_higher_projected_data depth X B p) =
  fst (diagonals (S (S (S (S depth)))) X B p).
Proof.
  revert B p. induction depth as [|depth IH]; intros B p.
  - reflexivity.
  - change (relative_higher_apex
      (relative_higher_projected_data depth X (pull X X B p p) (diagonal X B p)) =
      fst (diagonals (S (S (S (S depth)))) X (pull X X B p p) (diagonal X B p))).
    apply IH.
Qed.

Theorem append_relative_higher_formed depth Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_relative_higher depth es i B p).
Proof.
  intros checked formed place projection.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [Xt [Bt pt]].
  destruct (relative_higher_projected_typed Sigma (sg_ctx es ++ Gamma) checked (var i) Xt depth B p Bt pt)
    as [_ [Ht base_t]].
  unfold append_relative_higher.
  set (data := relative_higher_projected_data depth (var i) B p).
  pose proof (iterated_diagonal_comparison_fields_formed Sigma Gamma es i B p
    (S (S (S (S depth)))) 1 (relative_spine_faces (relative_higher_spine data))
    (relative_higher_projected_base depth (var i) B p)
    checked formed place projection (relative_spine_kinds _) (relative_spine_positive _)) as form_append.
  cbv zeta in form_append. rewrite <- higher_apex in form_append.
  exact (form_append Ht base_t).
Qed.

Theorem append_relative_higher_arguments_iff depth Sigma Gamma es i B p args e r :
  proj_of es i = Some (p,B) ->
  let rho := at_ args in let X' := sub rho (var i) in let B' := sub rho B in let p' := sub rho p in
  derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_higher depth es i B p))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (ty_of (relative_higher_projected_hom depth X' B' p'))) /\
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B' p'
    (relative_higher_projected_hom depth X' B' p') (relative_higher_projected_base depth X' B' p') e)).
Proof.
  intros projection rho X' B' p'.
  set (data := relative_higher_projected_data depth (var i) B p).
  unfold append_relative_higher.
  pose proof (append_projected_equality_arguments_iff Sigma Gamma es (relative_higher_apex data)
    i B p 1 (relative_spine_faces (relative_higher_spine data))
    (relative_higher_projected_base depth (var i) B p) args e r projection (relative_spine_positive _)) as arguments.
  cbv zeta in arguments.
  change (Hom (Some ([relative_higher_apex data],var i)) 1 (relative_spine_faces (relative_higher_spine data))) with
    (relative_higher_projected_hom depth (var i) B p) in arguments.
  rewrite relative_higher_projected_hom_substitution,relative_higher_projected_base_substitution in arguments.
  exact arguments.
Qed.

Theorem append_relative_higher_truncation_iff depth Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let rho := at_ args in let X' := sub rho (var i) in let B' := sub rho B in let p' := sub rho p in
  relative_higher_raw Sigma Gamma X' depth B' p' <->
  exists e r, derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_higher depth es i B p))).
Proof.
  intros checked projection model rho X' B' p'.
  destruct (ordinary_projected_carrier_argument_images Sigma Gamma es i p B args checked projection model)
    as [Xt [Bt pt]].
  rewrite (relative_higher_truncation_iff Sigma Gamma checked X' Xt depth B' p' Bt pt).
  unfold relative_higher_fields. split.
  - intros (e & r & et & rt). exists e,r.
    now apply (append_relative_higher_arguments_iff depth Sigma Gamma es i B p args e r projection).
  - intros (e & r & model'). exists e,r.
    apply (append_relative_higher_arguments_iff depth Sigma Gamma es i B p args e r projection) in model'.
    exact (Logic.proj2 model').
Qed.
