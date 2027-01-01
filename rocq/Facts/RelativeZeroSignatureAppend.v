(* Append the two level-zero evidence entries at an existing carrier and projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField OrdinaryProjectedCarrier PullbackFormation ProductProjectionTyping
  RelativeTruncationSourceCovariance RelativeTruncationIterated RelativeZeroSignature SourceSubstitution
  ConeSubstitution RelativeZeroSignatureArguments RelativeZeroSignatureReverse RelativeZeroFieldTransport RelativeZeroOverTransport
  SubstitutionJudgment BasedOverFormation ProjectionSubstitution RelativePlaceLookup PlacesAmbientSyntax SignatureScope.
Import ListNotations.

Definition append_relative_zero es i B p :=
  let X := var i in
  append_projected_unary_field es (relative_zero_path_type X B p) (relative_zero_path_base X B p).

Theorem append_relative_zero_formed Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p, B) ->
  first_signature_over Sigma Gamma (append_relative_zero es i B p).
Proof.
  intros checked formed placed_prefix projection.
  set (X := var i).
  set (E := relative_zero_path_type X B p).
  set (F := sg_ctx es ++ Gamma).
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [X_type [B_type p_type]].
  pose proof (ordinary_projected_carrier_no_el es i p B placed_prefix projection) as no_el.
  pose proof (projection_targets_carrier es i p B projection) as carrier_position.
  assert (X_cov : cov es [] None X).
  { apply cov_carrier, RelativePlaceLookup.carrier_is_place. exact carrier_position. }
  assert (B_cov : cov es [] None B).
  { apply cov_fixed, fixed_over. rewrite app_nil_r.
    inversion placed_prefix; subst.
    eapply (BasedOverFormation.declared_projection_target_ambient FirstOnly None es i p B); [assumption|exact projection]. }
  pose proof (iterated_diagonal_source_covariant 2 es X B p X_cov B_cov) as W_cov.
  cbn [diagonals fst] in W_cov.
  destruct (RelativeZeroSignature.relative_zero_boundaries_typed _ _ _ _ _ checked X_type B_type p_type)
    as [eq_type base_type].
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as W_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D_type d_type d_type) as [b_type square_type].
  pose proof (RelativeZeroSignature.relative_path_over_formed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type b_type eq_type base_type) as over_type.
  unfold append_relative_zero. fold X E.
  apply (append_projected_unary_field_formed Sigma Gamma es E
    (pull X X (pull X X B p p) (diagonal X B p) (diagonal X B p)) i B p
    (relative_zero_path_base X B p)).
  - exact formed.
  - exact placed_prefix.
  - exact no_el.
  - exact projection.
  - exact W_cov.
  - exact I.
  - reflexivity.
  - exact eq_type.
  - change (derivable Sigma (j_ty (E :: F)
      (eqT (ty_of (hom_of (followed E B p))) (term (followed E B p))
        (wk 1 (relative_zero_path_base X B p))))).
    unfold followed, E, relative_zero_path_type. rewrite RelativeZeroSignature.wk_eqq.
    exact over_type.
Qed.

Local Definition frame := RelativeZeroSignatureArguments.frame.
Local Definition comparison_type X B p :=
  let P := frame X B p in
  relative_zero_over_type (wk 1 (gen P 0)) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 (gen P 1)) (wk 1 (gen P 2)) (wk 1 (gen P 3)) (var 0).
Local Lemma append_relative_zero_context es i B p :
  proj_of es i = Some (p,B) ->
  sg_ctx (append_relative_zero es i B p) =
    comparison_type (var i) B p :: relative_zero_path_type (var i) B p :: sg_ctx es.
Proof.
  intro projection.
  unfold append_relative_zero, comparison_type.
  rewrite (append_projected_unary_field_context es (relative_zero_path_type (var i) B p)
    (pull (var i) (var i) (pull (var i) (var i) B p p) (diagonal (var i) B p) (diagonal (var i) B p))
    i B p _ I eq_refl projection).
  set (P := frame (var i) B p).
  f_equal.
  exact (RelativeZeroSignatureArguments.over_type_shape (gen P 0) (var i) B p
    (gen P 1) (gen P 2) (gen P 3)).
Qed.
Local Lemma appended_field_instance rho X B p :
  sub_ty rho (relative_zero_path_type X B p) =
    relative_zero_path_type (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold relative_zero_path_type.
  change (sub_ty rho (relative_zero_field_type (gen (frame X B p) 0) X B p
    (gen (frame X B p) 1) (gen (frame X B p) 2) (gen (frame X B p) 3)) =
    relative_zero_path_type (sub rho X) (sub rho B) (sub rho p)).
  rewrite relative_zero_field_type_substitution, !RelativeZeroSignatureArguments.frame_substitution.
  reflexivity.
Qed.
Local Lemma appended_over_instance args X B p e :
  let X' := sub (at_ args) X in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  let P := frame X' B' p' in
  sub_ty (at_ (e :: args)) (comparison_type X B p) =
    relative_zero_over_type (gen P 0) X' B' p' (gen P 1) (gen P 2) (gen P 3) e.
Proof.
  unfold comparison_type; cbv zeta.
  rewrite relative_zero_over_type_substitution, !RelativeZeroSignatureArguments.sub_tail_weakening,
    !RelativeZeroSignatureArguments.frame_substitution.
  reflexivity.
Qed.
Theorem append_relative_zero_arguments_iff Sigma Gamma es i B p args e o :
  proj_of es i = Some (p,B) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  let P := frame X' B' p' in
  derivable Sigma (j_args Gamma (o :: e :: args) (sg_ctx (append_relative_zero es i B p))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (relative_zero_path_type X' B' p')) /\
  derivable Sigma (j_tm Gamma o
    (relative_zero_over_type (gen P 0) X' B' p' (gen P 1) (gen P 2) (gen P 3) e)).
Proof.
  intros projection X' B' p' P.
  rewrite append_relative_zero_context by exact projection.
  rewrite !arguments_ext_iff, appended_field_instance, appended_over_instance.
  tauto.
Qed.

Theorem append_relative_zero_iff_raw Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  (exists e o, derivable Sigma (j_args Gamma (o :: e :: args) (sg_ctx (append_relative_zero es i B p)))) <->
  (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X' B' p'))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 2 X' B' p') s)).
Proof.
  intros checked projection model X' B' p'.
  destruct (ordinary_projected_carrier_argument_images Sigma Gamma es i p B args checked projection model)
    as [X_type [B_type p_type]].
  rewrite relative_zero_truncation_iff_signature by assumption.
  split.
  - intros (e & o & extended).
    apply (append_relative_zero_arguments_iff _ _ _ _ _ _ _ _ _ projection) in extended.
    destruct extended as [_ [field over]].
    exists e, o. exact (relative_zero_signature_arguments _ _ _ _ _ _ _ X_type p_type field over).
  - intros (e & o & standalone).
    destruct (relative_zero_signature_fields _ _ _ _ _ _ _ standalone) as [field over].
    exists e, o.
    apply (append_relative_zero_arguments_iff _ _ _ _ _ _ _ _ _ projection).
    exact (conj model (conj field over)).
Qed.
