(* Place supplied globular comparison fields at the original projection. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField BasedOverFormation ConeSubstitution DiagonalComparedFields OrdinaryProjectedCarrier
  ReflexivityEquality ReflexivityTemplate RenamingSubstitution RenamingSyntax SourceSubstitution
  SubstitutionJudgment
  RelativePlaceLookup RelativeTruncation RelativeTruncationSourceCovariance
  UnaryEqualityOverFormation UnaryPostWhiskSyntax.
Import ListNotations.

Local Lemma unary_field_base W X g fs :
  let A := ty_of (Hom (Some ([W],X)) g fs) in
  of_maps A /\ base_type A = ([W],X).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - split; [exact I|reflexivity].
  - cbv zeta. change
      (of_maps (ty_of (with_face (Hom (Some ([W],X)) g fs) k t u)) /\
       base_type (ty_of (with_face (Hom (Some ([W],X)) g fs) k t u)) = ([W],X)).
    now rewrite reflexivity_type_add_face.
Qed.

Theorem iterated_diagonal_comparison_fields_formed Sigma Gamma es i B p n g fs lambda :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  let F := sg_ctx es ++ Gamma in
  let X := var i in let W := fst (diagonals n X B p) in
  let H := Hom (Some ([W],X)) g fs in let A := ty_of H in
  derivable Sigma (j_ty F A) ->
  derivable Sigma (j_tm F lambda (ty_of (unary_post_result_hom B p H))) ->
  first_signature_over Sigma Gamma (append_projected_unary_field es A lambda).
Proof.
  intros checked formed placed_prefix projection all positive F X W H A A_type lambda_type.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [X_type [B_type p_type]].
  destruct (projected_unary_carrier_covariance es i B p placed_prefix projection) as [X_cov B_cov].
  assert (source : cov es [] None W) by now apply iterated_diagonal_source_covariant.
  pose proof (iterated_diagonal_typed Sigma F n X B p checked X_type B_type p_type) as diagram.
  assert (W_type : derivable Sigma (j_tm F W star)).
  { unfold W. destruct (diagonals n X B p); exact (Logic.proj1 diagram). }
  destruct (unary_field_base W X g fs) as [maps base].
  apply (append_projected_unary_field_formed Sigma Gamma es A W i B p lambda);
    try assumption.
  exact (unary_equality_over_formed Sigma F W X B g fs p lambda checked all positive
    W_type X_type B_type p_type A_type lambda_type).
Qed.

Theorem append_projected_equality_arguments_iff Sigma Gamma es W i B p g fs w args e r :
  proj_of es i = Some (p,B) ->
  fs <> [] ->
  let H := Hom (Some ([W],var i)) g fs in
  let rho := at_ args in
  derivable Sigma (j_args Gamma (r :: e :: args)
    (sg_ctx (append_projected_unary_field es (ty_of H) w))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (ty_of (sub_hom rho H))) /\
  derivable Sigma (j_tm Gamma r
    (diagonal_compared_over (sub rho B) (sub rho p) (sub_hom rho H) (sub rho w) e)).
Proof.
  intros projection nonempty H rho.
  destruct (unary_field_base W (var i) g fs) as [maps base].
  pose proof (append_projected_unary_field_arguments_iff Sigma Gamma es (ty_of H) W i B p w
    args e r projection maps base) as result.
  cbv zeta in result. fold rho in result. rewrite <- !ty_of_substitution in result.
  assert (positive : 0 < dim (sub_hom rho H)).
  { unfold H, dim, sub_hom. destruct fs as [|[[k l] s] fs]; [contradiction|cbn; lia]. }
  rewrite positive_view_ty_of in result by exact positive.
  assert (remaining : faces (sub_hom rho H) <> []) by
    (intro gone; unfold dim in positive; rewrite gone in positive; cbn in positive; lia).
  rewrite unary_post_whisk_hom in result by exact remaining.
  exact result.
Qed.
