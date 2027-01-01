(* Place supplied globular comparison fields at the original projection. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField BasedOverFormation OrdinaryProjectedCarrier ReflexivityTemplate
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
