(* Identify the recursive fields with the adjacent lower-level judgement. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields RelativeProjectedPointwiseBridge
  RelativeProjectedTowerInstance RelativeProjectedTowerJudgments RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax.
Import ListNotations.

Section Bridge.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Context (q : tm).
Local Definition H := relative_raw_hom level.
Local Definition target := RelativeProjectedTowerSyntax.A D d level.
Local Definition fields_hom := sub_hom (at_ [q]) (relative_open_hom W X level).
Local Definition fields_base := (relative_open_base level)[! [q]].

Theorem relative_projected_boundary_iff :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  relative_projected_level_reflection Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma q target) ->
  (exists e r, derivable Sigma (j_tm Gamma e (ty_of fields_hom)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p fields_hom fields_base e))) <->
  (exists t r, derivable Sigma (j_tm Gamma t (ty_of H)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over D d H q t))).
Proof.
  intros checked typed reflected Wt Xt Dt dt qt.
  pose proof (relative_projected_pair_native_iff Sigma Gamma W X B p D d level q checked typed reflected Wt Xt Dt dt qt) as iff_at.

  assert (first_type : (RelativeProjectedPointwiseBridge.C W X level)[^ [q]] = ty_of fields_hom).
  { unfold RelativeProjectedPointwiseBridge.C,RelativeProjectedTowerSyntax.C,fields_hom.
    symmetry. apply ty_of_substitution. }
  assert (over_type : forall e, (RelativeProjectedPointwiseBridge.R W X B p level)[^ [e;q]] =
    diagonal_compared_over B p fields_hom fields_base e).
  { intro e. apply RelativeProjectedTowerInstance.relative_projected_level_instance_over_at. }
  transitivity (relative_projected_pair_at Sigma Gamma W X B p level q).
  - unfold relative_projected_pair_at. split.
    + intros (e & r & et & rt). exists e,r.
      rewrite first_type, over_type. exact (conj et rt).
    + intros (e & r & et & rt). exists e,r.
      rewrite first_type in et. rewrite over_type in rt. exact (conj et rt).
  - exact iff_at.
Qed.
End Bridge.
