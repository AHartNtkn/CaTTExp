(* The relative higher fields are equivalent to the raw truncation data. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution DependentPairApplication DiagonalComparedFields PullbackFormation SignatureContextSubstitution SubstitutionInduction CompleteSubstitution RelativeProjectedHigherSyntax
  RelativeProjectedOpenSpine RelativeProjectedRawBridge RelativeProjectedTowerInduction RelativeProjectedTowerInstance
  RelativeProjectedTowerSyntax RelativeTwoForward RelativeTwoProjectedType RelativeTwoReverse UnaryPostWhiskSyntax.
Import ListNotations.

Section Higher.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma) (X : tm) (Xt : derivable Sigma (j_tm Gamma X star)).

Definition relative_higher_raw depth B p :=
  let raw := trunc_over (S (S (S (S depth)))) X B p in
  exists t equations, derivable Sigma (j_tm Gamma t (fst raw)) /\
    Forall2 (fun v T => derivable Sigma (j_tm Gamma v T)) equations (snd raw t).

Definition relative_higher_fields depth B p :=
  let H := relative_higher_projected_hom depth X B p in
  let base := relative_higher_projected_base depth X B p in
  exists e r, derivable Sigma (j_tm Gamma e (ty_of H)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p H base e)).

Theorem relative_higher_projected_typed depth B p :
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let data := relative_higher_projected_data depth X B p in
  let H := relative_higher_projected_hom depth X B p in
  derivable Sigma (j_tm Gamma (relative_higher_apex data) star) /\
  derivable Sigma (j_ty Gamma (ty_of H)) /\
  derivable Sigma (j_tm Gamma (relative_higher_projected_base depth X B p) (ty_of (unary_post_result_hom B p H))).
Proof.
  revert B p. induction depth as [|depth IH]; intros B p Bt pt data H.
  - destruct (relative_two_boundary_data_typed X B p Sigma Gamma checked Xt Bt pt) as [Wt _].
    destruct (relative_two_projected_fields_typed X B p Sigma Gamma checked Xt Bt pt) as [formed base].
    unfold H,relative_higher_projected_hom,relative_higher_projected_base. cbn [relative_higher_projected_data].
    rewrite relative_two_boundary_hom. exact (conj Wt (conj formed base)).
  - set (D := pull X X B p p). set (d := diagonal X B p).
    pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
    pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
    fold D in Dt,dt. fold d in dt.
    set (old := relative_higher_projected_data depth X D d).
    set (W := relative_higher_apex old).
    set (spine := relative_higher_spine old).
    set (q := relative_higher_base old).
    set (level := relative_projected_diagonal_tower W X B p spine).
    destruct (IH D d Dt dt) as [Wt [formed qt]].
    change (derivable Sigma (j_tm Gamma W star)) in Wt.
    change (derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) 1 (relative_spine_faces spine))))) in formed.
    pose proof (relative_projected_diagonal_tower_typed W X B p Sigma Gamma checked Wt Xt Bt pt spine formed) as level_t.
    change (derivable Sigma (j_tm Gamma q (ty_of (unary_post_result_hom D d
      (Hom (Some ([W],X)) 1 (relative_spine_faces spine)))))) in qt.
    rewrite <- (relative_projected_diagonal_tower_raw W X B p spine) in qt.
    pose proof (relative_projected_level_instance_base_typed Sigma Gamma W X B p D d level q checked level_t qt) as base.
    pose proof (relative_projected_level_instance_first W X level q) as first_type.
    change ((RelativeProjectedTowerInstance.C_pt W X level)[^ [q]] =
      ty_of (sub_hom (at_ [q]) (relative_open_hom W X level))) in first_type.
    pose proof (RelativeProjectedTowerJudgments.relative_level_open_formed _ _ _ _ _ _ _ _ _ level_t) as first_open.
    assert (first : derivable Sigma (j_ty Gamma (ty_of (sub_hom (at_ [q]) (relative_open_hom W X level))))).
    { rewrite <- first_type.
      pose proof (DependentPairApplication.typed_substitution_at_point Sigma Gamma _ q checked qt) as subst_q.
      pose proof (derivable_substitution_aligned Sigma checked _ first_open _ Gamma [] (at_ [q]) eq_refl subst_q) as instance.
      change (derivable Sigma (j_ty Gamma
        (sub_ty (up_sub 0 (at_ [q])) (RelativeProjectedTowerInstance.C_pt W X level)))) in instance.
      rewrite (RenamingSyntax.sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in instance.
      exact instance. }
    assert (H_shape : H = sub_hom (at_ [q]) (relative_open_hom W X level)).
    { unfold H,data,relative_higher_projected_hom. cbn [relative_higher_projected_data].
      fold D d old. unfold relative_higher_successor. cbn [relative_higher_apex relative_higher_spine].
      fold W spine q. symmetry. apply relative_projected_closed_spine_hom. }
    change (derivable Sigma (j_tm Gamma W star) /\ derivable Sigma (j_ty Gamma (ty_of H)) /\
      derivable Sigma (j_tm Gamma ((relative_open_base level)[! [q]]) (ty_of (unary_post_result_hom B p H)))).
    rewrite H_shape. exact (conj Wt (conj first base)).
Qed.

Theorem relative_higher_truncation_iff depth B p :
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  relative_higher_raw depth B p <-> relative_higher_fields depth B p.
Proof.
  revert B p. induction depth as [|depth IH]; intros B p Bt pt.
  - unfold relative_higher_raw,relative_higher_fields.
    unfold relative_higher_projected_hom,relative_higher_projected_base.
    cbn [relative_higher_projected_data relative_higher_base].
    rewrite relative_two_boundary_hom. split.
    + intros (t & equations & tt & et).
      exact (relative_two_raw_to_fields Sigma Gamma X B p t equations checked Xt Bt pt tt et).
    + intros (e & r & et & rt).
      exact (relative_two_fields_to_raw Sigma Gamma X B p e r checked Xt Bt pt et rt).
  - set (D := pull X X B p p). set (d := diagonal X B p).
    pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
    pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
    fold D in Dt,dt. fold d in dt.
    set (old := relative_higher_projected_data depth X D d).
    set (W := relative_higher_apex old).
    set (spine := relative_higher_spine old).
    set (q := relative_higher_base old).
    set (L := relative_projected_diagonal_tower W X B p spine).
    destruct (relative_higher_projected_typed depth D d Dt dt) as [Wt [raw_type qt]].
    change (derivable Sigma (j_tm Gamma W star)) in Wt.
    change (derivable Sigma (j_ty Gamma (ty_of (Hom (Some ([W],X)) 1 (relative_spine_faces spine))))) in raw_type.
    pose proof (relative_projected_diagonal_tower_typed W X B p Sigma Gamma checked Wt Xt Bt pt spine raw_type) as level_t.
    pose proof (relative_projected_diagonal_tower_reflects W X B p Sigma Gamma checked Wt Xt Bt pt spine raw_type) as level_r.
    change (derivable Sigma (j_tm Gamma q (ty_of (unary_post_result_hom D d
      (Hom (Some ([W],X)) 1 (relative_spine_faces spine)))))) in qt.
    rewrite <- (relative_projected_diagonal_tower_raw W X B p spine) in qt.
    pose proof (relative_projected_boundary_iff Sigma Gamma W X B p D d L q checked level_t level_r Wt Xt Dt dt qt) as fields.
    change (relative_higher_raw depth D d <-> relative_higher_fields (S depth) B p).
    transitivity (relative_higher_fields depth D d).
    { exact (IH D d Dt dt). }
    unfold relative_higher_fields,relative_higher_projected_hom,relative_higher_projected_base.
    cbn [relative_higher_projected_data]. fold D d old.
    unfold relative_higher_successor. cbn [relative_higher_apex relative_higher_spine relative_higher_base].
    fold W spine q. rewrite <- relative_projected_closed_spine_hom.
    unfold RelativeProjectedRawBridge.fields_hom,RelativeProjectedRawBridge.fields_base,RelativeProjectedRawBridge.H,L in fields.
    rewrite (relative_projected_diagonal_tower_raw W X B p spine) in fields. exact (iff_sym fields).
Qed.
End Higher.
