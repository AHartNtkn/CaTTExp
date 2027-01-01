(* Pointwise formation for the uniform relative successor. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields NamedTermSubstitution SourceSubstitution EqualityPathTransport
  ProjectedSuccessorFields RelativeProjectedTowerInstance RelativeProjectedTowerJudgments RelativeProjectedTowerSyntax
  RelativeTruncationComparisonStep ResultTypeFormation UnaryPostWhiskSyntax UnaryPostWhiskTemplate UnaryPostWhiskTyping.
Import ListNotations.

Section Step.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition S := ty_of H.
Local Definition A := ty_of (unary_post_result_hom D d H).
Local Definition C := RelativeProjectedTowerSyntax.C W X level.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition native := RelativeProjectedTowerSyntax.native D d level.
Local Definition first := RelativeProjectedTowerSyntax.first level.
Local Definition over := RelativeProjectedTowerSyntax.over level.

Lemma relative_projected_level_native_typed t :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma t S) ->
  derivable Sigma (j_tm Gamma (native t) A).
Proof.
  intros checked typed Wt Xt Dt dt tt.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as raw_shape.
  fold H in raw_shape.
  unfold S in tt. rewrite raw_shape in tt at 1.
  pose proof (unary_equality_postcomposition_typed Sigma Gamma W X D 1 (faces H) d t checked
    (relative_level_raw_faces Sigma Gamma W X B p D d level typed)
    (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) Wt Xt Dt dt tt) as result.
  cbv zeta in result. rewrite unary_post_whisk_hom in result
    by exact (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed).
  rewrite <- raw_shape in result. exact result.
Qed.

Lemma relative_projected_level_lower_shape z :
  exists prefix l r, RelativeProjectedTowerSyntax.lower_hom W X D d level z = with_face (Hom (Some ([W],X)) 1 prefix) Eq l r.
Proof.
  unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom. rewrite NamedTermSubstitution.subst_hom_with_face.
  unfold sub_hom. cbn [base_of faces gap_of option_map sub_args map].
  rewrite !(SourceSubstitution.subst_args_cancel_wk [native z]).
  eexists _,_,_. reflexivity.
Qed.

Theorem relative_projected_successor_point_typed x y q :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x S) ->
  derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma q (cell Eq 1 A (native x) (native y))) ->
  let J := relative_projected_successor_hom W X B p D d level x y q in
  let base := relative_projected_successor_base W X B p D d level x y q in
  derivable Sigma (j_ty Gamma (ty_of J)) /\
  derivable Sigma (j_tm Gamma base (ty_of (unary_post_result_hom B p J))).
Proof.
  intros checked typed Wt Xt Dt dt xt yt qt J base.
  pose proof (relative_projected_level_native_typed x checked typed Wt Xt Dt dt xt) as nx.
  pose proof (relative_projected_level_native_typed y checked typed Wt Xt Dt dt yt) as ny.
  destruct (relative_projected_level_canonical_at Sigma Gamma W X B p D d level x checked typed xt) as [ex rx].
  destruct (relative_projected_level_canonical_at Sigma Gamma W X B p D d level y checked typed yt) as [ey ry].
  pose proof (relative_projected_level_instance_base_typed Sigma Gamma W X B p D d level (native y)
    checked typed ny) as lower.
  change (derivable Sigma (j_tm Gamma (RelativeProjectedTowerSyntax.lower_base D d level y)
    (ty_of (unary_post_result_hom B p (RelativeProjectedTowerSyntax.lower_hom W X D d level y))))) in lower.
  assert (C_y : C[^ [native y]] = ty_of (RelativeProjectedTowerSyntax.lower_hom W X D d level y)).
  { apply relative_projected_level_instance_first. }
  assert (R_y : forall t, R[^ [t;native y]] =
    diagonal_compared_over B p (RelativeProjectedTowerSyntax.lower_hom W X D d level y) (RelativeProjectedTowerSyntax.lower_base D d level y) t).
  { intro t. apply relative_projected_level_instance_over_at. }
  assert (H_gap : derivable Sigma
    (j_side (s_gap Eq (gap_of (RelativeProjectedTowerSyntax.lower_hom W X D d level y)) (ty_of (RelativeProjectedTowerSyntax.lower_hom W X D d level y))))).
  { destruct (relative_projected_level_lower_shape y) as (prefix & l & r & ->).
    rewrite ReflexivityTemplate.reflexivity_type_add_face.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (H_post_shape : forall u v,
    eqT (ty_of (unary_post_result_hom B p (RelativeProjectedTowerSyntax.lower_hom W X D d level y))) u v =
    cell Eq (unary_post_gap (RelativeProjectedTowerSyntax.lower_hom W X D d level y))
      (ty_of (unary_post_result_hom B p (RelativeProjectedTowerSyntax.lower_hom W X D d level y))) u v).
  { intros. destruct (relative_projected_level_lower_shape y) as (prefix & l & r & same).
    rewrite same, unary_post_result_type_snoc in lower |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked lower))). }
  assert (A_shape : exists T u v, A = cell Eq 1 T u v).
  { unfold A. pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as hs.
    fold H in hs. rewrite hs.
    pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive. fold H in positive.
    pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all. fold H in all.
    destruct (faces H) as [|[[k u] v] prefix] using rev_ind; [contradiction|].
    apply Forall_app in all as [_ tail]. inversion tail as [|? ? same _]. cbn in same. subst k.
    change (exists T l r, ty_of (unary_post_result_hom D d (with_face (Hom (Some ([W],X)) 1 prefix) Eq u v)) =
      cell Eq 1 T l r).
    rewrite unary_post_result_type_snoc. eexists _,_,_. reflexivity. }
  assert (C_x_shape : exists T u v, C[^ [native x]] = cell Eq 1 T u v).
  { change (exists T u v, (ty_of (relative_open_hom W X level))[^ [native x]] = cell Eq 1 T u v).
    rewrite <- ty_of_substitution.
    change (exists T u v, ty_of (RelativeProjectedTowerSyntax.lower_hom W X D d level x) = cell Eq 1 T u v).
    destruct (relative_projected_level_lower_shape x) as (prefix & l & r & ->).
    rewrite ReflexivityTemplate.reflexivity_type_add_face. eexists _,_,_. reflexivity. }
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { destruct A_shape as (T & u & v & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [native x]])))).
  { destruct C_x_shape as (T & u & v & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C_shape : forall u v, eqT (C[^ [native x]]) u v = cell Eq 1 (C[^ [native x]]) u v).
  { intros. destruct C_x_shape as (T & s & t & shape).
    change (derivable Sigma (j_tm Gamma (first x) (C[^ [native x]]))) in ex.
    rewrite shape in ex |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked ex))). }
  assert (C_cells : C <> star).
  { unfold C, RelativeProjectedTowerSyntax.C, relative_open_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate. }
  assert (R_cells : R <> star).
  { unfold R, RelativeProjectedTowerSyntax.R, diagonal_compared_over, eqT. discriminate. }
  exact (projected_successor_fields_typed B p A C R (native x) (native y)
    (first x) (over x) (first y) (over y) q (RelativeProjectedTowerSyntax.lower_hom W X D d level y) (RelativeProjectedTowerSyntax.lower_base D d level y)
    Sigma Gamma checked (relative_level_posted_formed Sigma Gamma W X B p D d level typed)
    (relative_level_open_formed Sigma Gamma W X B p D d level typed)
    (relative_level_open_over_formed Sigma Gamma W X B p D d level typed)
    nx ny qt ex rx ey ry C_y R_y H_gap H_post_shape A_gap C_gap C_shape C_cells R_cells).
Qed.
End Step.
