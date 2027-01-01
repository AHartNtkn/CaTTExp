(* Open field formation for one checked unary-spine successor. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedFields
  RelativeProjectedTowerJudgments RelativeProjectedTowerStep RelativeProjectedTowerSubstitution
  RelativeProjectedTowerSyntax RelativeProjectedTowerWeakening RenamingSound RenamingSyntax SourceSubstitution
  TypedRenaming UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Open.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition S := ty_of H.
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition native := RelativeProjectedTowerSyntax.native D d level.
Local Definition Q := cell Eq 1 A (native x) (native y).
Local Definition level' := relative_projected_successor_level W X B p D d x y level.
Local Definition open_hom := relative_projected_successor_open_hom W X B p D d x y level.
Local Definition open_base := relative_projected_successor_open_base W X B p D d x y level.
Local Definition shift i := var (1+i).
Local Definition lifted := relative_projected_level_substitution level shift.

Lemma relative_projected_successor_open_shape : open_hom = relative_open_hom W X level'.
Proof.
  unfold open_hom,relative_projected_successor_open_hom,relative_projected_successor_hom,level',
    relative_open_hom,relative_projected_successor_level,RelativeTruncationComparisonStep.relative_comparison_hom.
  cbn [relative_open_faces relative_open_source relative_open_target].
  unfold RelativeProjectedTowerSyntax.open_level,RelativeProjectedTowerSyntax.next_level,RelativeProjectedTowerSyntax.shift.
  fold shift lifted.
  destruct (relative_projected_level_lower_shape (wk 1 W) (wk 1 X) (wk 1 D) (wk 1 d) lifted (wk 1 y))
    as (prefix & l & r & same).
  rewrite same. reflexivity.
Qed.

Theorem relative_projected_successor_open_typed :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x S) ->
  derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_ty Gamma Q) /\
  derivable Sigma (j_ty (Q :: Gamma) (ty_of (relative_open_hom W X level'))) /\
  derivable Sigma (j_tm (Q :: Gamma) (relative_open_base level')
    (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) (relative_open_hom W X level')))) /\
  derivable Sigma (j_ty (ty_of (relative_open_hom W X level') :: Q :: Gamma)
    (RelativeProjectedTowerSyntax.R W X B p level')).
Proof.
  intros checked typed Wt Xt Bt pt Dt dt xt yt.
  assert (based : base_of H <> None).
  { unfold H. rewrite (relative_level_raw_shape Sigma Gamma W X B p D d level typed) at 1. discriminate. }
  assert (positive_raw : faces H <> []) by exact (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed).
  pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level x checked typed Wt Xt Dt dt xt) as nx.
  pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level y checked typed Wt Xt Dt dt yt) as ny.
  assert (Qt : derivable Sigma (j_ty Gamma Q)).
  { unfold Q. apply reflexivity_cell_formation.
    - exact (relative_level_posted_formed _ _ _ _ _ _ _ _ _ typed).
    - exact nx.
    - exact ny.
    -
      pose proof (relative_level_raw_nonempty _ _ _ _ _ _ _ _ _ typed) as positive.
      unfold A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H.
      rewrite (relative_level_raw_shape _ _ _ _ _ _ _ _ _ typed) at 1.
      destruct (faces (relative_raw_hom level)) as [|[[k u] v] fs] using rev_ind; [contradiction|].
      change (side_holds (s_gap Eq 1 (ty_of (unary_post_result_hom D d
        (with_face (Hom (Some ([W],X)) 1 fs) k u v))))).
      rewrite unary_post_result_type_snoc. split; [discriminate|reflexivity]. }
  pose proof (reflexivity_context_extend _ _ _ Qt) as frame.
  pose proof (relative_projected_level_weaken Sigma Gamma [Q] W X B p D d level checked frame typed) as lifted_t.
  change (relative_projected_level_typed Sigma (Q :: Gamma)
    (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) lifted) in lifted_t.
  pose proof (fun t T term_t => weaken_typed_term_aligned Sigma Gamma [Q] t T checked frame term_t) as weak.
  assert (terms : forall t, derivable Sigma (j_tm Gamma t S) ->
    derivable Sigma (j_tm (Q :: Gamma) (wk 1 t) (ty_of (relative_raw_hom lifted)))).
  { intros t tt. pose proof (weak _ _ tt) as it. unfold S,wk_ty in it. now rewrite ren_ty_as_sub, <- ty_of_substitution in it. }
  assert (native_shift : forall t, wk 1 (native t) =
    RelativeProjectedTowerSyntax.native (wk 1 D) (wk 1 d) lifted (wk 1 t)).
  { intro t. unfold native. rewrite (wk_as_sub 1 (RelativeProjectedTowerSyntax.native D d level t)).
    rewrite RelativeProjectedTowerSubstitution.native_substitution by exact based.
    now rewrite <- !wk_as_sub. }
  assert (A_shift : wk_ty 1 A = RelativeProjectedTowerSyntax.A (wk 1 D) (wk 1 d) lifted).
  { unfold wk_ty,A. rewrite ren_ty_as_sub.
    rewrite RelativeProjectedTowerSubstitution.A_substitution by assumption. now rewrite <- !wk_as_sub. }
  assert (Q_shift : wk_ty 1 Q =
    cell Eq 1 (RelativeProjectedTowerSyntax.A (wk 1 D) (wk 1 d) lifted)
      (RelativeProjectedTowerSyntax.native (wk 1 D) (wk 1 d) lifted (wk 1 x))
      (RelativeProjectedTowerSyntax.native (wk 1 D) (wk 1 d) lifted (wk 1 y))).
  { rewrite <- !native_shift, <- A_shift. unfold Q,wk_ty. now rewrite !ren_ty_as_sub,!wk_as_sub. }
  pose proof (variable_derivable Sigma (Q :: Gamma) 0 Q frame eq_refl) as qt.
  change (derivable Sigma (j_tm (Q :: Gamma) (var 0) (wk_ty 1 Q))) in qt.
  rewrite Q_shift in qt.
  destruct (relative_projected_successor_point_typed Sigma (Q :: Gamma) (wk 1 W) (wk 1 X)
    (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) lifted (wk 1 x) (wk 1 y) (var 0) checked lifted_t
    (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Dt) (weak _ _ dt) (terms x xt) (terms y yt) qt) as [Ct base_t].
  change (derivable Sigma (j_ty (Q :: Gamma) (ty_of open_hom))) in Ct.
  change (derivable Sigma (j_tm (Q :: Gamma) open_base
    (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) open_hom)))) in base_t.
  rewrite relative_projected_successor_open_shape in Ct,base_t.
  split; [exact Qt|]. split; [exact Ct|]. split; [exact base_t|].
  unfold RelativeProjectedTowerSyntax.R.
  assert (H_shape : relative_open_hom W X level' =
    Hom (Some ([wk 1 W],wk 1 X)) 1 (faces (relative_open_hom W X level'))) by reflexivity.
  assert (positive : faces (relative_open_hom W X level') <> []).
  { unfold relative_open_hom. cbn [with_face faces]. intro empty.
    apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate. }
  assert (all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces (relative_open_hom W X level'))).
  { unfold relative_open_hom. cbn [with_face faces]. apply Forall_app. split; [|repeat constructor].
    unfold level',relative_projected_successor_level. cbn [relative_open_faces].
    unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,sub_hom.
    cbn [with_face faces]. apply Forall_map,Forall_app. split; [|repeat constructor].
    apply Forall_map.
    pose proof (relative_level_open_faces Sigma Gamma W X B p D d level typed) as lower_all.
    unfold relative_projected_level_substitution. cbn [relative_open_faces].
    eapply Forall_impl; [|exact lower_all]. now intros [[label u] v]. }
  rewrite H_shape in Ct,base_t |- *.
  replace (wk 2 B) with (wk 1 (wk 1 B)) by exact (wk_add 1 1 B).
  replace (wk 2 p) with (wk 1 (wk 1 p)) by exact (wk_add 1 1 p).
  exact (diagonal_compared_over_formed Sigma (Q :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (faces (relative_open_hom W X level')) (relative_open_base level') checked all positive
    (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Bt) (weak _ _ pt) Ct base_t).
Qed.
End Open.
