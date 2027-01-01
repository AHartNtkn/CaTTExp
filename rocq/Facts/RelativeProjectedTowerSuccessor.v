(* Carry the exact open fields and the canonical native pair to the next spine. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedFields
  NamedTermSubstitution RelativeOnePairSubstitution RelativeProjectedTowerJudgments RelativeProjectedTowerOpen
  RelativeProjectedTowerPosted RelativeProjectedTowerStep RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax
  RelativeProjectedTowerWeakening RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution Substitution
  TypedRenaming UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Successor.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition Raw := ty_of H.
Local Definition next := relative_projected_successor_level W X B p D d x y level.
Local Definition H' := relative_raw_hom next.
Local Definition P := ty_of H'.
Local Definition Q := RelativeProjectedTowerSyntax.A D d next.
Local Definition shift i := var (1+i).
Local Definition lifted := relative_projected_level_substitution level shift.
Local Definition native := relative_projected_successor_native (wk 1 D) (wk 1 d) lifted (wk 1 x) (wk 1 y) (var 0).
Local Definition first := relative_posted_first next.
Local Definition reindex i := match i with 0 => native | S j => var (1+j) end.
Local Definition reindex2 i := match i with 0 => first | 1 => native | S (S j) => var (1+j) end.
Local Definition frame_hom :=
  relative_projected_successor_hom (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d)
    lifted (wk 1 x) (wk 1 y) native.
Local Definition frame_base :=
  relative_projected_successor_base (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d)
    lifted (wk 1 x) (wk 1 y) native.

Local Lemma reindex_native : RelativeProjectedTowerJudgments.open_native D d next = native.
Proof.
  unfold RelativeProjectedTowerJudgments.open_native,RelativeProjectedTowerSyntax.native,native,
    relative_projected_successor_native,next,H',RelativeProjectedTowerJudgments.raw_shift.
  unfold relative_projected_level_substitution,RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom relative_projected_successor_level].
  rewrite subst_hom_with_face. now rewrite <- !wk_as_sub.
Qed.

Local Lemma reindex_lifted : relative_projected_level_substitution lifted reindex = lifted.
Proof.
  unfold lifted. apply relative_projected_level_substitution_comp. intro i. reflexivity.
Qed.

Local Lemma reindex_fields (based : base_of H <> None) (positive : faces H <> []) :
  sub_hom reindex (relative_open_hom W X next) = frame_hom /\
  sub reindex (relative_open_base next) = frame_base.
Proof.
  assert (open_shape : relative_open_hom W X next = relative_projected_successor_open_hom W X B p D d x y level).
  { symmetry. apply relative_projected_successor_open_shape. }
  rewrite open_shape.
  unfold next,relative_projected_successor_level. cbn [relative_open_base].
  unfold relative_projected_successor_open_hom, relative_projected_successor_open_base.
  unfold RelativeProjectedTowerSyntax.open_level,RelativeProjectedTowerSyntax.shift. fold shift lifted.
  assert (lifted_based : base_of (relative_raw_hom lifted) <> None).
  { unfold H in based. unfold lifted,relative_projected_level_substitution,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom]. destruct (relative_raw_hom level) as [[domain|] gap chain];
      [discriminate|contradiction]. }
  assert (lifted_positive : faces (relative_raw_hom lifted) <> []).
  { unfold H in positive. unfold lifted,relative_projected_level_substitution,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom sub_hom faces]. intro empty. apply positive. now apply map_eq_nil in empty. }
  destruct (relative_projected_successor_fields_substitution reindex (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d)
    lifted (wk 1 x) (wk 1 y) (var 0) lifted_based lifted_positive) as [first_at base_at].
  assert (step : forall t, sub reindex (wk 1 t) = wk 1 t).
  { intro t. unfold reindex. rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity. }
  unfold RelativeProjectedTowerSubstitution.changed in first_at,base_at.
  rewrite reindex_lifted,!step in first_at,base_at.
  exact (conj first_at base_at).
Qed.

Local Lemma reindex_first (based : base_of H <> None) (positive : faces H <> []) :
  RelativeProjectedTowerJudgments.reindexed_first W X D d next = ty_of frame_hom.
Proof.
  unfold RelativeProjectedTowerJudgments.reindexed_first,RelativeProjectedTowerJudgments.C,RelativeProjectedTowerJudgments.O. rewrite reindex_native.
  fold reindex. rewrite <- ty_of_substitution.
  exact (f_equal ty_of (Logic.proj1 (reindex_fields based positive))).
Qed.

Local Lemma reindex_over (based : base_of H <> None) (positive : faces H <> []) :
  RelativeProjectedTowerJudgments.reindexed_over W X B p D d next =
  diagonal_compared_over (wk 1 B) (wk 1 p) frame_hom frame_base first.
Proof.
  unfold RelativeProjectedTowerJudgments.reindexed_over,RelativeProjectedTowerJudgments.R,RelativeProjectedTowerSyntax.R.
  rewrite reindex_native.
  change (sub_ty reindex2 (diagonal_compared_over (wk 2 B) (wk 2 p)
    (sub_hom (fun i => var (1+i)) (relative_open_hom W X next))
    (wk 1 (relative_open_base next)) (var 0)) =
    diagonal_compared_over (wk 1 B) (wk 1 p) frame_hom frame_base first).
  rewrite diagonal_compared_over_substitution.
  - assert (drop : forall t, sub reindex2 (wk 1 t) = sub reindex t).
    { intro t. rewrite wk_as_sub. apply sub_tm_comp. intros [|i]; reflexivity. }
    replace (wk 2 B) with (wk 1 (wk 1 B)) by exact (wk_add 1 1 B).
    replace (wk 2 p) with (wk 1 (wk 1 p)) by exact (wk_add 1 1 p).
    rewrite (drop (wk 1 B)), (drop (wk 1 p)), drop.
    assert (weak : forall t, sub reindex (wk 1 t) = wk 1 t).
    { intro t. unfold reindex. rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity. }
    rewrite !weak.
    rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ reindex).
    + destruct (reindex_fields based positive) as [hs bs]. now rewrite hs,bs.
    + intros [|i]; reflexivity.
  - unfold relative_open_hom. discriminate.
  - unfold relative_open_hom. cbn [sub_hom with_face faces].
    intro empty. apply map_eq_nil in empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.

Theorem relative_projected_successor_typed :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x Raw) ->
  derivable Sigma (j_tm Gamma y Raw) ->
  relative_projected_level_typed Sigma Gamma W X B p D d next.
Proof.
  intros checked typed Wt Xt Bt pt Dt dt xt yt.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as H_shape. fold H in H_shape.
  pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all. fold H in all.
  pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive. fold H in positive.
  pose proof (relative_level_raw_formed Sigma Gamma W X B p D d level typed) as Raw_t. change (derivable Sigma (j_ty Gamma Raw)) in Raw_t.
  assert (based : base_of H <> None) by (rewrite H_shape at 1; discriminate).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 Raw))).
  { unfold Raw. rewrite H_shape.
    destruct (faces H) as [|[[k l] r] prefix] using rev_ind; [contradiction|].
    change (derivable Sigma (j_side (s_gap Eq 1 (ty_of (with_face (Hom (Some ([W],X)) 1 prefix) k l r))))).
    rewrite ReflexivityTemplate.reflexivity_type_add_face.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (raw_gap : gap_of (relative_raw_hom level) = 1).
  { fold H. rewrite H_shape at 1. reflexivity. }
  assert (post_gap : unary_post_gap (relative_raw_hom level) = 1).
  { unfold unary_post_gap. fold H. rewrite H_shape. reflexivity. }
  assert (P_t : derivable Sigma (j_ty Gamma P)).
  { unfold P,H',next,relative_projected_successor_level. cbn [relative_raw_hom].
    rewrite ReflexivityTemplate.reflexivity_type_add_face,raw_gap.
    apply reflexivity_cell_formation; try assumption. exact (RenamingInduction.derivable_side_holds _ _ gap). }
  assert (Q_shape : Q = cell Eq 1 (RelativeProjectedTowerSyntax.A D d level)
    (RelativeProjectedTowerSyntax.native D d level x) (RelativeProjectedTowerSyntax.native D d level y)).
  { unfold Q,RelativeProjectedTowerSyntax.A,next,relative_projected_successor_level,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom]. now rewrite unary_post_result_type_snoc,post_gap. }
  destruct (relative_projected_successor_open_typed Sigma Gamma W X B p D d x y level
    checked typed Wt Xt Bt pt Dt dt xt yt) as [Q_t [Ct [base_t Rt]]].
  change (Q = RelativeProjectedTowerOpen.Q D d x y level) in Q_shape.
  rewrite <- Q_shape in Q_t,Ct,base_t,Rt.
  pose proof (reflexivity_context_extend _ _ _ P_t) as frame.
  pose proof (relative_projected_level_weaken Sigma Gamma [P] W X B p D d level checked frame typed) as lifted_t.
  change (relative_projected_level_typed Sigma (P :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 D) (wk 1 d) lifted) in lifted_t.
  pose proof (fun t T term_t => weaken_typed_term_aligned Sigma Gamma [P] t T checked frame term_t) as weak.
  assert (terms : forall t, derivable Sigma (j_tm Gamma t Raw) ->
    derivable Sigma (j_tm (P :: Gamma) (wk 1 t) (ty_of (relative_raw_hom lifted)))).
  { intros t tt. pose proof (weak _ _ tt) as lifted_term.
    unfold Raw,wk_ty in lifted_term. now rewrite ren_ty_as_sub, <- ty_of_substitution in lifted_term. }
  pose proof (TypedRenaming.variable_derivable Sigma (P :: Gamma) 0 P frame eq_refl) as q_t.
  change (derivable Sigma (j_tm (P :: Gamma) (var 0) (wk_ty 1 P))) in q_t.
  assert (P_shift : wk_ty 1 P = cell Eq 1 (ty_of (relative_raw_hom lifted)) (wk 1 x) (wk 1 y)).
  { unfold P,H',next,relative_projected_successor_level. cbn [relative_raw_hom].
    rewrite ReflexivityTemplate.reflexivity_type_add_face,raw_gap.
    change (cell Eq 1 (wk_ty 1 Raw) (wk 1 x) (wk 1 y) =
      cell Eq 1 (ty_of (relative_raw_hom lifted)) (wk 1 x) (wk 1 y)).
    assert (raw_shift : wk_ty 1 Raw = ty_of (relative_raw_hom lifted)).
    { unfold wk_ty,Raw,H,lifted,shift. now rewrite ren_ty_as_sub, <- ty_of_substitution. }
    now rewrite raw_shift. }
  rewrite P_shift in q_t.
  destruct (relative_projected_posted_pair_typed Sigma (P :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 D) (wk 1 d) (wk 1 x) (wk 1 y) (var 0) lifted checked lifted_t
    (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Bt) (weak _ _ pt) (weak _ _ Dt) (weak _ _ dt)
    (terms x xt) (terms y yt) q_t) as [first_t over_t].
  change (derivable Sigma (j_tm (P :: Gamma) first (ty_of frame_hom))) in first_t.
  change (derivable Sigma (j_tm (P :: Gamma) (relative_posted_over next)
    (diagonal_compared_over (wk 1 B) (wk 1 p) frame_hom frame_base first))) in over_t.
  rewrite <- reindex_first in first_t by assumption.
  rewrite <- reindex_over in over_t by assumption.
  constructor; try assumption.
  - unfold next,relative_projected_successor_level. cbn [relative_raw_hom].
    rewrite H_shape at 1. reflexivity.
  - unfold next,relative_projected_successor_level. cbn [relative_raw_hom with_face faces].
    apply Forall_app. split; [exact all|repeat constructor].
  - unfold next,relative_projected_successor_level. cbn [relative_raw_hom with_face faces].
    intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
  - unfold next,relative_projected_successor_level. cbn [relative_open_faces].
    unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,sub_hom. cbn [with_face faces].
    apply Forall_map,Forall_app. split; [|repeat constructor].
    apply Forall_map.
    eapply Forall_impl; [|exact (relative_level_open_faces Sigma Gamma W X B p D d level typed)].
    now intros [[kind u] v].
Qed.
End Successor.
