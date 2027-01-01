(* Read the exact first and over fields of a projected level at a point. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPairEvaluation DiagonalComparedFields
  EqualityCongruenceTyping EqualityPointElimination Presupposition ProjectedSuccessorOpen RelativeProjectedTowerJudgments
  RelativeProjectedTowerSyntax RelativeProjectedTowerSubstitution RenamingSyntax PostcompositionSubstitution RelativeOnePairSubstitution SourceSubstitution Substitution SubstitutionJudgment UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Instance.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Context (point : tm).
Local Definition A_pt := ty_of (unary_post_result_hom D d (relative_raw_hom level)).
Local Definition C_pt := ty_of (relative_open_hom W X level).
Local Definition R_pt := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition H_pt := sub_hom (at_ [point]) (relative_open_hom W X level).
Local Definition base_pt := (relative_open_base level)[! [point]].

Lemma relative_projected_level_instance_first :
  C_pt[^ [point]] = ty_of H_pt.
Proof. unfold H_pt,C_pt. now rewrite ty_of_substitution. Qed.

Lemma relative_projected_level_instance_over :
  dependent_pair_over_at_point R_pt point =
  diagonal_compared_over (wk 1 B) (wk 1 p) (sub_hom (fun i => var (1+i)) H_pt) (wk 1 base_pt) (var 0).
Proof.
  unfold dependent_pair_over_at_point,R_pt,RelativeProjectedTowerSyntax.R.
  apply projected_over_family_at; unfold relative_open_hom; cbn [with_face base_of faces].
  - discriminate.
  - intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.

Lemma relative_projected_level_instance_over_at f :
  R_pt[^ [f;point]] = diagonal_compared_over B p H_pt base_pt f.
Proof.
  rewrite <- dependent_pair_over_at_point_type, relative_projected_level_instance_over.
  rewrite diagonal_compared_over_substitution.
  - rewrite !(SourceSubstitution.subst_args_cancel_wk [f]).
    unfold ProjectedSuccessorOpen.shift.
    rewrite (projected_hom_substitute_weakened [f]).
    reflexivity.
  - unfold H_pt,relative_open_hom. discriminate.
  - unfold H_pt,relative_open_hom. cbn [sub_hom with_face faces].
    intro empty. apply map_eq_nil in empty. apply map_eq_nil in empty.
    apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.

Theorem relative_projected_level_instance_base_typed :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma point A_pt) ->
  derivable Sigma (j_tm Gamma base_pt (ty_of (unary_post_result_hom B p H_pt))).
Proof.
  intros checked datum point_t.
  pose proof (relative_level_open_base_typed Sigma Gamma W X B p D d level datum) as base_t.
  assert (args_t : derivable Sigma (j_args Gamma [point] [A_pt])).
  { apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (Presupposition.term_context _ _ _ _ point_t).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A_pt] [point]
    (relative_open_base level) _ checked args_t base_t) as applied.
  rewrite <- ty_of_substitution, unary_post_result_hom_substitution in applied.
  - fold H_pt base_pt in applied. now rewrite !(SourceSubstitution.subst_args_cancel_wk [point]) in applied.
  - unfold relative_open_hom. discriminate.
  - unfold relative_open_hom. cbn [with_face faces].
    intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.
End Instance.

Section Canonical.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level) (t : tm).
Local Definition Raw := ty_of (relative_raw_hom level).
Local Definition A := ty_of (unary_post_result_hom D d (relative_raw_hom level)).
Local Definition C := ty_of (relative_open_hom W X level).
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition native := RelativeProjectedTowerSyntax.native D d level t.
Local Definition first := RelativeProjectedTowerSyntax.first level t.
Local Definition over := RelativeProjectedTowerSyntax.over level t.

Local Lemma native_open_at :
  base_of (relative_raw_hom level) <> None ->
  (RelativeProjectedTowerJudgments.open_native D d level)[! [t]] = native.
Proof.
  intro based.
  unfold RelativeProjectedTowerJudgments.open_native, RelativeProjectedTowerSyntax.native, native.
  change (sub (at_ [t]) (term ?c)) with (term (sub_cel (at_ [t]) c)).
  unfold relative_projected_level_substitution. cbn [relative_raw_hom].
  rewrite postc_substitution.
  - rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
    change (term (postc (Cel (sub_hom (at_ [t]) (sub_hom (fun i => var (1+i)) (relative_raw_hom level))) t) D d) =
      term (postc (Cel (relative_raw_hom level) t) D d)).
    rewrite (projected_hom_substitute_weakened [t]).
    reflexivity.
  - unfold RelativeProjectedTowerSyntax.H. destruct (relative_raw_hom level) as [[domain|] gap chain]; [now cbn [hom_of sub_hom base_of option_map]|contradiction].
Qed.

Local Lemma reindexed_first_at :
  base_of (relative_raw_hom level) <> None ->
  (RelativeProjectedTowerJudgments.reindexed_first W X D d level)[^ [t]] = C[^ [native]].
Proof.
  intro based. unfold RelativeProjectedTowerJudgments.reindexed_first,C.
  apply sub_ty_comp. intros [|i].
  - exact (native_open_at based).
  - change (sub (at_ [t]) (var (1+i)) = at_ [native] (1+i)).
    destruct i; reflexivity.
Qed.

Local Lemma reindexed_over_at :
  base_of (relative_raw_hom level) <> None ->
  (RelativeProjectedTowerJudgments.reindexed_over W X B p D d level)[^ [t]] = R[^ [first;native]].
Proof.
  intro based. unfold RelativeProjectedTowerJudgments.reindexed_over,R.
  apply sub_ty_comp. intros [|[|i]].
  - reflexivity.
  - exact (native_open_at based).
  - change (sub (at_ [t]) (var (1+i)) = at_ [first;native] (2+i)).
    destruct i; reflexivity.
Qed.

Theorem relative_projected_level_canonical_at :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma t Raw) ->
  derivable Sigma (j_tm Gamma first (C[^ [native]])) /\
  derivable Sigma (j_tm Gamma over (R[^ [first;native]])).
Proof.
  intros checked level_t tt.
  assert (based : base_of (relative_raw_hom level) <> None).
  { pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level level_t) as shape.
    rewrite shape at 1. discriminate. }
  assert (args_t : derivable Sigma (j_args Gamma [t] [Raw])).
  { apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (Presupposition.term_context _ _ _ _ tt).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (relative_level_canonical_first_typed Sigma Gamma W X B p D d level level_t) as ft.
  pose proof (relative_level_canonical_over_typed Sigma Gamma W X B p D d level level_t) as ot.
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [Raw] [t]
    (relative_posted_first level) _ checked args_t ft) as f_t.
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [Raw] [t]
    (relative_posted_over level) _ checked args_t ot) as o_t.
  rewrite reindexed_first_at in f_t by exact based.
  rewrite reindexed_over_at in o_t by exact based.
  exact (conj f_t o_t).
Qed.
End Canonical.

Lemma relative_projected_native_open_substitution rho D d level :
  base_of (relative_raw_hom level) <> None ->
  sub (up_sub 1 rho) (RelativeProjectedTowerJudgments.open_native D d level) =
  RelativeProjectedTowerJudgments.open_native (sub rho D) (sub rho d) (relative_projected_level_substitution level rho).
Proof.
  intro based.
  unfold RelativeProjectedTowerJudgments.open_native,RelativeProjectedTowerSyntax.native.
  change (sub (up_sub 1 rho) (term ?c)) with (term (sub_cel (up_sub 1 rho) c)).
  rewrite postc_substitution.
  - rewrite !sub_wk_ambient.
    change (term (postc (Cel (relative_raw_hom (relative_projected_level_substitution
      (relative_projected_level_substitution level (fun i => var (1+i))) (up_sub 1 rho))) (var 0))
      (wk 1 (sub rho D)) (wk 1 (sub rho d))) =
      term (postc (Cel (relative_raw_hom (relative_projected_level_substitution
        (relative_projected_level_substitution level rho) (fun i => var (1+i)))) (var 0))
        (wk 1 (sub rho D)) (wk 1 (sub rho d)))).
    now rewrite relative_projected_level_lift_commute.
  - change (base_of (sub_hom (fun i => var (1+i)) (relative_raw_hom level)) <> None).
    destruct (relative_raw_hom level) as [[domain|] gap chain]; [discriminate|contradiction].
Qed.
