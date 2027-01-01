(* Reindex the checked level under insertion of an ambient telescope. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ProjectedTelescopeWeakening RelativeProjectedTowerInstance
  RelativeProjectedTowerJudgments RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax
  RenamingSyntax SourceSubstitution Substitution UnaryPostWhiskTemplate.
Import ListNotations.

Section Weaken.
Context (Sigma : list opaque) (Gamma frame : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Local Definition n := length frame.
Local Definition shift i := var (n+i).
Local Definition moved := relative_projected_level_substitution level shift.
Local Definition Raw := ty_of (relative_raw_hom level).
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition C := RelativeProjectedTowerSyntax.C W X level.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition Raw' := ty_of (relative_raw_hom moved).
Local Definition A' := RelativeProjectedTowerSyntax.A (wk n D) (wk n d) moved.
Local Definition C' := RelativeProjectedTowerSyntax.C (wk n W) (wk n X) moved.
Local Definition R' := RelativeProjectedTowerSyntax.R (wk n W) (wk n X) (wk n B) (wk n p) moved.

Theorem relative_projected_level_weaken :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  relative_projected_level_typed Sigma (frame ++ Gamma) (wk n W) (wk n X) (wk n B) (wk n p) (wk n D) (wk n d) moved.
Proof.
  intros checked framed typed.
  destruct typed as [H_shape H_all H_positive H_formed A_formed O_all C_formed base_t R_formed first_t over_t].
  assert (raw_based : base_of (relative_raw_hom level) <> None).
  { rewrite H_shape at 1. discriminate. }
  assert (raw_same : sub_ty shift Raw = Raw').
  { unfold Raw,Raw',moved. now rewrite <- ty_of_substitution. }
  assert (a_same : sub_ty shift A = A').
  { unfold A. rewrite RelativeProjectedTowerSubstitution.A_substitution by assumption.
    unfold A',moved,shift. now rewrite <- !wk_as_sub. }
  assert (c_same : sub_ty (up_sub 1 shift) C = C').
  { unfold C. rewrite RelativeProjectedTowerSubstitution.C_substitution. unfold C',moved,shift. now rewrite <- !wk_as_sub. }
  assert (r_same : sub_ty (up_sub 2 shift) R = R').
  { unfold R. rewrite RelativeProjectedTowerSubstitution.R_substitution. unfold R',moved,shift. now rewrite <- !wk_as_sub. }
  assert (native_same : sub (up_sub 1 shift) (RelativeProjectedTowerJudgments.open_native D d level) =
    RelativeProjectedTowerJudgments.open_native (wk n D) (wk n d) moved).
  { rewrite relative_projected_native_open_substitution by exact raw_based.
    unfold moved,shift. now rewrite <- !wk_as_sub. }
  assert (first_same : sub_ty (up_sub 1 shift)
    (RelativeProjectedTowerJudgments.reindexed_first W X D d level) =
    RelativeProjectedTowerJudgments.reindexed_first (wk n W) (wk n X) (wk n D) (wk n d) moved).
  { change (sub_ty (up_sub 1 shift)
      (sub_ty (fun i => match i with 0 => RelativeProjectedTowerJudgments.open_native D d level
        | S j => var (1+j) end) C) =
      sub_ty (fun i => match i with 0 =>
        RelativeProjectedTowerJudgments.open_native (wk n D) (wk n d) moved
        | S j => var (1+j) end) C').
    rewrite <- c_same.
    transitivity (sub_ty (fun i =>
      sub (up_sub 1 shift)
        (match i with 0 => RelativeProjectedTowerJudgments.open_native D d level | S j => var (1+j) end)) C).
    - apply sub_ty_comp. reflexivity.
    - symmetry. apply sub_ty_comp. intros [|i]; [symmetry; exact native_same|reflexivity]. }
  assert (over_same : sub_ty (up_sub 1 shift)
    (RelativeProjectedTowerJudgments.reindexed_over W X B p D d level) =
    RelativeProjectedTowerJudgments.reindexed_over (wk n W) (wk n X) (wk n B) (wk n p) (wk n D) (wk n d) moved).
  { change (sub_ty (up_sub 1 shift)
      (sub_ty (fun i => match i with 0 => relative_posted_first level
        | 1 => RelativeProjectedTowerJudgments.open_native D d level
        | S (S j) => var (1+j) end) R) =
      sub_ty (fun i => match i with 0 => relative_posted_first moved
        | 1 => RelativeProjectedTowerJudgments.open_native (wk n D) (wk n d) moved
        | S (S j) => var (1+j) end) R').
    rewrite <- r_same.
    transitivity (sub_ty (fun i =>
      sub (up_sub 1 shift) (match i with
      | 0 => relative_posted_first level
      | 1 => RelativeProjectedTowerJudgments.open_native D d level
      | S (S j) => var (1+j)
      end)) R).
    - apply sub_ty_comp. reflexivity.
    - symmetry. apply sub_ty_comp. intros [|[|i]]; [reflexivity|symmetry; exact native_same|reflexivity]. }
  pose proof (weaken_projected_point Sigma Gamma frame checked framed Raw H_formed) as raw_t'.
  pose proof (weaken_projected_point Sigma Gamma frame checked framed A A_formed) as a_t'.
  pose proof (weaken_projected_first Sigma Gamma frame checked framed A C C_formed) as c_t'.
  pose proof (weaken_projected_over Sigma Gamma frame checked framed A C R R_formed) as r_t'.
  pose proof (weaken_projected_body Sigma Gamma frame checked framed A _ _ base_t) as base_t'.
  pose proof (weaken_projected_body Sigma Gamma frame checked framed Raw _ _ first_t) as first_t'.
  pose proof (weaken_projected_body Sigma Gamma frame checked framed Raw _ _ over_t) as over_t'.
  unfold ProjectedTelescopeWeakening.weakTy,ProjectedTelescopeWeakening.weakTm in c_t',r_t',base_t',first_t',over_t'.
  unfold ProjectedTelescopeWeakening.shift,ProjectedTelescopeWeakening.n in raw_t',a_t',c_t',r_t',base_t',first_t',over_t'.
  fold n shift in raw_t',a_t',c_t',r_t',base_t',first_t',over_t'.
  unfold RelativeProjectedTowerJudgments.Raw,RelativeProjectedTowerJudgments.A,
    RelativeProjectedTowerJudgments.C,RelativeProjectedTowerJudgments.O,
    RelativeProjectedTowerJudgments.R in raw_t',a_t',c_t',r_t',base_t',first_t',over_t'.
  fold Raw A C R in raw_t',a_t',c_t',r_t',base_t',first_t',over_t'.
  rewrite raw_same in raw_t',first_t',over_t'.
  rewrite a_same in a_t',c_t',r_t',base_t'.
  rewrite c_same in c_t',r_t'. rewrite r_same in r_t'.
  rewrite first_same in first_t'. rewrite over_same in over_t'.
  rewrite <- ty_of_substitution, unary_post_result_hom_substitution in base_t'.
  - rewrite relative_open_hom_substitution, !sub_wk_ambient in base_t'.
    unfold RelativeProjectedTowerSubstitution.Hchanged,shift,moved in base_t'. rewrite <- !wk_as_sub in base_t'.
    constructor; try assumption.
    + unfold moved,relative_projected_level_substitution, RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom].
      rewrite H_shape at 1. unfold sub_hom,shift. cbn [base_of gap_of faces option_map sub_args map].
      now rewrite <- !wk_as_sub.
    + unfold moved,relative_projected_level_substitution, RelativeProjectedTowerSyntax.H.
      cbn [relative_raw_hom sub_hom faces].
      apply Forall_map. eapply Forall_impl; [|exact H_all]. now intros [[k u] v].
    + unfold moved,relative_projected_level_substitution, RelativeProjectedTowerSyntax.H.
      cbn [relative_raw_hom sub_hom faces].
      intro empty. apply H_positive. now apply map_eq_nil in empty.
    + unfold moved,relative_projected_level_substitution. cbn [relative_open_faces].
      apply Forall_map. eapply Forall_impl; [|exact O_all]. now intros [[k u] v].
  - unfold relative_open_hom. discriminate.
  - unfold relative_open_hom. cbn [with_face faces].
    intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate.
Qed.
End Weaken.
