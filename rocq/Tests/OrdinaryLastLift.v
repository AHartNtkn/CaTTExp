(* A Last star row whose carrier source is recovered from a typed pullback. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Facts Require Import LastCommaCovariance OrdinaryLastLiftFormation
  RelativePlacementTransport SourceSubstitution.
Import ListNotations.

Local Definition Γ := sg_ctx [el Cocart After; carrier].
Local Definition tail := [field (maps [var 0] (var 9)) [Some 1]; carrier].
Local Definition family := Fam Cocart After (vs 2 fib_size).
Local Definition boundary := pulled (var 1) (var 0) (var 10) family.
Local Definition whole := star_cell To boundary boundary (Some 2) [] :: tail.

Local Lemma boundary_is_placed : star_term tail [] None boundary.
Proof.
  apply pulled_ok, family_over.
  - now exists (var 8).
  - change (Forall (over_ctx 2) (map var (seq 2 fib_size))).
    apply Forall_map, Forall_forall. intros i member. apply in_seq in member.
    exists (var (i - 2)). change (var (2 + (i - 2)) = var i). f_equal. lia.
  - reflexivity.
Qed.

Local Lemma boundary_covariant : cov tail [] None (val_total boundary).
Proof.
  assert (total : cov tail [] None (fam_total family))
    by (apply cov_fixed, fixed_over; now exists (var 7)).
  assert (carrier_cov : cov tail [] None (var 1)) by (apply cov_carrier; discriminate).
  assert (base : cov tail [] None (var 10))
    by (apply cov_fixed, fixed_over; now exists (var 8)).
  change (cov tail [] None (pull (fam_total family) (var 1) (var 10) (fam_map family) (var 0))).
  apply covariance_of_pull.
  - exact (covariance_after_prefix [carrier] tail _ total).
  - exact (covariance_after_prefix [canonical_first (fam_total family); carrier] tail _ carrier_cov).
  - exact (covariance_after_prefix
      [canonical_second (var 1); canonical_first (fam_total family); carrier] tail _ base).
Qed.

Local Lemma tail_placed : all_entries LastOnly [] [] None tail.
Proof.
  constructor; [repeat constructor|].
  apply ok_field; [exact I|exact I| | |].
  - constructor; [|constructor]. split; [cbn; lia|now exists (var 0)].
  - apply (between_last _ _ _ _ _ [] (var 0) [] (var 9)).
    + reflexivity.
    + constructor.
    + apply from_X. exact (carrier_at_prefix [] []).
    + constructor.
    + apply cov_fixed, fixed_over. now exists (var 8).
    + intro point. exfalso. apply point. reflexivity.
  - intros _. split; [exact I|reflexivity].
Qed.

Local Lemma whole_placed : all_entries LastOnly [] [] None whole.
Proof.
  constructor; [exact tail_placed|].
  apply ok_star_cell.
  - discriminate.
  - split; reflexivity.
  - exact boundary_is_placed.
  - exact boundary_is_placed.
  - reflexivity.
  - reflexivity.
  - intros _. apply from_X. exact (carrier_at_prefix [field (maps [var 0] (var 9)) [Some 1]] []).
  - intro different. exact (False_rect _ (different eq_refl)).
  - exact boundary_covariant.
  - intros absurd. exact (False_rect _ (absurd eq_refl)).
  - split; [cbn; lia|]. exists (val_total boundary). apply wk_zero.
Qed.

Example checked_ordinary_last_star_lift Σ s T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ (eLift (Sg Last whole) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked.
  exact (baseless_last_lift_contraction_formation Σ Γ whole s T δ checked whole_placed).
Qed.
