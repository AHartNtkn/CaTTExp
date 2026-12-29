(* The self-pullback witness is a fixed template instantiated at its arguments. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import CheckedRegistryHeadBounds NamedHeadBounds SelfPullSubstitution
  UnfoldingHeadBounds UnfoldingSubstitution.

Section SelfPull.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Definition self_pull_template := self_pull (var 0) (var 1) (var 2).

Theorem unfold_self_pull E X p :
  (U (fst (self_pull E X p)), U (snd (self_pull E X p))) = self_pull (U E) (U X) (U p).
Proof.
  pose proof (self_pull_pair_substitution (at_ [E; X; p]) (var 0) (var 1) (var 2)) as instantiate.
  change (((fst self_pull_template)[! [E; X; p]], (snd self_pull_template)[! [E; X; p]]) =
    self_pull E X p) in instantiate.
  rewrite <- instantiate.
  change ((U ((fst self_pull_template)[! [E; X; p]]), U ((snd self_pull_template)[! [E; X; p]])) =
    self_pull (U E) (U X) (U p)).
  rewrite !unfold_instantiate_tm.
  destruct (bounded_identity_pull_all h (var 0) (var 1) (var 2)
    (bounded_var h 0) (bounded_var h 1) (bounded_var h 2)) as [first second].
  pose proof (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b))) as stable.
  assert (first_fixed : U (fst self_pull_template) = fst self_pull_template) by exact (stable _ first).
  assert (second_fixed : U (snd self_pull_template) = snd self_pull_template) by exact (stable _ second).
  rewrite first_fixed, second_fixed.
  exact (self_pull_pair_substitution (at_ [U E; U X; U p]) (var 0) (var 1) (var 2)).
Qed.
End SelfPull.
