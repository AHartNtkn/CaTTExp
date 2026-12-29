(* Recover bounds for a checked registry from preservation over bounded interfaces. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import UnfoldingSymbolAction RuleResultScope
  PrimitiveInterfaceHeadBounds.

Local Lemma empty_symbol_interfaces_bounded :
  symbol_interfaces_bounded [].
Proof.
  intros i D A found. rewrite symbol_check_equation in found.
  destruct (i <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive. injection found as interface.
    pose proof (primitive_interfaces_bounded i primitive) as bound.
    rewrite interface in bound. cbn [fst snd] in bound.
    now rewrite Nat.add_0_r.
  - now rewrite nth_error_nil in found.
Qed.

Lemma extend_symbol_interfaces_bounded Σ o :
  symbol_interfaces_bounded Σ ->
  interface_head_bound (arity o) (result o) <= symbol_count + length Σ ->
  symbol_interfaces_bounded (Σ ++ [o]).
Proof.
  intros interfaces newest i D A found.
  assert (cutoff : symbol_count + length Σ <= symbol_count + length (Σ ++ [o]))
    by (rewrite length_app; lia).
  eapply Nat.le_trans; [|exact cutoff].
  destruct (Nat.eq_dec i (symbol_count + length Σ)) as [->|earlier].
  - rewrite newest_opaque_symbol in found. now injection found as <- <-.
  - rewrite symbol_before_opaque_extension in found by exact earlier.
    now apply (interfaces i).
Qed.

Theorem checked_interfaces_bounded_from_ordinary :
  (forall Σ, symbol_interfaces_bounded Σ -> typed_interface_head_bound Σ) ->
  forall Σ, definitions_ok Σ -> symbol_interfaces_bounded Σ.
Proof.
  intros ordinary Σ checked.
  induction checked as [|Σ D A t checked IH term type nonvariable].
  - exact empty_symbol_interfaces_bounded.
  - apply extend_symbol_interfaces_bounded; [exact IH|].
    exact (ordinary Σ IH D A type).
Qed.
