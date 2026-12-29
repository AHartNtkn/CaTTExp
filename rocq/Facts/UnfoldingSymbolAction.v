(* The operation case of opaque elimination for an appended definition. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds RuleResultScope
  UnfoldingHeadBounds UnfoldingRules.

Definition interface_head_bound (D : list ty) (A : ty) :=
  Nat.max (context_head_bound D) (type_head_bound A).

Definition primitive_interface_head_bound : Prop :=
  forall i, i < symbol_count ->
    interface_head_bound (fst (kernel_symbol i)) (snd (kernel_symbol i)) <= symbol_count.

(* A registry can satisfy this interface bound before validating ordinary
   derivations over it. *)
Definition symbol_interfaces_bounded Σ : Prop :=
  forall i D A, symbol Σ i = Some (D, A) ->
    interface_head_bound D A <= symbol_count + length Σ.

Lemma newest_opaque_symbol Σ o :
  symbol (Σ ++ [o]) (symbol_count + length Σ) = Some (arity o, result o).
Proof.
  rewrite symbol_check_equation, (Logic.proj2 (Nat.ltb_ge _ _)) by lia.
  replace (symbol_count + length Σ - symbol_count) with (length Σ) by lia.
  rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma symbol_before_opaque_extension Σ o i :
  i <> symbol_count + length Σ -> symbol (Σ ++ [o]) i = symbol Σ i.
Proof.
  intros other. rewrite !symbol_check_equation.
  destruct (i <? symbol_count) eqn:primitive; [reflexivity|].
  apply Nat.ltb_ge in primitive.
  destruct (Nat.lt_ge_cases (i - symbol_count) (length Σ)) as [earlier|after].
  - now rewrite nth_error_app1.
  - assert (outside : length (Σ ++ [o]) <= i - symbol_count)
      by (rewrite length_app; cbn [length]; lia).
    rewrite (Logic.proj2 (nth_error_None _ _) outside), (Logic.proj2 (nth_error_None _ _) after).
    reflexivity.
Qed.

(* The bound is needed only for ordinary formation judgments. In particular,
   no head bound is required on the annotations carried by a side judgment. *)
Definition typed_interface_head_bound Σ : Prop :=
  forall D A, derivable Σ (j_ty D A) ->
    interface_head_bound D A <= symbol_count + length Σ.

Lemma extension_unfolding_symbol_action Σ o :
  symbol_interfaces_bounded Σ ->
  interface_head_bound (arity o) (result o) <= symbol_count + length Σ ->
  derivable Σ (j_tm (arity o) (body o) (result o)) ->
  unfolding_symbol_action (symbol_count + length Σ) (body o) (Σ ++ [o]) Σ.
Proof.
  intros interfaces newest body_typed i D A found.
  destruct (i =? symbol_count + length Σ) eqn:is_newest.
  - apply Nat.eqb_eq in is_newest. subst i.
    rewrite newest_opaque_symbol in found. injection found as <- <-.
    apply Nat.max_lub_iff in newest as [arity_bounded result_bounded].
    now rewrite unfold_context_head_bounded, unfold_type_head_bounded.
  - apply Nat.eqb_neq in is_newest.
    rewrite symbol_before_opaque_extension in found by exact is_newest.
    destruct (Logic.proj1 (Nat.max_lub_iff _ _ _) (interfaces i D A found)) as [arity_bounded result_bounded].
    now rewrite unfold_context_head_bounded, unfold_type_head_bounded.
Qed.
