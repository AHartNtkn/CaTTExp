(* The operation case of opaque elimination for an appended definition. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import OperationHeadBounds RuleResultScope TermFormation
  UnfoldingHeadBounds UnfoldingRules.

Definition interface_head_bound (D : list ty) (A : ty) :=
  Nat.max (context_head_bound D) (type_head_bound A).

Definition primitive_interface_head_bound : Prop :=
  forall i, i < symbol_count ->
    interface_head_bound (fst (kernel_symbol i)) (snd (kernel_symbol i)) <= symbol_count.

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

Lemma checked_registry_symbol_head_bound Σ i D A :
  primitive_interface_head_bound -> definitions_ok Σ -> typed_interface_head_bound Σ ->
  symbol Σ i = Some (D, A) ->
  interface_head_bound D A <= symbol_count + length Σ.
Proof.
  intros primitives checked ordinary found.
  rewrite symbol_check_equation in found.
  destruct (i <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive. injection found as interface.
    pose proof (primitives i primitive) as bounded.
    rewrite interface in bounded. cbn [fst snd] in bounded. lia.
  - destruct (nth_error Σ (i - symbol_count)) as [o|] eqn:lookup; [|discriminate].
    injection found as <- <-.
    apply ordinary. exact (Logic.proj2 (opaque_declaration_in_registry Σ _ o checked lookup)).
Qed.

Theorem checked_extension_unfolding_symbol_action Σ o :
  primitive_interface_head_bound -> definitions_ok (Σ ++ [o]) -> typed_interface_head_bound Σ ->
  unfolding_symbol_action (symbol_count + length Σ) (body o) (Σ ++ [o]) Σ.
Proof.
  intros primitives checked ordinary i D A found.
  assert (last : nth_error (Σ ++ [o]) (length Σ) = Some o).
  { rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  destruct (opaque_declaration_at_prefix _ _ _ checked last) as
    (prefix_checked & body_typed & type_formed & _).
  rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in prefix_checked, body_typed, type_formed.
  destruct (i =? symbol_count + length Σ) eqn:is_newest.
  - apply Nat.eqb_eq in is_newest. subst i.
    rewrite newest_opaque_symbol in found. injection found as <- <-.
    specialize (ordinary (arity o) (result o) type_formed).
    unfold interface_head_bound in ordinary. apply Nat.max_lub_iff in ordinary as [arity_bounded result_bounded].
    now rewrite unfold_context_head_bounded, unfold_type_head_bounded.
  - apply Nat.eqb_neq in is_newest.
    rewrite symbol_before_opaque_extension in found by exact is_newest.
    pose proof (checked_registry_symbol_head_bound _ _ _ _ primitives prefix_checked ordinary found) as bounded.
    unfold interface_head_bound in bounded. apply Nat.max_lub_iff in bounded as [arity_bounded result_bounded].
    now rewrite unfold_context_head_bounded, unfold_type_head_bounded.
Qed.
