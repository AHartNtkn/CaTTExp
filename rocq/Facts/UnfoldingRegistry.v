(* Eliminate checked opaque definitions and preserve primitive judgments. *)
From CaTTExp.Kernel Require Import OperationHeads Rules Unfolding.
From CaTTExp.Facts Require Import CheckedRegistryHeadBounds OperationHeadBounds TermFormation
  UnfoldingDerivation UnfoldingHeadBounds.

(* A judgment using only primitive operation heads is fixed by registry unfolding. *)

Section Stable.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).

Local Lemma unfold_arguments_head_bounded s : args_head_bound s <= h -> unfold_args h b s = s.
Proof.
  intros bounded. unfold args_head_bound in bounded.
  apply list_head_bound_iff in bounded. rewrite Forall_forall in bounded.
  unfold unfold_args. rewrite <- (map_id s) at 2. apply map_ext_in. intros t member.
  exact (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b)) t (bounded t member)).
Qed.

Local Lemma unfold_side_head_bounded s : side_condition_operation_head_bound s <= h -> unfold_side h b s = s.
Proof.
  destruct s; cbn [side_condition_operation_head_bound unfold_side]; intros bounded.
  all: try solve [now rewrite unfold_type_head_bounded].
  - apply Nat.max_lub_iff in bounded as [context type].
    now rewrite unfold_context_head_bounded, unfold_type_head_bounded.
  - destruct (unfold_head_bounded_syntax h b) as (_ & _ & _ & signature & _). now rewrite signature.
  - destruct (unfold_head_bounded_syntax h b) as (_ & _ & _ & signature & _). now rewrite signature.
Qed.

Local Lemma unfold_natural_data_head_bounded D :
  natural_data_operation_head_bound D <= h -> unfold_natural_data h b D = D.
Proof.
  destruct D; [reflexivity|]. cbn [natural_data_operation_head_bound unfold_natural_data].
  rewrite !Nat.max_lub_iff. intros (sources_bounded & left & right).
  destruct (unfold_head_bounded_syntax h b) as (_ & _ & _ & _ & _ & _ & _ & _ & values).
  now rewrite unfold_arguments_head_bounded, !values.
Qed.

Lemma unfold_judgment_head_bounded J :
  judgment_operation_head_bound J <= h -> unfold_judgment h b J = J.
Proof.
  destruct J; cbn [judgment_operation_head_bound unfold_judgment]; rewrite ?Nat.max_lub_iff.
  - intros context. now rewrite unfold_context_head_bounded.
  - intros [context type]. now rewrite unfold_context_head_bounded, unfold_type_head_bounded.
  - intros (context & term & type).
    pose proof (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b))) as terms.
    now rewrite unfold_context_head_bounded, terms, unfold_type_head_bounded.
  - intros (source & args & target).
    now rewrite !unfold_context_head_bounded, unfold_arguments_head_bounded.
  - intros (source & args & target).
    now rewrite !unfold_context_head_bounded, unfold_arguments_head_bounded.
  - intros side. now rewrite unfold_side_head_bounded.
  - intros (context & signature & type & data).
    destruct (unfold_head_bounded_syntax h b) as (_ & _ & _ & signature_fixed & _).
    now rewrite unfold_context_head_bounded, signature_fixed, unfold_type_head_bounded,
      unfold_natural_data_head_bounded.
Qed.
End Stable.

Theorem unfold_registry_preserves_primitive_judgment Σ J :
  judgment_operation_head_bound J <= symbol_count -> unfold_registry Σ J = J.
Proof.
  intro primitive. unfold unfold_registry.
  assert (stable : forall Σ next, symbol_count <= next -> unfold_registry_from unfold_judgment next Σ J = J).
  { intros registry. induction registry as [|o registry IH]; intros next bound; [reflexivity|].
    cbn [unfold_registry_from]. rewrite IH by now apply Nat.le_le_succ_r.
    apply unfold_judgment_head_bounded. exact (Nat.le_trans _ _ _ primitive bound). }
  exact (stable Σ _ (Nat.le_refl _)).
Qed.

(* Eliminate checked opaque definitions from newest to oldest. *)

Definition registry_unfolding_computations : Prop :=
  forall h b, symbol_count <= h -> not_var b ->
    unfolding_indexed_rows h b /\ unfolding_remaining_contractions h b.

Theorem unfold_checked_registry_from_computations Σ :
  registry_unfolding_computations -> definitions_ok Σ ->
  forall J, derivable Σ J -> derivable [] (unfold_registry Σ J).
Proof.
  intros computations checked.
  induction checked as [|Σ D A t checked IH typed formed nonvariable]; intros J derived.
  - exact derived.
  - rewrite unfold_registry_last. apply IH.
    assert (registered : definitions_ok (Σ ++ [Opaque D A t]))
      by exact (one_more Σ D A t checked typed formed nonvariable).
    assert (newest : symbol_count <= symbol_count + length Σ) by apply Nat.le_add_r.
    assert (cutoff : 1 <= symbol_count + length Σ) by (unfold symbol_count in *; lia).
    destruct (computations (symbol_count + length Σ) t newest nonvariable) as [indexed contractions].
    eapply unfold_derivable_from_rows; [exact nonvariable|exact cutoff|exact checked| |exact indexed|exact contractions|exact derived].
    exact (checked_extension_symbol_action Σ (Opaque D A t) registered).
Qed.

Theorem primitive_judgment_conservative_from_computations Σ J :
  registry_unfolding_computations -> definitions_ok Σ -> judgment_operation_head_bound J <= symbol_count ->
  (derivable Σ J <-> derivable [] J).
Proof.
  intros computations checked primitive. split.
  - intros derived. pose proof (unfold_checked_registry_from_computations Σ computations checked J derived) as expanded.
    now rewrite unfold_registry_preserves_primitive_judgment in expanded.
  - intros primitive_derivation. change (derivable ([] ++ Σ) J).
    now apply derivable_registry_extension.
Qed.
