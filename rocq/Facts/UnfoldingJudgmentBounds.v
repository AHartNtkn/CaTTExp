(* A judgment using only primitive operation heads is fixed by registry unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import OperationHeadBounds UnfoldingHeadBounds.

Definition side_condition_operation_head_bound (s : side_condition) : nat :=
  match s with
  | s_gap _ _ A | s_cells A | s_maps A => type_head_bound A
  | s_coherent D A => Nat.max (context_head_bound D) (type_head_bound A)
  | s_signature P | s_any P => signature_head_bound P
  end.

Definition natural_data_operation_head_bound (D : natural_data) : nat :=
  match D with
  | no_families => 0
  | displayed_families sources _ F G => Nat.max (args_head_bound sources)
      (Nat.max (motive_value_head_bound F) (motive_value_head_bound G))
  end.

Definition judgment_operation_head_bound (J : judgment) : nat :=
  match J with
  | j_ctx Γ => context_head_bound Γ
  | j_ty Γ A => Nat.max (context_head_bound Γ) (type_head_bound A)
  | j_tm Γ t A => Nat.max (context_head_bound Γ) (Nat.max (term_head_bound t) (type_head_bound A))
  | j_args Γ s Δ | j_sub Γ s Δ => Nat.max (context_head_bound Γ) (Nat.max (args_head_bound s) (context_head_bound Δ))
  | j_side s => side_condition_operation_head_bound s
  | j_natural Γ P C D => Nat.max (context_head_bound Γ)
      (Nat.max (signature_head_bound P) (Nat.max (type_head_bound C) (natural_data_operation_head_bound D)))
  end.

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
