(* Recover the ambient parameters written in a pullback or a Core. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition SignatureProjectionTyping
  SubstitutionJudgment TypedRenaming WeakeningReflection.

Local Lemma thenm_right_argument_typed Σ Γ X Y Z p q A :
  derivable Σ (j_tm Γ (thenm X Y Z p q) A) ->
  derivable Σ (j_tm Γ q (maps [Y] Z)).
Proof.
  intro typed.
  change (derivable Σ (j_tm Γ
    (coh [maps [var 3] (var 2); maps [var 0] (var 2); star; star; star]
      (maps [var 2] (var 3)) [q; p; X; Z; Y]) A)) in typed.
  apply SignatureProjectionTyping.typed_coherence_arguments in typed.
  apply arguments_ext_iff in typed as [_ right].
  exact right.
Qed.

Local Lemma literal_map_target Σ Γ Xs Z :
  derivable Σ (j_ty Γ (maps Xs Z)) -> derivable Σ (j_tm Γ Z star).
Proof.
  intro typed.
  exact (Forall_inv (displayed_map_objects_typed Σ Γ (maps Xs Z) I typed)).
Qed.

Lemma pull_parameters_readback Σ Γ E S N p q :
  definitions_ok Σ -> derivable Σ (j_tm Γ (pull E S N p q) star) ->
  derivable Σ (j_tm Γ E star) /\ derivable Σ (j_tm Γ S star) /\
  derivable Σ (j_tm Γ N star) /\ derivable Σ (j_tm Γ q (maps [S] N)).
Proof.
  intros registry typed.
  destruct (generated_object_signature_premises _ _ _ _ _ typed) as [_ rows].
  pose proof (Forall_inv rows) as formed.
  set (E1 := maps [var 0] (wk 1 E)).
  set (S2 := maps [var 1] (wk 2 S)).
  set (base := maps [var 2] (wk 3 N)).
  set (left := thenm (var 2) (wk 3 E) (wk 3 N) (var 1) (wk 3 p)).
  set (right := thenm (var 2) (wk 3 S) (wk 3 N) (var 0) (wk 3 q)).
  change (derivable Σ (j_ctx (eqT base left right :: S2 :: E1 :: star :: Γ))) in formed.
  pose proof (context_suffix Σ [eqT base left right] _ formed) as source_context.
  pose proof (context_suffix Σ [S2] _ source_context) as total_context.
  pose proof (TypedRenaming.context_head _ _ _ formed) as square.
  pose proof (typed_comparison_endpoints _ _ _ _ _ square) as [_ right_typed].
  assert (based : derivable Σ (j_ty (S2 :: E1 :: star :: Γ) base)).
  {
    change (derivable Σ (j_ty (S2 :: E1 :: star :: Γ) (cell Eq 1 base left right))) in square.
    inversion square as [J ps row premises]; subst. inversion row; subst.
    exact (Forall_inv premises).
  }
  split.
  - apply (strengthen_weakened_term Σ [star] Γ E star registry).
    exact (literal_map_target _ _ _ _ (TypedRenaming.context_head _ _ _ total_context)).
  - split.
    + apply (strengthen_weakened_term Σ [E1; star] Γ S star registry).
      exact (literal_map_target _ _ _ _ (TypedRenaming.context_head _ _ _ source_context)).
    + split.
      * apply (strengthen_weakened_term Σ [S2; E1; star] Γ N star registry).
        exact (literal_map_target _ _ _ _ based).
      * apply (strengthen_weakened_term Σ [S2; E1; star] Γ q (maps [S] N) registry).
        exact (thenm_right_argument_typed _ _ _ _ _ _ _ _ right_typed).
Qed.

Lemma core_parameter_readback Σ Γ Z :
  definitions_ok Σ -> derivable Σ (j_tm Γ (core Z) star) ->
  derivable Σ (j_tm Γ Z star).
Proof.
  intros registry typed.
  destruct (generated_object_signature_premises _ _ _ _ _ typed) as [_ rows].
  pose proof (Forall_inv rows) as formed.
  remember (sg_ctx (entries (core_sg Z))) as C eqn:shown in formed.
  pose proof (context_suffix Σ (firstn 4 C) (skipn 4 C ++ Γ)) as suffix.
  rewrite app_assoc, firstn_skipn in suffix.
  specialize (suffix formed).
  subst C.
  change (derivable Σ (j_ctx (maps [var 0] (wk 1 Z) :: star :: Γ))) in suffix.
  apply (strengthen_weakened_term Σ [star] Γ Z star registry).
  exact (literal_map_target _ _ _ _ (TypedRenaming.context_head _ _ _ suffix)).
Qed.
