(* Finite substitutions whose arguments are variables (Thm 1). *)
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import TypedRenaming FiniteSubstitution SubstitutionJudgment TypingScope.

Local Definition variable_images (ρ : nat -> nat) start count :=
  map (fun i => var (ρ i)) (seq start count).

Local Lemma variable_images_lookup ρ start count i : i < count ->
  at_ (variable_images ρ start count) i = var (ρ (start + i)).
Proof.
  revert start i. induction count as [|count IH]; intros start [|i] bound; try lia.
  - cbn [at_ variable_images seq map nth]. now rewrite Nat.add_0_r.
  - change (at_ (variable_images ρ (S start) count) i = var (ρ (start + S i))).
    rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Local Lemma variable_images_type ρ start count A : scoped_ty count A ->
  A[^ variable_images ρ start count] = ren_ty ρ (wk_ty start A).
Proof.
  intros scope. unfold wk_ty.
  rewrite (ren_ty_ren (Nat.add start) ρ (fun i => ρ (start + i))) by reflexivity.
  rewrite ren_ty_as_sub. apply (sub_ty_agree _ _ _ _ scope).
  intros i bound. now apply variable_images_lookup.
Qed.

Local Lemma variable_arguments_lookup_iff Σ Δ ρ E start :
  scoped_ctx 0 E ->
  (derivable Σ (j_args Δ (variable_images ρ start (length E)) E) <->
   derivable Σ (j_ctx Δ) /\
   forall i A, nth_error E i = Some A ->
     derivable Σ (j_tm Δ (var (ρ (start + i))) (ren_ty ρ (wk_ty (S (start + i)) A)))).
Proof.
  revert start. induction E as [|B E IH]; intros start scope.
  - cbn [length variable_images seq map]. rewrite arguments_empty_iff.
    split; [|now intros [formed _]]. intros formed. split; [exact formed|].
    intros [|i] A found; discriminate.
  - change (scoped_ty (length E + 0) B /\ scoped_ctx 0 E) in scope.
    destruct scope as [head tail]. rewrite Nat.add_0_r in head.
    change (variable_images ρ start (length (B :: E))) with
      (var (ρ start) :: variable_images ρ (S start) (length E)).
    rewrite arguments_ext_iff, (IH _ tail), variable_images_type by assumption.
    split.
    + intros [[formed lookup] type]. split; [exact formed|].
      intros [|i] A found.
      * injection found as <-. now rewrite Nat.add_0_r.
      * replace (start + S i) with (S start + i) by lia. now apply lookup.
    + intros [formed lookup]. split.
      * split; [exact formed|]. intros i A found.
        replace (S start + i) with (start + S i) by lia.
        exact (lookup (S i) A found).
      * specialize (lookup 0 B eq_refl). now rewrite Nat.add_0_r in lookup.
Qed.

Local Lemma variable_rule_lookup Σ Δ i A :
  derivable Σ (j_tm Δ (var i) A) ->
  exists B, nth_error Δ i = Some B /\ A = wk_ty (S i) B.
Proof.
  intros derived. inversion derived as [? ps row _]; subst.
  inversion row as [| | | | | | | |Γ t T qs computed| |]; subst.
  cbn [rule_tm] in computed. destruct (nth_error Δ i) as [B|] eqn:found; [|discriminate].
  injection computed as _ <-. now exists B.
Qed.

Lemma typed_renaming_iff_scoped_substitution Σ Γ Δ ρ : scoped_ctx 0 Γ ->
  (typed_renaming Σ Γ Δ ρ <->
   derivable Σ (j_sub Δ (ren_args ρ (ids (length Γ))) Γ)).
Proof.
  intros scope. unfold ren_args, ids, typed_renaming. rewrite map_map.
  change (map (fun i => var (ρ i)) (seq 0 (length Γ))) with
    (variable_images ρ 0 (length Γ)).
  rewrite substitution_iff, (variable_arguments_lookup_iff Σ Δ ρ Γ 0 scope).
  split.
  - intros [target [source lookup]]. split; [exact target|]. split; [exact source|].
    intros i A found. destruct (lookup i A found) as (B & image & type).
    change (derivable Σ (j_tm Δ (var (ρ i)) (ren_ty ρ (wk_ty (S i) A)))).
    rewrite type. now apply variable_derivable.
  - intros [target [source lookup]]. split; [exact target|]. split; [exact source|].
    intros i A found. exact (variable_rule_lookup Σ Δ _ _ (lookup i A found)).
Qed.

Theorem typed_renaming_iff_substitution Σ Γ Δ ρ : definitions_ok Σ ->
  (typed_renaming Σ Γ Δ ρ <->
   derivable Σ (j_sub Δ (ren_args ρ (ids (length Γ))) Γ)).
Proof.
  intros defined. split.
  - intros typed. apply typed_renaming_iff_scoped_substitution; [|exact typed].
    apply (checked_context_scope Σ defined). exact (Logic.proj1 typed).
  - intros substitution. apply typed_renaming_iff_scoped_substitution; [|exact substitution].
    apply (checked_context_scope Σ defined). now apply substitution_target in substitution.
Qed.
