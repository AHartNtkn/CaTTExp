(* Thms 4 and 6. Formation for variables, coherences, opaque symbols, contractions and generators. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations Presupposition RenamingSound
  RuleResultScope RuleWidths SubstitutionJudgment TypedRenaming TypingScope.
Import ListNotations.

Theorem variable_rule_formation Σ Γ i A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (var i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked row premises. cbn [rule_tm] in row.
  destruct (nth_error Γ i) as [B|] eqn:lookup; [|discriminate].
  injection row as <- <-.
  apply nth_error_split in lookup as (prefix & tail & -> & <-).
  pose proof (Forall_inv premises) as formed.
  pose proof (context_suffix Σ prefix (B :: tail) formed) as binding.
  pose proof (TypedRenaming.context_head Σ tail B binding) as declared.
  replace (prefix ++ B :: tail) with ((prefix ++ [B]) ++ tail) in formed |- *
    by now rewrite <- app_assoc.
  pose proof (derivable_renaming_aligned Σ checked _ declared tail ((prefix ++ [B]) ++ tail) []
    (Nat.add (length (prefix ++ [B]))) eq_refl
    (typed_renaming_weaken Σ tail (prefix ++ [B]) formed)) as rename.
  change (derivable Σ (j_ty ((prefix ++ [B]) ++ tail)
    (ren_ty (up_ren 0 (Nat.add (length (prefix ++ [B])))) B))) in rename.
  rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add (length (prefix ++ [B]))))) in rename.
  unfold wk_ty. now rewrite length_app, Nat.add_1_r in rename.
Qed.

Theorem coherence_rule_formation Σ Γ Θ B s A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (coh Θ B s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked [= <- <-] premises.
  apply (substitute_complete_type Σ checked Θ Γ s B).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))).
  - exact (Forall_inv premises).
Qed.

Local Lemma symbol_extend Σ Δ h entry :
  symbol Σ h = Some entry -> symbol (Σ ++ Δ) h = Some entry.
Proof.
  rewrite !symbol_check_equation.
  destruct (h <? symbol_count); [auto|].
  intros found.
  assert (within : h - symbol_count < length Σ).
  { apply nth_error_Some. intros absent. now rewrite absent in found. }
  now rewrite nth_error_app1.
Qed.

Lemma derivable_registry_extension Σ Δ J :
  derivable Σ J -> derivable (Σ ++ Δ) J.
Proof.
  apply derivable_induction. intros J' ps row _ premises.
  eapply derive; [|exact premises].
  destruct row; try solve [constructor; assumption].
  rename H into accepted. apply r_tm. apply rule_tm_iff in accepted.
  destruct t; try exact accepted.
  cbn [rule_tm] in accepted |- *.
  destruct (symbol Σ h) as [[D B]|] eqn:found; [|discriminate].
  now rewrite (symbol_extend Σ Δ h _ found).
Qed.

Theorem opaque_declaration_at_prefix Σ i o :
  definitions_ok Σ -> nth_error Σ i = Some o ->
  definitions_ok (firstn i Σ) /\
  derivable (firstn i Σ) (j_tm (arity o) (body o) (result o)) /\
  derivable (firstn i Σ) (j_ty (arity o) (result o)) /\
  not_var (body o).
Proof.
  intros checked. revert i o.
  induction checked as [|Σ D A t checked IH typed formed nonvariable]; intros i o lookup.
  - destruct i; discriminate.
  - destruct (Nat.lt_ge_cases i (length Σ)) as [earlier | last].
    + rewrite nth_error_app1 in lookup by exact earlier.
      rewrite firstn_app. replace (i - length Σ) with 0 by lia.
      cbn [firstn]. rewrite app_nil_r. now apply IH.
    + rewrite nth_error_app2 in lookup by lia.
      destruct (i - length Σ) as [|remaining] eqn:index.
      * replace i with (length Σ) by lia.
        injection lookup as <-.
        rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
        now repeat split.
      * destruct remaining; discriminate.
Qed.

Theorem opaque_declaration_in_registry Σ i o :
  definitions_ok Σ -> nth_error Σ i = Some o ->
  derivable Σ (j_tm (arity o) (body o) (result o)) /\
  derivable Σ (j_ty (arity o) (result o)).
Proof.
  intros checked lookup.
  destruct (opaque_declaration_at_prefix Σ i o checked lookup) as (_ & typed & formed & _).
  rewrite <- (firstn_skipn i Σ) at 1 2. split;
    now apply derivable_registry_extension.
Qed.

Theorem opaque_declaration_formation Σ :
  definitions_ok Σ ->
  Forall (fun o => derivable Σ (j_ty (arity o) (result o))) Σ.
Proof.
  intros checked. apply Forall_forall. intros o declared.
  apply In_nth_error in declared as (i & lookup).
  exact (Logic.proj2 (opaque_declaration_in_registry Σ i o checked lookup)).
Qed.

Local Lemma opaque_application_row Σ Γ h s :
  symbol_count <= h ->
  rule_tm Σ Γ (op h s) =
  option_map (fun o => ([j_sub Γ s (arity o)], (result o)[^ s]))
    (nth_error Σ (h - symbol_count)).
Proof.
  intros opaque_index. cbn [rule_tm].
  rewrite symbol_check_equation, (Logic.proj2 (Nat.ltb_ge _ _) opaque_index).
  now destruct (nth_error Σ (h - symbol_count)).
Qed.

Theorem opaque_rule_formation Σ Γ h s A ps :
  definitions_ok Σ -> symbol_count <= h ->
  rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked opaque_index row premises.
  rewrite (opaque_application_row Σ Γ h s opaque_index) in row.
  destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:lookup; [|discriminate].
  injection row as <- <-.
  apply (substitute_complete_type Σ checked (arity o) Γ s (result o)).
  - exact (Forall_inv premises).
  - exact (Logic.proj2 (opaque_declaration_in_registry Σ _ o checked lookup)).
Qed.

(* The head step of opaque unfolding (Thm 13). *)
Theorem opaque_application_unfolding Σ Γ i s o A :
  definitions_ok Σ -> nth_error Σ i = Some o ->
  derivable Σ (j_tm Γ (op (symbol_count + i) s) A) ->
  derivable Σ (j_tm Γ ((body o)[! s]) A).
Proof.
  intros checked lookup typed.
  apply term_derivation_iff in typed as (ps & row & premises).
  rewrite opaque_application_row in row by lia.
  replace (symbol_count + i - symbol_count) with i in row by lia.
  rewrite lookup in row. injection row as <- <-.
  apply (substitute_complete_term Σ checked (arity o) Γ s (body o) (result o)).
  - exact (Forall_inv premises).
  - exact (Logic.proj1 (opaque_declaration_in_registry Σ i o checked lookup)).
Qed.

Theorem opaque_body_substitution_nonvariable Σ i o f :
  definitions_ok Σ -> nth_error Σ i = Some o -> not_var (sub f (body o)).
Proof.
  intros checked lookup.
  destruct (opaque_declaration_at_prefix Σ i o checked lookup) as (_ & _ & _ & nonvariable).
  destruct (body o); try contradiction; exact nonvariable.
Qed.

Lemma substitute_relative_type Σ Γ T s A :
  definitions_ok Σ -> derivable Σ (j_args Γ s T) ->
  derivable Σ (j_ty (T ++ Γ) A) -> derivable Σ (j_ty Γ (A[^ s])).
Proof.
  intros checked args formed.
  destruct (checked_arguments_scope Σ checked Γ s T args)
    as (base_scope & _ & telescope_scope & width).
  pose proof (Logic.proj2 (checked_type_scope Σ checked (T ++ Γ) A formed)) as scope.
  rewrite length_app, <- width in scope.
  rewrite <- (substitution_append_identity_type (length Γ) s A scope).
  apply (substitute_complete_type Σ checked (T ++ Γ) Γ _ A); [|exact formed].
  apply (substitution_telescope_iff Σ Γ s T base_scope telescope_scope
    (type_context Σ (T ++ Γ) A formed)).
  exact args.
Qed.

Theorem contraction_rule_formation Σ Γ E C p s A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (con E C p s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked row premises. cbn [rule_tm] in row.
  destruct (contracts_to Γ (motive_tel E)) as [K|]; [|discriminate].
  injection row as <- <-.
  apply Forall_app in premises as [_ ordinary].
  apply (substitute_relative_type Σ Γ (telescope K) s C checked).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail ordinary)))).
  - exact (Forall_inv ordinary).
Qed.

(* The result telescope is instantiated from its oldest declaration onward.
   An already generated suffix provides exactly the arguments for the next row. *)
Local Lemma generator_arguments Σ Γ P :
  Forall (derivable Σ) (j_side (s_signature P) :: sg_ok Γ P) ->
  forall T F, sg_ctx (entries P) = F ++ T ->
  derivable Σ (j_args Γ (map (gen P) (rev (seq 0 (length T)))) T).
Proof.
  intros premises T. induction T as [|B T IH]; intros F shape.
  - apply arguments_empty_iff.
    apply (context_suffix Σ (sg_ctx (entries P)) Γ).
    exact (Forall_inv (Forall_inv_tail premises)).
  - change (derivable Σ (j_args Γ (map (gen P) (rev (seq 0 (S (length T))))) (B :: T))).
    rewrite seq_S, rev_app_distr. cbn [rev app map Nat.add].
    apply arguments_ext_iff. split.
    + apply (IH (F ++ [B])). now rewrite <- app_assoc.
    + eapply derive; [apply r_tm|exact premises]. cbn [rule_tm].
      pose proof (sg_ctx_length (entries P)) as width.
      change (length (sg_ctx (entries P)) = sg_size P) in width.
      rewrite shape, length_app in width. cbn [length] in width.
      assert (in_range : (length T <? sg_size P) = true) by (apply Nat.ltb_lt; lia).
      rewrite in_range. replace (sg_size P - 1 - length T) with (length F) by lia.
      rewrite shape, app_nth2 by lia. now rewrite Nat.sub_diag.
Qed.

Theorem generator_rule_formation Σ Γ P i A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked row premises. cbn [rule_tm] in row.
  destruct (i <? sg_size P) eqn:valid; [|discriminate].
  injection row as <- <-.
  apply Nat.ltb_lt in valid.
  pose proof (sg_ctx_length (entries P)) as width.
  change (length (sg_ctx (entries P)) = sg_size P) in width.
  set (index := sg_size P - 1 - i).
  destruct (nth_error (sg_ctx (entries P)) index) as [B|] eqn:lookup.
  2: { apply nth_error_None in lookup. unfold index in lookup. lia. }
  rewrite (@nth_error_nth ty (sg_ctx (entries P)) index B star lookup).
  apply nth_error_split in lookup as (F & T & shape & at_index).
  rewrite shape, length_app in width. cbn [length] in width.
  replace i with (length T) by (unfold index in at_index; lia).
  apply (substitute_relative_type Σ Γ T _ B checked).
  - now apply (generator_arguments Σ Γ P premises T (F ++ [B]));
      rewrite <- app_assoc.
  - apply (TypedRenaming.context_head Σ (T ++ Γ) B).
    apply (context_suffix Σ F).
    pose proof (Forall_inv (Forall_inv_tail premises)) as formed.
    change (derivable Σ (j_ctx (sg_ctx (entries P) ++ Γ))) in formed.
    now rewrite shape, <- app_assoc in formed.
Qed.

Theorem generated_structure_typed Σ Γ d es :
  signature_over Σ Γ d es ->
  derivable Σ (j_args Γ (gens (Sg d es)) (sg_ctx es)).
Proof.
  intros signature. apply signature_over_iff in signature.
  unfold gens, sg_size. cbn [entries]. rewrite <- sg_ctx_length.
  exact (generator_arguments Σ Γ (Sg d es) signature (sg_ctx es) [] eq_refl).
Qed.
