(* Dependency closure for the structural and application rules. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionRank
  ContractionTypedSupport ContractionNameSupport Presupposition RuleResultScope SubstitutionJudgment SymbolScope TypingScope.

Definition other_term_support_rows Σ :=
  forall Γ t A ps,
    (match t with var _ | coh _ _ _ | op _ _ => False | _ => True end) ->
    rule_tm Σ Γ t = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    Forall derivation_support ps ->
    typed_term_support Γ t A.

Local Definition context_suffix_support J :=
  forall Δ Γ, In (Δ ++ Γ) (judgment_contexts J) -> typed_context_support Γ.

Local Lemma premise_context_suffix_support ps J :
  Forall context_suffix_support ps -> In J ps -> context_suffix_support J.
Proof. rewrite Forall_forall. auto. Qed.

Local Lemma rule_context_suffix_support Σ J ps :
  definitions_ok Σ -> rule Σ J ps -> Forall (derivable Σ) ps ->
  Forall derivation_support ps -> Forall context_suffix_support ps ->
  context_suffix_support J.
Proof.
  intros checked R premises support suffixes.
  destruct R as [|Γ A|Γ|Γ Xs Z|Γ k g A t u|Γ|Γ s Δ t A|Γ s Δ|Γ t A ps computed|s H|Γ P C fs H];
    intros prefix tail member; cbn [judgment_contexts] in member; try contradiction.
  - destruct member as [empty|[]]. symmetry in empty. apply app_eq_nil in empty as [_ ->].
    intros x invalid. cbn [length] in invalid. lia.
  - destruct member as [eq|[]]. destruct prefix as [|B prefix].
    + cbn in eq. subst tail.
      destruct (checked_type_scope Σ checked Γ A (Forall_inv premises)) as [scope annotation].
      apply typed_context_support_cons; [exact scope| |exact annotation|exact (Forall_inv support)].
      exact (Forall_inv suffixes [] Γ (or_introl eq_refl)).
    + injection eq as _ reshape.
      apply (premise_context_suffix_support _ (j_ty Γ A) suffixes) with (Δ := prefix);
        [now left|now left].
  - apply (premise_context_suffix_support _ (j_ctx Γ) suffixes) with (Δ := prefix); [now left|exact member].
  - apply (premise_context_suffix_support _ (j_ctx Γ) suffixes) with (Δ := prefix); [now left|exact member].
  - apply (premise_context_suffix_support _ (j_ty Γ A) suffixes) with (Δ := prefix); [now left|exact member].
  - apply (premise_context_suffix_support _ (j_ctx Γ) suffixes) with (Δ := prefix); [now left|exact member].
  - apply (premise_context_suffix_support _ (j_args Γ s Δ) suffixes) with (Δ := prefix); [now left|exact member].
  - destruct member as [source|[target|[]]].
    + apply (premise_context_suffix_support _ (j_args Γ s Δ) suffixes) with (Δ := prefix);
        [right; now left|now left].
    + apply (premise_context_suffix_support _ (j_ctx Δ) suffixes) with (Δ := prefix); now left.
  - destruct member as [eq|[]].
    destruct (Presupposition.term_rule_context Σ Γ t A ps computed) as (Δ & premise & listed & context).
    apply (premise_context_suffix_support _ premise suffixes listed) with (Δ := Δ ++ prefix).
    now rewrite <- app_assoc, <- eq.
Qed.

Local Lemma scoped_symbol_type Σ h T A :
  definitions_ok Σ -> symbol Σ h = Some (T, A) -> scoped_ty (length T) A.
Proof.
  intros checked found. unfold symbol in found.
  destruct (h <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive. injection found as stored.
    pose proof (kernel_symbols_scoped h primitive) as scope. now rewrite stored in scope.
  - destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:lookup; [|discriminate].
    injection found as <- <-.
    pose proof (definitions_ok_scoped_registry scoped_registry_term_results Σ checked) as scope.
    unfold scoped_opaque_registry in scope. rewrite Forall_forall in scope.
    apply scope. now apply nth_error_In in lookup.
Qed.

Local Lemma term_row_support Σ Γ t A ps :
  definitions_ok Σ ->
  other_term_support_rows Σ ->
  rule_tm Σ Γ t = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ t A.
Proof.
  intros checked others row premises IH.
  destruct t as [x|T B s|h s| | | | | | | ]; try (eapply others; [exact I|exact row|exact premises|exact IH]).
  - cbn [rule_tm] in row. destruct (nth_error Γ x) as [B|] eqn:found; [|discriminate].
    injection row as <- <-.
    replace (wk_ty (S x) B) with (tyat Γ x) by (unfold tyat; now rewrite found).
    apply typed_variable_support. exact (Forall_inv IH).
  - injection row as <- <-.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))) as σ.
    destruct (checked_substitution_scope Σ checked Γ s T σ) as (_ & closed_T & _).
    apply (full_application_support Γ T s B (coh T B s)).
    + exact closed_T.
    + exact (substitution_length Σ Γ s T σ).
    + exact (Logic.proj2 (checked_type_scope Σ checked T B (Forall_inv premises))).
    + exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))).
    + apply coherence_names.
  - cbn [rule_tm] in row. destruct (symbol Σ h) as [[T B]|] eqn:lookup; [|discriminate].
    injection row as <- <-. pose proof (Forall_inv premises) as σ.
    destruct (checked_substitution_scope Σ checked Γ s T σ) as (_ & closed_T & _).
    apply (full_application_support Γ T s B (op h s)).
    + exact closed_T.
    + exact (substitution_length Σ Γ s T σ).
    + exact (scoped_symbol_type Σ h T B checked lookup).
    + exact (Forall_inv IH).
    + apply operation_names.
Qed.

Theorem typed_derivation_support_from_other_rows Σ :
  definitions_ok Σ -> other_term_support_rows Σ ->
  forall J, derivable Σ J -> derivation_support J.
Proof.
  intros checked others J derived.
  refine (Logic.proj1 (derivable_induction Σ
    (fun J => derivation_support J /\ context_suffix_support J) _ J derived)).
  intros K ps row premises IH.
  assert (supports : Forall derivation_support ps).
  { eapply Forall_impl; [|exact IH]. intros J' support_J'. exact (Logic.proj1 support_J'). }
  assert (suffixes : Forall context_suffix_support ps).
  { eapply Forall_impl; [|exact IH]. intros J' support_J'. exact (Logic.proj2 support_J'). }
  pose proof (rule_context_suffix_support Σ K ps checked row premises supports suffixes) as ctx.
  split; [|exact ctx].
  destruct row as [|Γ A|Γ|Γ Xs Z|Γ k g A t u|Γ|Γ s Δ t A|Γ s Δ|Γ t A ps computed|s H|Γ P C fs H];
    cbn [derivation_support]; try exact I.
  - exact (ctx [] [] (or_introl eq_refl)).
  - exact (ctx [] (A :: Γ) (or_introl eq_refl)).
  - intros x used. exfalso. unfold ty_names in used. apply filter_In in used as [_ checked_name].
    discriminate.
  - apply typed_maps_support. pose proof (Forall_inv_tail supports) as types.
    now rewrite Forall_map in types.
  - apply typed_cell_support.
    + exact (Forall_inv (Forall_inv_tail supports)).
    + exact (Forall_inv (Forall_inv_tail (Forall_inv_tail supports))).
  - intros scope W closed _. cbn [argument_names flat_map]. now rewrite app_nil_r.
  - apply typed_argument_support_cons.
    + exact (arguments_length Σ Γ s Δ (Forall_inv premises)).
    + exact (Forall_inv supports).
    + exact (Forall_inv (Forall_inv_tail supports)).
  - exact (Forall_inv (Forall_inv_tail supports)).
  - exact (term_row_support Σ Γ t A ps checked others computed premises supports).
Qed.

Corollary typed_original_endpoint_closure_from_other_rows Σ D :
  definitions_ok Σ ->
  other_term_support_rows Σ ->
  derivable Σ (j_ctx D) ->
  original_endpoint_closure D.
Proof.
  intros checked others formed.
  apply (original_endpoints_closed_from_typed_support Σ D checked formed).
  intros Γ B u _ typed.
  exact (typed_derivation_support_from_other_rows Σ checked others (j_tm Γ u B) typed).
Qed.
