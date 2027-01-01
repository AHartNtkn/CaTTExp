(* Assemble the checked comma components into the morphism telescope (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import FullStarCommaPoint FullStarDirectedSource FullStarTransportCommaMorphismTyping
  JudgmentPresentations LiftRenaming MorphismPrefixFormation MorphismPrefixFromComponents MorphismTelescopeFormation
  Presupposition RuleScope FibrationCommaFormation ScopeTraversal SignatureProjectionTyping SubstitutionJudgment TermFormation TransportSourceArrowPath TransportSourceCommaMorphism TypingScope.
Import ListNotations.

Theorem full_star_transport_comma_arguments_typed Σ Γ v s E X p S_ a b r W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) -> derivable Σ (j_tm Γ r (arrv v s S_ X b a)) ->
  let J := comma_sg v s E X p in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let rho := prefix_oriented v s W S_ X h b a r in
  let σ := full_star_comma_point v s E X p W bh ah rho in
  let τ := full_star_comma_point v s E X p S_ b a r in
  let m := transport_source_comma_morphism v s E X p S_ a b r W h in
  derivable Σ (j_args Γ m (mor_ctx J σ τ (one_mor Last (entries J) σ))).
Proof.
  intros checked E_type X_type S_type W_type p_type a_type b_type h_type r_type J ah bh rho σ τ m.
  destruct (fibration_comma_typed Σ Γ v s E X p checked E_type X_type p_type) as [object _].
  destruct (generated_object_signature_premises _ _ _ _ _ object) as [placed well_formed].
  pose proof (checked_registry_term_results Σ checked) as results.
  destruct (derivable_term_scope Σ results _ _ _ object) as [ambient [scope _]].
  change (scoped_sg (length Γ) J) in scope.
  pose proof (Forall_inv well_formed) as context.
  pose proof (derivable_context_scope Σ results _ context) as context_scope.
  apply scoped_ctx_app in context_scope as [entries_scope _].
  rewrite Nat.add_0_r in entries_scope.
  assert (shape : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  assert (width : total entry_size (entries J) = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mor_width : total mor_size (entries J) = 4) by (unfold J; destruct v, s; reflexivity).
  assert (m_width : length m = 4).
  { unfold m, transport_source_comma_morphism, transport_source_arrow_path. reflexivity. }
  destruct (first_or_last_entries _ placed) as [bz entries_placed].
  rewrite <- shape at 1.
  change (derivable Σ (j_args Γ m (morphism_prefix (Sg Last (entries J)) σ τ
    (one_mor Last (entries J) σ) (total mor_size (entries J))))).
  rewrite mor_width.
  apply (morphism_prefix_arguments_from_components Σ Γ 4 Last (entries J) σ τ
    (one_mor Last (entries J) σ) m (m := mode_of J) (bz := bz));
    try assumption; try reflexivity.
  - exact (term_context _ _ _ _ E_type).
  - intros i index.
    destruct (full_star_transport_comma_morphism_checked Σ Γ v s E X p S_ a b r W h checked
      E_type X_type S_type W_type p_type a_type b_type h_type r_type) as [components _].
    cbv zeta in components. fold J ah bh rho σ τ m in components.
    rewrite Forall_map in components.
    replace (4 - S i) with (3 - i) by lia.
    apply (Logic.proj1 (Forall_forall _ _) components i). change (In i (seq 0 4)).
    apply in_seq. lia.
Qed.
