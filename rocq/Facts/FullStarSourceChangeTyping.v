(* The source pullback comparison used by transport over ⋆ (Def 19, §8). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution Def19FamilyBoundaryActions
  InverseResidualSubstitution PasteSubstitution Presupposition PullConeSubstitution RunSound SourceSubstitution
  SubstitutionJudgment TermFormation TransportSourcePullback.

Local Definition parameters := [maps [var 0] (var 4); star; maps [var 2] (var 1);
  maps [var 2] (var 0); star; star; star].

Local Definition source_judgments Γ E S_ X p a W h :=
  let P := gen (pull_sg E S_ X p a) in
  let Q := gen (pull_sg E W X p (thenm W S_ X h a)) in
  let k := pullback_source_map E S_ X p a W h in
  [j_tm Γ k (mapT (Q 0) (P 0));
   j_tm Γ (pullback_source_total_comparison E S_ X p a W h) (eqm (Q 0) E
     (thenm (Q 0) (P 0) E k (P 1)) (Q 1));
   j_tm Γ (pullback_source_base_comparison E S_ X p a W h) (eqm (Q 0) S_
     (thenm (Q 0) (P 0) S_ k (P 2)) (thenm (Q 0) W S_ (Q 2) h))].

Local Lemma template_typed Σ :
  Forall (derivable Σ)
    (source_judgments parameters (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  repeat constructor.
  all: change Σ with ([] ++ Σ); apply derivable_registry_extension.
  all: apply (run_sound [] 40 [] _ empty).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Local Lemma total_comparison_substitution f E S_ X p a W h :
  sub f (pullback_source_total_comparison E S_ X p a W h) =
  pullback_source_total_comparison (sub f E) (sub f S_) (sub f X)
    (sub f p) (sub f a) (sub f W) (sub f h).
Proof.
  unfold pullback_source_total_comparison.
  rewrite pull_cone_beta_substitution, filler_source_args_substitution; [reflexivity|reflexivity|lia].
Qed.

Theorem full_star_source_change_typed Σ Γ E S_ X p a W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) ->
  Forall (derivable Σ) (source_judgments Γ E S_ X p a W h).
Proof.
  intros checked E_type S_type X_type W_type p_type a_type h_type.
  pose proof (template_typed Σ) as template.
  cbn [source_judgments] in template |- *.
  set (f := at_ [h; W; a; p; X; S_; E]).
  assert (arguments : derivable Σ (j_sub Γ [h; W; a; p; X; S_; E] parameters)).
  { apply substitution_iff. split.
    - apply Forall_inv in template. exact (term_context _ _ _ _ template).
    - unfold parameters. repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ E_type). }
  apply Forall_cons_iff in template as [map_type template].
  apply Forall_cons_iff in template as [total_type template].
  apply Forall_cons_iff in template as [base_type _].
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ arguments map_type) as map_instance.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ arguments total_type) as total_instance.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ arguments base_type) as base_instance.
  fold f in map_instance, total_instance, base_instance.
  unfold eqm, mapT in map_instance, total_instance, base_instance.
  rewrite !filler_source_map_substitution in map_instance.
  rewrite total_comparison_substitution, subst_eqT, !subst_thenm, !filler_source_map_substitution in total_instance.
  rewrite filler_source_base_substitution, subst_eqT, !subst_thenm, !filler_source_map_substitution in base_instance.
  all: rewrite InverseResidualSubstitution.subst_maps in map_instance, total_instance, base_instance.
  all: cbn [sub_args map] in map_instance, total_instance, base_instance.
  all: rewrite !subst_pull_part, ?subst_thenm in map_instance, total_instance, base_instance.
  repeat constructor; assumption.
Qed.
