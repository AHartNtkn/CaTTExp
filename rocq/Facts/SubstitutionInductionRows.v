(* The structural and local term rows of the Thm 3 induction. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowRuleSubstitution FiniteSubstitution
  InverseResidualSubstitution LocalTypingActions Presupposition RenamingInduction
  SubstitutionInduction SubstitutionJudgment TypingScope.
Import ListNotations.

Local Lemma substitute_context_empty Σ : substitution_preserves_at Σ (j_ctx []).
Proof.
  intros Γ Δ F f shape typed. symmetry in shape. apply app_eq_nil in shape as [-> _].
  exact (Logic.proj1 (Logic.proj2 typed)).
Qed.

Local Lemma substitute_context_extend Σ Ω A :
  substitution_preserves_at Σ (j_ty Ω A) -> substitution_preserves_at Σ (j_ctx (A :: Ω)).
Proof.
  intros IH Γ Δ [|B F] f shape typed.
  - exact (Logic.proj1 (Logic.proj2 typed)).
  - injection shape as <- tail. eapply derive; [apply r_ext|].
    constructor; [exact (IH Γ Δ F f tail typed)|constructor].
Qed.

Local Lemma substitute_star_at Σ Ω :
  substitution_preserves_at Σ (j_ctx Ω) -> substitution_preserves_at Σ (j_ty Ω star).
Proof.
  intros IH Γ Δ F f shape typed.
  eapply derive; [apply r_star|]. constructor; [exact (IH Γ Δ F f shape typed)|constructor].
Qed.

Local Lemma substitute_maps_at Σ Ω Xs Z :
  substitution_preserves_at Σ (j_ctx Ω) ->
  Forall (substitution_preserves_at Σ) (map (fun X => j_tm Ω X star) (Z :: Xs)) ->
  substitution_preserves_at Σ (j_ty Ω (maps Xs Z)).
Proof.
  intros context parts Γ Δ F f shape typed.
  eapply derive; [apply r_maps|]. constructor; [exact (context Γ Δ F f shape typed)|].
  change (Forall (derivable Σ)
    (map (fun X => j_tm (sub_ctx f F ++ Δ) X star) (sub_args (up_sub (length F) f) (Z :: Xs)))).
  unfold sub_args. rewrite map_map, Forall_map. rewrite Forall_map in parts.
  eapply Forall_impl; [|exact parts].
  intros X IH. exact (IH Γ Δ F f shape typed).
Qed.

Local Lemma substitute_cell_at Σ Ω k g A t u :
  substitution_preserves_at Σ (j_ty Ω A) ->
  substitution_preserves_at Σ (j_tm Ω t A) ->
  substitution_preserves_at Σ (j_tm Ω u A) ->
  derivable Σ (j_side (s_gap k g A)) ->
  substitution_preserves_at Σ (j_ty Ω (cell k g A t u)).
Proof.
  intros type first second gap Γ Δ F f shape typed.
  eapply substitute_cell_row.
  - exact (type Γ Δ F f shape typed).
  - exact (first Γ Δ F f shape typed).
  - exact (second Γ Δ F f shape typed).
  - exact (derivable_side_holds _ _ gap).
Qed.

Local Lemma substitute_args_empty_at Σ Ω :
  substitution_preserves_at Σ (j_ctx Ω) -> substitution_preserves_at Σ (j_args Ω [] []).
Proof.
  intros IH Γ Δ F f shape typed. apply arguments_empty_iff.
  exact (IH Γ Δ F f shape typed).
Qed.

Local Lemma substitute_args_extend_at Σ Ω s T t A :
  derivable Σ (j_args Ω s T) ->
  substitution_preserves_at Σ (j_args Ω s T) ->
  substitution_preserves_at Σ (j_tm Ω t (A[^ s])) ->
  substitution_preserves_at Σ (j_args Ω (t :: s) (A :: T)).
Proof.
  intros args tail head Γ Δ F f shape typed. apply substitute_arguments_extend_row.
  - exact (arguments_length _ _ _ _ args).
  - exact (tail Γ Δ F f shape typed).
  - exact (head Γ Δ F f shape typed).
Qed.

Local Lemma substitute_substitution_at Σ Ω s T :
  definitions_ok Σ -> derivable Σ (j_ctx T) ->
  substitution_preserves_at Σ (j_args Ω s T) -> substitution_preserves_at Σ (j_sub Ω s T).
Proof.
  intros checked target IH Γ Δ F f shape typed. apply substitution_iff.
  split; [exact target|]. pose proof (IH Γ Δ F f shape typed) as image.
  change (derivable Σ (j_args (sub_ctx f F ++ Δ) (sub_args (up_sub (length F) f) s)
    (sub_ctx (up_sub (length F) f) T))) in image.
  now rewrite (substitute_closed_context (up_sub (length F) f) T
    (checked_context_scope Σ checked T target)) in image.
Qed.

Local Lemma substitute_var_at Σ Ω i A ps :
  typed_term_weakening Σ -> rule_tm Σ Ω (var i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (var i) A).
Proof.
  intros weaken table premises IH Γ Δ F f shape typed.
  assert (row_context : ps = [j_ctx Ω]).
  { cbn [rule_tm] in table. destruct (nth_error Ω i); now inversion table. }
  apply (substitute_variable_row Σ Ω (sub_ctx f F ++ Δ) (up_sub (length F) f) i A ps); [|exact table].
  rewrite row_context in premises, IH. subst Ω.
  apply typed_substitution_action_prefix_with; [exact weaken|exact typed| |].
  - exact (Forall_inv premises).
  - exact (Forall_inv IH Γ Δ F f eq_refl typed).
Qed.

Local Lemma substitute_coherence_at Σ Ω T A s B ps :
  definitions_ok Σ -> rule_tm Σ Ω (coh T A s) = Some (ps, B) ->
  Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (coh T A s) B).
Proof.
  intros checked [= <- <-] premises IH Γ Δ F f shape typed.
  apply substitute_coherence_row.
  - exact checked.
  - exact (Forall_inv premises).
  - exact (Forall_inv (Forall_inv_tail premises)).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) Γ Δ F f shape typed).
Qed.

Local Lemma substitute_operation_at Σ Ω h s B ps :
  definitions_ok Σ -> rule_tm Σ Ω (op h s) = Some (ps, B) ->
  Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (op h s) B).
Proof.
  intros checked table IH Γ Δ F f shape typed.
  cbn [rule_tm] in table. destruct (symbol Σ h) as [[T A]|] eqn:lookup; [|discriminate].
  injection table as <- <-.
  eapply substitute_operation_row; [exact checked|exact lookup|].
  exact (Forall_inv IH Γ Δ F f shape typed).
Qed.

Local Lemma substitute_inverse_at Σ Ω b g A x y t s s' l r B ps :
  rule_tm Σ Ω (inv b g A x y t s s' l r) = Some (ps, B) ->
  Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (inv b g A x y t s s' l r) B).
Proof.
  intros table IH. eapply substitute_local_term_row; [exact table| |exact IH|].
  - exact (inverse_premises_local Σ Ω b g A x y t s s' l r B ps table).
  - intros target f. apply inverse_row_substitution.
Qed.

Local Lemma substitute_residual_at Σ Ω left A C Ws t i B ps :
  rule_tm Σ Ω (res left A C Ws t i) = Some (ps, B) ->
  Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (res left A C Ws t i) B).
Proof.
  intros table IH. eapply substitute_local_term_row; [exact table| |exact IH|].
  - exact (residual_premises_local Σ Ω left A C Ws t i B ps table).
  - intros target f. apply residual_row_substitution.
Qed.

Local Lemma substitute_arrow_at Σ Ω Xs Ys A bs p q r i B ps :
  rule_tm Σ Ω (arr Xs Ys A bs p q r i) = Some (ps, B) ->
  Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (arr Xs Ys A bs p q r i) B).
Proof.
  intros table IH. eapply substitute_local_term_row; [exact table| |exact IH|].
  - exact (arrow_premises_local Σ Ω Xs Ys A bs p q r i B ps table).
  - intros target f. apply arrow_row_substitution.
Qed.

Definition term_substitution_step Σ Ω t : Prop :=
  forall A ps, rule_tm Σ Ω t = Some (ps, A) ->
    Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
    substitution_preserves_at Σ (j_tm Ω t A).

Record remaining_substitution_steps Σ : Prop := {
  substitute_contraction_step : forall Ω E C p e, term_substitution_step Σ Ω (con E C p e);
  substitute_contraction_beta_step : forall Ω E C p, term_substitution_step Σ Ω (conb E C p);
  substitute_generator_step : forall Ω P i, term_substitution_step Σ Ω (gen P i);
  substitute_lift_step : forall Ω P s i, term_substitution_step Σ Ω (lft P s i);
  substitute_natural_step : forall Ω P C D, displayed_natural P C D ->
    Forall (derivable Σ) (natural_data_ok Ω D) ->
    Forall (substitution_preserves_at Σ) (natural_data_ok Ω D) ->
    substitution_preserves_at Σ (j_natural Ω P C D)
}.

Theorem derivable_substitution_induction_with Σ :
  typed_term_weakening Σ -> definitions_ok Σ -> remaining_substitution_steps Σ ->
  forall J, derivable Σ J -> substitution_preserves_at Σ J.
Proof.
  intros weaken checked remaining. apply derivable_induction.
  intros J ps row premises IH.
  destruct row as [|Ω A|Ω|Ω Xs Z|Ω k g A t u|Ω|Ω s T t A|Ω s T|Ω t A ps table|guard holds|Ω P C D naturality].
  - apply substitute_context_empty.
  - exact (substitute_context_extend Σ Ω A (Forall_inv IH)).
  - exact (substitute_star_at Σ Ω (Forall_inv IH)).
  - exact (substitute_maps_at Σ Ω Xs Z (Forall_inv IH) (Forall_inv_tail IH)).
  - exact (substitute_cell_at Σ Ω k g A t u (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))
      (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)))
      (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail IH))))).
  - exact (substitute_args_empty_at Σ Ω (Forall_inv IH)).
  - exact (substitute_args_extend_at Σ Ω s T t A (Forall_inv premises)
      (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))).
  - exact (substitute_substitution_at Σ Ω s T checked (Forall_inv premises) (Forall_inv (Forall_inv_tail IH))).
  - apply rule_tm_iff in table.
    destruct t as [i|T B s|h s|E C p s|E C p|b g B x y t s s' l r|P i|P s i
                  |Xs Ys B bs p q r i|left B C Ws t i].
    + exact (substitute_var_at Σ Ω i A ps weaken table premises IH).
    + exact (substitute_coherence_at Σ Ω T B s A ps checked table premises IH).
    + exact (substitute_operation_at Σ Ω h s A ps checked table IH).
    + exact (substitute_contraction_step Σ remaining Ω E C p s A ps table premises IH).
    + exact (substitute_contraction_beta_step Σ remaining Ω E C p A ps table premises IH).
    + exact (substitute_inverse_at Σ Ω b g B x y t s s' l r A ps table IH).
    + exact (substitute_generator_step Σ remaining Ω P i A ps table premises IH).
    + exact (substitute_lift_step Σ remaining Ω P s i A ps table premises IH).
    + exact (substitute_arrow_at Σ Ω Xs Ys B bs p q r i A ps table IH).
    + exact (substitute_residual_at Σ Ω left B C Ws t i A ps table IH).
  - eapply derive; [apply r_side, holds|constructor].
  - exact (substitute_natural_step Σ remaining Ω P C D naturality premises IH).
Qed.
