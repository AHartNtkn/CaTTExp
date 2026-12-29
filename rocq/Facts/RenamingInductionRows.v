(* The structural and term rows discharged in the ambient-renaming induction. *)
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import ArrowRuleSubstitution InverseResidualSubstitution
  LocalTypingActions Presupposition RenamingContractions RenamingInduction SubstitutionJudgment
  TypedRenaming TypingScope.

Local Lemma rename_context_empty Σ : renaming_preserves_at Σ (j_ctx []).
Proof.
  intros Γ Δ E ρ shape typed. symmetry in shape. apply app_eq_nil in shape as [-> _].
  exact (typed_renaming_target _ _ _ _ typed).
Qed.

Local Lemma rename_context_extend Σ Ω A :
  renaming_preserves_at Σ (j_ty Ω A) -> renaming_preserves_at Σ (j_ctx (A :: Ω)).
Proof.
  intros IH Γ Δ [|B E] ρ shape typed.
  - exact (typed_renaming_target _ _ _ _ typed).
  - injection shape as <- tail. rewrite ren_prefix_cons.
    eapply derive; [apply r_ext |].
    constructor; [exact (IH Γ Δ E ρ tail typed) | constructor].
Qed.

Local Lemma rename_star_at Σ Ω :
  renaming_preserves_at Σ (j_ctx Ω) -> renaming_preserves_at Σ (j_ty Ω star).
Proof.
  intros IH Γ Δ E ρ shape typed.
  eapply derive; [apply r_star |].
  constructor; [exact (IH Γ Δ E ρ shape typed) | constructor].
Qed.

Local Lemma rename_maps_at Σ Ω Xs Z :
  renaming_preserves_at Σ (j_ctx Ω) ->
  Forall (renaming_preserves_at Σ) (map (fun X => j_tm Ω X star) (Z :: Xs)) ->
  renaming_preserves_at Σ (j_ty Ω (maps Xs Z)).
Proof.
  intros ctx parts Γ Δ E ρ shape typed.
  eapply derive; [apply r_maps |]. constructor; [exact (ctx Γ Δ E ρ shape typed) |].
  change (Forall (derivable Σ)
    (map (fun X => j_tm (ren_prefix ρ E ++ Δ) X star) (map (ren (up_ren (length E) ρ)) (Z :: Xs)))).
  rewrite map_map, Forall_map. rewrite Forall_map in parts.
  eapply Forall_impl; [|exact parts].
  intros X IH. exact (IH Γ Δ E ρ shape typed).
Qed.

Local Lemma rename_cell_at Σ Ω k g A t u :
  renaming_preserves_at Σ (j_ty Ω A) ->
  renaming_preserves_at Σ (j_tm Ω t A) ->
  renaming_preserves_at Σ (j_tm Ω u A) ->
  derivable Σ (j_side (s_gap k g A)) ->
  renaming_preserves_at Σ (j_ty Ω (cell k g A t u)).
Proof.
  intros type first second gap Γ Δ E ρ shape typed.
  eapply rename_cell_row.
  - exact (type Γ Δ E ρ shape typed).
  - exact (first Γ Δ E ρ shape typed).
  - exact (second Γ Δ E ρ shape typed).
  - now apply (derivable_side_holds Σ).
Qed.

Local Lemma rename_arguments_empty_at Σ Ω :
  renaming_preserves_at Σ (j_ctx Ω) -> renaming_preserves_at Σ (j_args Ω [] []).
Proof.
  intros IH Γ Δ E ρ shape typed. apply arguments_empty_iff.
  exact (IH Γ Δ E ρ shape typed).
Qed.

Local Lemma rename_arguments_extend_at Σ Ω s T t A :
  derivable Σ (j_args Ω s T) ->
  renaming_preserves_at Σ (j_args Ω s T) ->
  renaming_preserves_at Σ (j_tm Ω t (A[^ s])) ->
  renaming_preserves_at Σ (j_args Ω (t :: s) (A :: T)).
Proof.
  intros args tail head Γ Δ E ρ shape typed.
  apply rename_arguments_extend_row.
  - now apply arguments_length in args.
  - exact (tail Γ Δ E ρ shape typed).
  - exact (head Γ Δ E ρ shape typed).
Qed.

Local Lemma rename_substitution_at Σ Ω s T : definitions_ok Σ ->
  derivable Σ (j_ctx T) -> renaming_preserves_at Σ (j_args Ω s T) ->
  renaming_preserves_at Σ (j_sub Ω s T).
Proof.
  intros checked closed IH Γ Δ E ρ shape typed.
  apply rename_substitution_row.
  - exact (checked_context_scope Σ checked T closed).
  - exact closed.
  - exact (IH Γ Δ E ρ shape typed).
Qed.

Local Lemma rename_var_at Σ Ω i A ps :
  rule_tm Σ Ω (var i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (var i) A).
Proof.
  intros table premises IH Γ Δ E ρ shape typed.
  assert (row_context : ps = [j_ctx Ω]).
  { cbn [rule_tm] in table. destruct (nth_error Ω i); now inversion table. }
  apply (rename_variable_row Σ Ω _ _ i A ps); [|exact table].
  rewrite row_context in premises, IH. subst Ω.
  apply typed_renaming_prefix.
  - exact typed.
  - exact (Forall_inv premises).
  - exact (Forall_inv IH Γ Δ E ρ eq_refl typed).
Qed.

Local Lemma rename_coherence_at Σ Ω T A s B ps :
  definitions_ok Σ -> rule_tm Σ Ω (coh T A s) = Some (ps, B) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (coh T A s) B).
Proof.
  intros checked [= <- <-] premises IH Γ Δ E ρ shape typed.
  apply rename_coherence_row.
  - exact checked.
  - exact (Forall_inv premises).
  - exact (Forall_inv (Forall_inv_tail premises)).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) Γ Δ E ρ shape typed).
Qed.

Local Lemma rename_operation_at Σ Ω h s B ps :
  definitions_ok Σ -> rule_tm Σ Ω (op h s) = Some (ps, B) ->
  Forall (renaming_preserves_at Σ) ps -> renaming_preserves_at Σ (j_tm Ω (op h s) B).
Proof.
  intros checked table IH Γ Δ E ρ shape typed.
  cbn [rule_tm] in table. destruct (symbol Σ h) as [[T A]|] eqn:lookup; [|discriminate].
  injection table as <- <-.
  eapply rename_operation_row; [exact checked | exact lookup |].
  exact (Forall_inv IH Γ Δ E ρ shape typed).
Qed.

Local Lemma rename_inverse_at Σ Ω b g A x y t s s' l r B ps :
  rule_tm Σ Ω (inv b g A x y t s s' l r) = Some (ps, B) ->
  Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (inv b g A x y t s s' l r) B).
Proof.
  intros table IH. eapply rename_local_term_row; [exact table| |exact IH|].
  - exact (inverse_premises_local Σ Ω b g A x y t s s' l r B ps table).
  - intros target f. apply inverse_row_substitution.
Qed.

Local Lemma rename_residual_at Σ Ω left A C Ws t i B ps :
  rule_tm Σ Ω (res left A C Ws t i) = Some (ps, B) ->
  Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (res left A C Ws t i) B).
Proof.
  intros table IH. eapply rename_local_term_row; [exact table| |exact IH|].
  - exact (residual_premises_local Σ Ω left A C Ws t i B ps table).
  - intros target f. apply residual_row_substitution.
Qed.

Local Lemma rename_arrow_at Σ Ω Xs Ys A bs p q r i B ps :
  rule_tm Σ Ω (arr Xs Ys A bs p q r i) = Some (ps, B) ->
  Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (arr Xs Ys A bs p q r i) B).
Proof.
  intros table IH. eapply rename_local_term_row; [exact table| |exact IH|].
  - exact (arrow_premises_local Σ Ω Xs Ys A bs p q r i B ps table).
  - intros target f. apply arrow_row_substitution.
Qed.

Definition term_renaming_step Σ Ω t : Prop :=
  forall A ps, rule_tm Σ Ω t = Some (ps, A) ->
    Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
    renaming_preserves_at Σ (j_tm Ω t A).

(* These are the remaining typing rows of the induction, including naturality
   only with its morphism variables protected as in [renaming_preserves_at]. *)
Record remaining_renaming_steps Σ : Prop := {
  rename_lift_contraction_step :
    forall Ω P s C p e, term_renaming_step Σ Ω (con (eLift P s) C p e);
  rename_morphism_contraction_step :
    forall Ω P s C p e, term_renaming_step Σ Ω (con (eMor P s) C p e);
  rename_family_contraction_step :
    forall Ω P s sources d F G C p e, term_renaming_step Σ Ω (con (family_motive P s sources d F G) C p e);
  rename_lift_beta_step :
    forall Ω P s C p, term_renaming_step Σ Ω (conb (eLift P s) C p);
  rename_morphism_beta_step :
    forall Ω P s C p, term_renaming_step Σ Ω (conb (eMor P s) C p);
  rename_family_beta_step :
    forall Ω P s sources d F G C p, term_renaming_step Σ Ω (conb (family_motive P s sources d F G) C p);
  rename_gen_step : forall Ω P i, term_renaming_step Σ Ω (gen P i);
  rename_lift_step : forall Ω P s i, term_renaming_step Σ Ω (lft P s i);
  rename_natural_step : forall Ω P C D, displayed_natural P C D ->
    Forall (derivable Σ) (natural_data_ok Ω D) ->
    Forall (renaming_preserves_at Σ) (natural_data_ok Ω D) ->
    renaming_preserves_at Σ (j_natural Ω P C D)
}.

Theorem derivable_renaming_induction Σ : definitions_ok Σ -> remaining_renaming_steps Σ ->
  forall J, derivable Σ J -> renaming_preserves_at Σ J.
Proof.
  intros checked remaining. apply derivable_induction.
  intros J ps row premises IH.
  destruct row as [|Ω A|Ω|Ω Xs Z|Ω k g A t u|Ω|Ω s T t A|Ω s T|Ω t A ps table|guard holds|Ω P C D naturality].
  - apply rename_context_empty.
  - exact (rename_context_extend Σ Ω A (Forall_inv IH)).
  - exact (rename_star_at Σ Ω (Forall_inv IH)).
  - exact (rename_maps_at Σ Ω Xs Z (Forall_inv IH) (Forall_inv_tail IH)).
  - exact (rename_cell_at Σ Ω k g A t u (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))
      (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)))
      (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail IH))))).
  - exact (rename_arguments_empty_at Σ Ω (Forall_inv IH)).
  - exact (rename_arguments_extend_at Σ Ω s T t A (Forall_inv premises)
      (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))).
  - exact (rename_substitution_at Σ Ω s T checked (Forall_inv premises) (Forall_inv (Forall_inv_tail IH))).
  - apply rule_tm_iff in table.
    destruct t as [i|T B s|h s|E C p s|E C p|b g B x y t s s' l r|P i|P s i
                  |Xs Ys B bs p q r i|left B C Ws t i].
    + exact (rename_var_at Σ Ω i A ps table premises IH).
    + exact (rename_coherence_at Σ Ω T B s A ps checked table premises IH).
    + exact (rename_operation_at Σ Ω h s A ps checked table IH).
    + destruct E as [[left g B u|P args|P args|Xs Ys B bs x y z|left B Z Ws t]|P args sources d F G].
      * eapply rename_local_con_at; [apply equality_local_contraction_renaming|exact table|exact premises|exact IH].
      * exact (rename_lift_contraction_step Σ remaining Ω P args C p s A ps table premises IH).
      * exact (rename_morphism_contraction_step Σ remaining Ω P args C p s A ps table premises IH).
      * eapply rename_local_con_at; [apply arrow_local_contraction_renaming|exact table|exact premises|exact IH].
      * eapply rename_local_con_at; [apply residual_local_contraction_renaming|exact table|exact premises|exact IH].
      * exact (rename_family_contraction_step Σ remaining Ω P args sources d F G C p s A ps table premises IH).
    + destruct E as [[left g B u|P args|P args|Xs Ys B bs x y z|left B Z Ws t]|P args sources d F G].
      * eapply rename_local_conb_at; [apply equality_local_contraction_renaming|exact table|exact premises|exact IH].
      * exact (rename_lift_beta_step Σ remaining Ω P args C p A ps table premises IH).
      * exact (rename_morphism_beta_step Σ remaining Ω P args C p A ps table premises IH).
      * eapply rename_local_conb_at; [apply arrow_local_contraction_renaming|exact table|exact premises|exact IH].
      * eapply rename_local_conb_at; [apply residual_local_contraction_renaming|exact table|exact premises|exact IH].
      * exact (rename_family_beta_step Σ remaining Ω P args sources d F G C p A ps table premises IH).
    + exact (rename_inverse_at Σ Ω b g B x y t s s' l r A ps table IH).
    + exact (rename_gen_step Σ remaining Ω P i A ps table premises IH).
    + exact (rename_lift_step Σ remaining Ω P s i A ps table premises IH).
    + exact (rename_arrow_at Σ Ω Xs Ys B bs p q r i A ps table IH).
    + exact (rename_residual_at Σ Ω left B C Ws t i A ps table IH).
  - eapply derive; [apply r_side, holds | constructor].
  - exact (rename_natural_step Σ remaining Ω P C D naturality premises IH).
Qed.
