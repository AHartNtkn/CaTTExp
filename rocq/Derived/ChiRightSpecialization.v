(* Instantiate a comparison in the right cone at its generic elements. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution OrdinaryMorphismFormation PasteSubstitution
  Presupposition RecordedSignatureSyntax RunSound SignaturePlacedContextSubstitution SubstitutionJudgment
  TermFormation.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiRightLiftChanges.
Import ListNotations.
Local Abbreviation v := var.
Definition right_parameters := [mapT (v 0) (v 3); star; mapT (v 1) (v 0); star; star].
Definition right_template_signature sign side := identity_chi_right sign side (v 4) (v 3) (v 2) (v 1) (v 0).
Definition right_body_context sign side := sg_ctx (entries (right_template_signature sign side)) ++ right_parameters.

Lemma right_body_context_typed sign side : derivable [] (j_ctx (right_body_context sign side)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 65 [] _ empty). destruct sign, side; vm_compute; reflexivity.
Qed.

Theorem right_template_substitution Σ Γ sign side E X p T u h :
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_ctx (right_body_context sign side)) ->
  derivable Σ (j_args Γ h (sg_ctx (entries (identity_chi_right sign side E X p T u)))) ->
  derivable Σ (j_sub Γ (h ++ [u; T; p; X; E]) (right_body_context sign side)).
Proof.
  intros E_typed X_typed p_typed T_typed u_typed formed h_typed.
  set (P := right_template_signature sign side). set (G := sg_ctx (entries P)).
  set (args := [u; T; p; X; E]).
  assert (base : derivable Σ (j_args Γ args right_parameters)).
  { unfold args, right_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ E_typed). }
  assert (ctx_eq : sub_ctx (at_ args) G = sg_ctx (entries (identity_chi_right sign side E X p T u))).
  { unfold G.
    destruct (RecordedSignatureSyntax.operation_entry_properties [] (entries P)
      (identity_chi_right_operations sign side (v 4) (v 3) (v 2) (v 1) (v 0))) as (_ & _ & _ & placed).
    pose proof (placed_signature_context_action (at_ args) Last AnySignature [] [] None (entries P) placed [] (entries P) eq_refl) as equal.
    assert (eta : Sg Last (entries P) = P) by exact (identity_chi_right_eta sign side (v 4) (v 3) (v 2) (v 1) (v 0)). rewrite eta in equal.
    unfold P, right_template_signature in equal. rewrite ChiConeAction.identity_R_substitution in equal.
    symmetry. exact equal. }
  change (derivable Σ (j_sub Γ (h ++ args) (G ++ right_parameters))).
  apply substitution_iff. split; [exact formed|]. apply append_relative_arguments; [exact base|].
  now rewrite ctx_eq.
Qed.

Theorem specialize_right_template Σ Γ sign side E X p T u F :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let S := identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) in
  derivable Σ (j_tm (right_body_context sign side) F
    (eqm (v 5) (gen S 0) (chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (lft S (vs 0 6) 0))) ->
  let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_tm Γ (sub (at_ (gens R ++ [u; T; p; X; E])) F)
    (eqm (gen R 0) (gen R 0) (chi_into_right sign side E X p T u (gen R 0) (gen R 1) (gen R 2) (gen R 3))
      (lft R (gens R) 0))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed S template R.
  set (args := [u; T; p; X; E]).
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  pose proof (generated_structure_typed Σ Γ Last (entries R) signature) as gen_typed.
  assert (eta : Sg Last (entries R) = R) by apply identity_chi_right_eta.
  rewrite eta in gen_typed.
  pose proof (right_template_substitution Σ Γ sign side E X p T u (gens R) E_typed X_typed p_typed
    T_typed u_typed (term_context _ _ _ _ template) gen_typed) as input.
  fold args in input.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as typed. fold S in typed.
  rewrite subst_eqm, ChiConeAction.into_right_substitution in typed.
  assert (g : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0]) by apply identity_chi_right_gens.
  rewrite g in typed |- *.
  change (derivable Σ (j_tm Γ
    (sub (at_ ([gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0] ++ args)) F)
    (eqm (gen R 0) (gen (sub_sg (at_ ([gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0] ++ args)) S) 0)
      (chi_into_right sign side E X p T u (gen R 0) (gen R 1) (gen R 2) (gen R 3))
      (lft (sub_sg (at_ ([gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0] ++ args)) S)
        [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0] 0)))) in typed.
  unfold S in typed. rewrite ChiConeAction.identity_R_substitution in typed.
  exact typed.
Qed.
