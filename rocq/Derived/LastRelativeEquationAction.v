(* Naturality of a relative map equation at an ordinary morphism. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping JudgmentPresentations LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation
  PasteSubstitution PlacesAmbientSyntax Presupposition RenamingSound ResultTypeFormation RuleWidths SourceSubstitution TermFormation TypedRenaming.
From CaTTExp.Derived Require Import LastMapNaturality LastMorphismFrameComputation LastRelativeMapEquations.
From CaTTExp.Facts Require Export LastRelativeEquationSyntax.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation first_structure := LastMapNaturalitySyntax.first_structure.
Local Abbreviation first_morphism := LastMapNaturalitySyntax.first_morphism.
Local Abbreviation map_motive := LastMapNaturalitySyntax.natural_map_type.

Section Relative.
Context (P : sg) (sigma : list tm) (R X p F G e : tm).
Local Definition n := sg_size P.
Local Definition m := sg_mor P.
Local Definition width := n + m.
Local Definition W := first_structure P sigma.
Local Definition f0 := F[! sigma].
Local Definition g0 := G[! sigma].
Local Definition e0 := e[! sigma].
Local Definition map_center U H := unit_l W U (H[! sigma]).
Local Abbreviation natural_point := (LastRelativeEquationSyntax.natural_point P sigma).
Local Abbreviation relative_equation_motive :=
  (LastRelativeEquationSyntax.relative_equation_motive P sigma R X p F G e).
Local Abbreviation natural_last_map_equation :=
  (LastRelativeEquationSyntax.natural_last_map_equation P sigma R X p F G e).

Local Lemma relative_equation_motive_instance tau h :
  0 < n -> 0 < m -> length tau = n -> length h = m ->
  relative_equation_motive[^ h ++ tau] =
  relative_map_equation_naturality_type W (first_structure P tau) R X (first_morphism P h) p
    f0 (F[! tau]) g0 (G[! tau]) e0 (e[! tau])
    (natural_last_map P sigma tau h R F) (natural_last_map P sigma tau h X G).
Proof.
  intros n_pos m_pos n_width m_width.
  set (args := h ++ tau).
  assert (args_width : length args = width) by (unfold args, width; rewrite length_app, n_width, m_width; lia).
  assert (carrier : at_ args (width - 1) = first_structure P tau).
  { unfold width. replace (n + m - 1) with (length h + (n - 1)) by lia.
    unfold args. rewrite LastMapNaturality.lookup_after_prefix.
    unfold LastMapNaturalitySyntax.first_structure, at_. fold n.
    replace (n - 1 - length tau) with 0 by lia. reflexivity. }
  assert (map : at_ args (m - 1) = first_morphism P h).
  { unfold args, LastMapNaturalitySyntax.first_morphism, at_. fold m. rewrite app_nth1 by lia.
    apply nth_indep. lia. }
  assert (relative : forall q, sub (at_ args) (wk m q) = q[! tau]).
  { intro q. rewrite substitute_weakened_morphism_term.
    apply SourceSubstitution.sub_agree. intro i. unfold args. rewrite <- m_width.
    apply LastMapNaturality.lookup_after_prefix. }
  unfold LastRelativeEquationSyntax.relative_equation_motive. fold args.
  change (LastRelativeEquationSyntax.width P) with width.
  change (LastRelativeEquationSyntax.m P) with m.
  rewrite LastRelativeMapEquations.relative_map_equation_type_substitution.
  change (sub (at_ args) (v (width - 1))) with (at_ args (width - 1)).
  change (sub (at_ args) (v (m - 1))) with (at_ args (m - 1)).
  rewrite carrier, map.
  rewrite !instantiate_weakened_telescope_term by exact args_width.
  rewrite !relative.
  rewrite !instantiate_weakened_telescope_term by exact args_width.
  unfold LastRelativeEquationSyntax.natural_point.
  rewrite !instantiate_morphism_contraction_in_frame by exact args_width.
  reflexivity.
Qed.

Theorem natural_last_map_equation_typed Sigma Gamma tau h :
  definitions_ok Sigma ->
  0 < n -> 0 < m ->
  telescope_contracts Sigma Gamma (eMor P sigma) (morphism_frame P sigma) (morphism_point P sigma) ->
  length sigma = n -> length tau = n -> length h = m ->
  first_morphism P (one_mor (dir_of P) (entries P) sigma) = id_ob W ->
  derivable Sigma (j_args Gamma (h ++ tau) (morphism_frame P sigma)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma R star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT R X)) ->
  derivable Sigma (j_tm Gamma f0 (mapT W R)) -> derivable Sigma (j_tm Gamma g0 (mapT W X)) ->
  derivable Sigma (j_tm Gamma e0 (eqm W X (thenm W R X f0 p) g0)) ->
  let Delta := morphism_frame P sigma ++ Gamma in let carrier := v (width - 1) in
  derivable Sigma (j_tm Delta carrier star) ->
  derivable Sigma (j_tm Delta (v (m - 1)) (mapT (wk width W) carrier)) ->
  derivable Sigma (j_tm Delta (wk m F) (mapT carrier (wk width R))) ->
  derivable Sigma (j_tm Delta (wk m G) (mapT carrier (wk width X))) ->
  derivable Sigma (j_tm Delta (wk m e)
    (eqm carrier (wk width X) (thenm carrier (wk width R) (wk width X) (wk m F) (wk width p)) (wk m G))) ->
  derivable Sigma (j_tm Gamma (natural_last_map_equation tau h)
    (relative_map_equation_naturality_type W (first_structure P tau) R X (first_morphism P h) p
      f0 (F[! tau]) g0 (G[! tau]) e0 (e[! tau])
      (natural_last_map P sigma tau h R F) (natural_last_map P sigma tau h X G))).
Proof.
  intros registry n_pos m_pos contract sigma_width tau_width h_width identity actual
    W_type R_type X_type p_type f_type g_type e_type Delta carrier carrier_type morphism_type F_type G_type eq_type.
  pose proof (term_context _ _ _ _ carrier_type) as frame.
  assert (width_eq : length (morphism_frame P sigma) = width) by apply morphism_frame_width.
  pose proof (fun t A data => weaken_typed_term_aligned Sigma Gamma (morphism_frame P sigma) t A registry frame data)
    as weaken.
  rewrite width_eq in weaken.
  destruct (LastMapNaturality.natural_last_map_rules_typed Sigma Gamma P sigma R F registry n_pos m_pos
    contract sigma_width identity W_type R_type f_type carrier_type morphism_type F_type) as (beta_F & _).
  destruct (LastMapNaturality.natural_last_map_rules_typed Sigma Gamma P sigma X G registry n_pos m_pos
    contract sigma_width identity W_type X_type g_type carrier_type morphism_type G_type) as (beta_G & _).
  pose proof (morphism_contraction_in_frame_typed Sigma Gamma P sigma (map_motive P sigma R F) (map_center R F)
    registry contract frame beta_F) as natural_F.
  pose proof (morphism_contraction_in_frame_typed Sigma Gamma P sigma (map_motive P sigma X G) (map_center X G)
    registry contract frame beta_G) as natural_G.
  change (derivable Sigma (j_tm Delta (natural_point R F)
    (eqm (wk width W) (wk width R) (thenm (wk width W) carrier (wk width R) (v (m - 1)) (wk m F)) (wk width f0))))
    in natural_F.
  change (derivable Sigma (j_tm Delta (natural_point X G)
    (eqm (wk width W) (wk width X) (thenm (wk width W) carrier (wk width X) (v (m - 1)) (wk m G)) (wk width g0))))
    in natural_G.
  pose proof (LastRelativeMapEquations.relative_map_equation_type_formed Sigma Delta
    (wk width W) carrier (wk width R) (wk width X) (v (m - 1)) (wk width p)
    (wk width f0) (wk m F) (wk width g0) (wk m G) (wk width e0) (wk m e) (natural_point R F) (natural_point X G)
    (weaken _ _ W_type) carrier_type (weaken _ _ R_type) (weaken _ _ X_type)
    morphism_type (weaken _ _ p_type) (weaken _ _ f_type) F_type (weaken _ _ g_type) G_type
    (weaken _ _ e_type) eq_type natural_F natural_G registry) as formed.
  change (derivable Sigma (j_ty Delta relative_equation_motive)) in formed.
  assert (guard : displayed_natural P relative_equation_motive no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies m ++ entries P))) [wk width W]).
      rewrite total_entry_size_app, morphism_dummies_width, Nat.add_comm.
      constructor; [now exists W|constructor].
    - change (cov (dummies m ++ entries P) [] None (wk width X)).
      apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width, Nat.add_comm.
      now exists X. }
  assert (point : derivable Sigma (j_tm Gamma (natural_last_map_equation_identity P sigma R X p F G e0)
    (relative_equation_motive[^ morphism_point P sigma]))).
  { unfold morphism_point.
    rewrite relative_equation_motive_instance, identity by (try assumption; apply one_mor_length).
    exact (natural_last_map_equation_identity_typed Sigma Gamma P sigma R X p F G e0 registry n_pos m_pos
      contract sigma_width identity W_type R_type X_type p_type f_type g_type e_type carrier_type morphism_type F_type G_type). }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P sigma _ _ contract formed guard point) as [_ action].
  rewrite <- (relative_equation_motive_instance tau h n_pos m_pos tau_width h_width). now apply action.
Qed.
End Relative.
