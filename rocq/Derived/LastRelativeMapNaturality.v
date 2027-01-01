(* Apply last-map naturality to the canonical lift and a map in its target's relative context. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation CarrierSourceFormation ConeSubstitution
  LiftCarrierFormation LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation
  PasteSubstitution Presupposition RecordedSignatureSyntax RecordedSourceActions RenamingSound RenamingSyntax RuleWidths SourceSubstitution SubstitutionJudgment
  TypedRenaming.
From CaTTExp.Derived Require Import LastCarrierUnits LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Section LastRelative.
Context (later : list entry).
Let es := later ++ [carrier].
Let P := Sg Last es.
Let n := sg_size P.
Let m := sg_mor P.
Let k := n + m.

Local Lemma n_first : n = S (total entry_size later).
Proof. exact (LastCarrierUnits.carrier_size later). Qed.
Local Lemma m_first : m = S (total mor_size later).
Proof. exact (LastCarrierUnits.carrier_mor_size later). Qed.

Local Lemma last_frame_first_morphism σ :
  length σ = n ->
  nth_error (morphism_frame P σ) (m - 1) =
    Some (mapT (wk n (nth (n - 1) σ (v 0))) (v (n - 1))).
Proof.
  intro width. unfold morphism_frame. cbv zeta. fold n.
  rewrite nth_error_app1 by (rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length; fold m; rewrite m_first; lia).
  set (Q := wk_sg n P).
  set (h := wks n (one_mor Last es σ)).
  destruct (ConeSubstitution.substituted_carrier_cone (fun i => v (n+i)) Last later) as (shape & sizes & mors).
  fold P in shape, sizes, mors. rewrite <- ConeSubstitution.wk_sg_as_sub in shape, sizes, mors.
  fold Q in shape, sizes, mors.
  set (tail := firstn (length later) (entries Q)) in *.
  change (entries Q = tail ++ [carrier]) in shape.
  change (total entry_size tail = total entry_size later) in sizes.
  change (total mor_size tail = total mor_size later) in mors.
  assert (signature_shape : Q = Sg Last (tail ++ [carrier])).
  { assert (eta : Q = Sg (dir_of Q) (entries Q)) by now destruct Q.
    rewrite eta at 1. change (Sg Last (entries Q) = Sg Last (tail ++ [carrier])). now rewrite shape. }
  pose proof (CarrierSourceFormation.mor_ctx_carrier_binding Last tail [] (wks n σ) (vs 0 n) h) as binding.
  cbv zeta in binding. cbn [total] in binding.
  rewrite <- signature_shape, sizes, mors in binding.
  rewrite !(map_ext (wk 0) (fun x => x)), !map_id in binding by apply wk_zero.
  unfold m. replace (sg_mor P - 1) with (total mor_size later) by (fold m; rewrite m_first; lia).
  change (nth_error (mor_ctx Q (wks n σ) (vs 0 n) h) (total mor_size later) =
    Some (mapT (wk n (nth (n - 1) σ (v 0))) (v (n - 1)))).
  rewrite binding. rewrite n_first.
  replace (S (total entry_size later) - 1) with (total entry_size later) by lia.
  assert (left : nth (total entry_size later) (wks (S (total entry_size later)) σ) (v 0) =
    wk (S (total entry_size later)) (nth (total entry_size later) σ (v 0))).
  { unfold wks. rewrite (@nth_indep tm _ _ (v 0) (wk (S (total entry_size later)) (v 0)))
      by (rewrite length_map, width, n_first; lia).
    now rewrite map_nth. }
  rewrite left.
  assert (right : nth (total entry_size later) (vs 0 (S (total entry_size later))) (v 0) =
    v (total entry_size later)).
  { pose proof (telescope_variable_lookup 0 (S (total entry_size later)) (total entry_size later) ltac:(lia)) as lookup.
    unfold at_ in lookup. replace (total entry_size later - length (vs 0 (S (total entry_size later)))) with 0 in lookup
      by (rewrite telescope_variables_length; lia). exact lookup. }
  now rewrite right.
Qed.

Local Lemma last_relative_map_frame_typed Σ Γ σ :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) /\
  derivable Σ (j_args Γ (lifts P σ m ++ gens P) (morphism_frame P σ)) /\
  derivable Σ (j_tm Γ (nth (n - 1) σ (v 0)) star) /\
  derivable Σ (j_tm (morphism_frame P σ ++ Γ) (v (k - 1)) star) /\
  derivable Σ (j_tm (morphism_frame P σ ++ Γ) (v (m - 1))
    (mapT (wk k (nth (n - 1) σ (v 0))) (v (k - 1)))) /\
  (forall U F, derivable Σ (j_tm (sg_ctx es ++ Γ) F (mapT (v (n - 1)) (wk n U))) ->
    derivable Σ (j_tm (morphism_frame P σ ++ Γ) (wk m F) (mapT (v (k - 1)) (wk k U)))).
Proof.
  intros checked fragment signed source.
  assert (σ_width : length σ = n) by (rewrite (arguments_length _ _ _ _ source), sg_ctx_length; reflexivity).
  destruct (last_operation_lift_morphism Σ Γ es σ checked fragment signed source)
    as (contract & frame & lift_args).
  change (derivable Σ (j_ctx (morphism_frame P σ ++ Γ))) in frame.
  assert (W_typed : derivable Σ (j_tm Γ (nth (n - 1) σ (v 0)) star)).
  { replace (n - 1) with (total entry_size later) by (rewrite n_first; lia).
    exact (LiftCarrierFormation.signature_carrier_argument Σ Γ later [] _ source). }
  set (H := mor_ctx (wk_sg n P) (wks n σ) (vs 0 n) (wks n (one_mor Last es σ))).
  assert (H_width : length H = m).
  { unfold H, m. now rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length. }
  assert (shifted_frame : derivable Σ (j_ctx (H ++ (sg_ctx es ++ Γ)))).
  { rewrite app_assoc. exact frame. }
  assert (index : m + (n - 1) = k - 1) by (unfold k; rewrite n_first; lia).
  assert (W' : derivable Σ (j_tm (morphism_frame P σ ++ Γ) (v (k - 1)) star)).
  { change (derivable Σ (j_tm (morphism_frame P σ ++ Γ) (v (k - 1)) (wk_ty (S (k - 1)) star))).
    apply variable_derivable; [exact frame|].
    rewrite nth_error_app1 by (rewrite morphism_frame_width; change (k - 1 < k); unfold k; rewrite n_first; lia).
    pose proof (AmbientOperationFormation.frame_carrier_binding Last es σ
      (total entry_size later) (carrier_at_prefix later [])) as binding.
    change (nth_error (morphism_frame P σ) (m + total entry_size later) = Some star) in binding.
    replace (k - 1) with (m + total entry_size later) by (unfold k; rewrite n_first; lia). exact binding. }
  assert (h : derivable Σ (j_tm (morphism_frame P σ ++ Γ) (v (m - 1))
    (mapT (wk k (nth (n - 1) σ (v 0))) (v (k - 1))))).
  { set (A := mapT (wk n (nth (n - 1) σ (v 0))) (v (n - 1))).
    assert (shifted : wk_ty (S (m - 1)) A = mapT (wk k (nth (n - 1) σ (v 0))) (v (k - 1))).
    { replace (S (m - 1)) with m by (rewrite m_first; lia).
      change (mapT (wk m (wk n (nth (n - 1) σ (v 0)))) (v (m + (n - 1))) =
        mapT (wk k (nth (n - 1) σ (v 0))) (v (k - 1))).
      now rewrite wk_add, index, (Nat.add_comm m n). }
    rewrite <- shifted. apply variable_derivable; [exact frame|].
    rewrite nth_error_app1 by (rewrite morphism_frame_width; change (m - 1 < k); unfold k; rewrite n_first; lia).
    now apply last_frame_first_morphism. }
  repeat split; try assumption.
  intros U F F_typed.
  pose proof (weaken_typed_term_aligned Σ (sg_ctx es ++ Γ) H _ _ checked shifted_frame F_typed) as full_F.
  rewrite H_width, app_assoc in full_F.
  change (derivable Σ (j_tm (morphism_frame P σ ++ Γ) (wk m F)
    (mapT (v (m + (n - 1))) (wk m (wk n U))))) in full_F.
  rewrite wk_add, (Nat.add_comm m n) in full_F.
  rewrite index in full_F. fold k in full_F.
  exact full_F.
Qed.

Theorem last_relative_map_naturality Σ Γ σ U F :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ (F[! σ]) (mapT (nth (n - 1) σ (v 0)) U)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) F (mapT (v (n - 1)) (wk n U))) ->
  derivable Σ (j_tm Γ (natural_last_map P σ (gens P) (lifts P σ m) U F)
    (eqm (nth (n - 1) σ (v 0)) U
      (thenm (nth (n - 1) σ (v 0)) (gen P 0) U (lft P σ 0) (F[! gens P])) (F[! σ]))).
Proof.
  intros checked fragment signed source U_typed Fσ F_typed.
  assert (σ_width : length σ = n) by (rewrite (arguments_length _ _ _ _ source), sg_ctx_length; reflexivity).
  destruct (last_relative_map_frame_typed Σ Γ σ checked fragment signed source)
    as (contract & lift_args & W_typed & W' & h & relative).
  pose proof (relative U F F_typed) as full_F.
  pose proof (natural_last_map_typed Σ Γ P σ (gens P) (lifts P σ m) U F checked) as comp.
  unfold LastMapNaturalitySyntax.first_structure, LastMapNaturalitySyntax.first_morphism, LastMapNaturalitySyntax.natural_width in comp.
  fold k n m in comp. rewrite LiftRenaming.gens_length, LiftRenaming.lifts_length in comp.
  assert (generated : nth (n - 1) (gens P) (v 0) = gen P 0).
  { replace (n - 1) with (total entry_size later) by (rewrite n_first; lia).
    exact (LastCarrierUnits.first_generated_carrier later). }
  assert (lifted : nth (m - 1) (lifts P σ m) (v 0) = lft P σ 0).
  { replace (m - 1) with (total mor_size later) by (rewrite m_first; lia).
    exact (LastCarrierUnits.first_lift_carrier later σ). }
  rewrite generated, lifted in comp.
  apply comp; try assumption; try (rewrite ?n_first, ?m_first; lia); try reflexivity.
  replace (m - 1) with (total mor_size later) by (rewrite m_first; lia).
  replace (n - 1) with (total entry_size later) by (rewrite n_first; lia).
  exact (last_first_carrier_identity later σ).
Qed.

Theorem last_relative_map_equation_identity_typed Σ Γ σ R X p F G e :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT R X)) ->
  let W := nth (n - 1) σ (v 0) in
  derivable Σ (j_tm Γ (F[! σ]) (mapT W R)) ->
  derivable Σ (j_tm Γ (G[! σ]) (mapT W X)) ->
  derivable Σ (j_tm Γ e (eqm W X (thenm W R X (F[! σ]) p) (G[! σ]))) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) F (mapT (v (n - 1)) (wk n R))) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) G (mapT (v (n - 1)) (wk n X))) ->
  derivable Σ (j_tm Γ (natural_last_map_equation_identity P σ R X p F G e)
    (relative_map_equation_naturality_type W W R X (id_ob W) p (F[! σ]) (F[! σ]) (G[! σ]) (G[! σ])
      e e (natural_last_map_identity P σ R F) (natural_last_map_identity P σ X G))).
Proof.
  intros checked fragment signed source R_type X_type p_type W Fσ Gσ e_type F_type G_type.
  assert (σ_width : length σ = n) by (rewrite (arguments_length _ _ _ _ source), sg_ctx_length; reflexivity).
  destruct (last_relative_map_frame_typed Σ Γ σ checked fragment signed source)
    as (contract & _ & W_type & W' & h & relative).
  pose proof (natural_last_map_equation_identity_typed Σ Γ P σ R X p F G e checked) as comparison.
  unfold LastMapNaturalitySyntax.first_structure, LastMapNaturalitySyntax.first_morphism, LastMapNaturalitySyntax.natural_width in comparison.
  fold k n m in comparison.
  apply comparison; try assumption; try (rewrite ?n_first, ?m_first; lia).
  - replace (m - 1) with (total mor_size later) by (rewrite m_first; lia).
    replace (n - 1) with (total entry_size later) by (rewrite n_first; lia).
    exact (last_first_carrier_identity later σ).
  - exact (relative R F F_type).
  - exact (relative X G G_type).
Qed.
Theorem last_relative_map_equation_naturality_typed Σ Γ σ R X p F G e :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT R X)) ->
  let W := nth (n - 1) σ (v 0) in
  derivable Σ (j_tm Γ (F[! σ]) (mapT W R)) ->
  derivable Σ (j_tm Γ (G[! σ]) (mapT W X)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) F (mapT (v (n - 1)) (wk n R))) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) G (mapT (v (n - 1)) (wk n X))) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) e (eqm (v (n - 1)) (wk n X)
    (thenm (v (n - 1)) (wk n R) (wk n X) F (wk n p)) G)) ->
  derivable Σ (j_tm Γ (natural_last_map_equation P σ R X p F G e (gens P) (lifts P σ m))
    (relative_map_equation_naturality_type W (gen P 0) R X (lft P σ 0) p
      (F[! σ]) (F[! gens P]) (G[! σ]) (G[! gens P]) (e[! σ]) (e[! gens P])
      (natural_last_map P σ (gens P) (lifts P σ m) R F)
      (natural_last_map P σ (gens P) (lifts P σ m) X G))).
Proof.
  intros checked fragment signed source R_type X_type p_type W Fσ Gσ F_type G_type equation.
  assert (σ_width : length σ = n) by (rewrite (arguments_length _ _ _ _ source), sg_ctx_length; reflexivity).
  destruct (last_relative_map_frame_typed Σ Γ σ checked fragment signed source)
    as (contract & lift_args & W_type & W' & h & relative).
  pose proof (substitute_relative_term Σ Γ (sg_ctx es) σ e _ checked source equation) as source_eq.
  rewrite subst_eqm, subst_thenm in source_eq.
  rewrite <- σ_width in source_eq.
  rewrite !SourceSubstitution.subst_args_cancel_wk in source_eq.
  assert (first_source : (v (length σ - 1))[! σ] = W).
  { change (nth (length σ - 1) σ (v (length σ - 1 - length σ)) = nth (n - 1) σ (v 0)).
    rewrite σ_width. replace (n - 1 - n) with 0 by lia. reflexivity. }
  rewrite first_source in source_eq.
  pose proof (term_context _ _ _ _ h) as frame.
  set (H := mor_ctx (wk_sg n P) (wks n σ) (vs 0 n) (wks n (one_mor Last es σ))).
  assert (H_width : length H = m).
  { unfold H, m. now rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length. }
  assert (shifted_frame : derivable Σ (j_ctx (H ++ (sg_ctx es ++ Γ)))) by (rewrite app_assoc; exact frame).
  pose proof (weaken_typed_term_aligned Σ (sg_ctx es ++ Γ) H _ _ checked shifted_frame equation) as target_eq.
  rewrite H_width, app_assoc in target_eq.
  unfold wk_ty in target_eq. rewrite ren_ty_as_sub, subst_eqm, subst_thenm, <- !SourceSubstitution.wk_as_sub in target_eq.
  rewrite !wk_add, (Nat.add_comm m n) in target_eq.
  change (wk m (v (n - 1))) with (v (m + (n - 1))) in target_eq.
  replace (m + (n - 1)) with (k - 1) in target_eq by (unfold k; rewrite n_first; lia).
  pose proof (natural_last_map_equation_typed P σ R X p F G e Σ Γ (gens P) (lifts P σ m) checked) as comparison.
  unfold LastRelativeEquationAction.W, LastRelativeEquationAction.n, LastRelativeEquationAction.m,
    LastRelativeEquationAction.width, LastMapNaturalitySyntax.first_structure, LastMapNaturalitySyntax.first_morphism in comparison.
  fold k n m in comparison. rewrite LiftRenaming.gens_length, LiftRenaming.lifts_length in comparison.
  assert (generated : nth (n - 1) (gens P) (v 0) = gen P 0).
  { replace (n - 1) with (total entry_size later) by (rewrite n_first; lia).
    exact (LastCarrierUnits.first_generated_carrier later). }
  assert (lifted : nth (m - 1) (lifts P σ m) (v 0) = lft P σ 0).
  { replace (m - 1) with (total mor_size later) by (rewrite m_first; lia).
    exact (LastCarrierUnits.first_lift_carrier later σ). }
  rewrite generated, lifted in comparison.
  apply comparison; try assumption; try (rewrite ?n_first, ?m_first; lia); try reflexivity.
  - replace (m - 1) with (total mor_size later) by (rewrite m_first; lia).
    replace (n - 1) with (total entry_size later) by (rewrite n_first; lia).
    exact (last_first_carrier_identity later σ).
  - exact (relative R F F_type).
  - exact (relative X G G_type).
Qed.
End LastRelative.
