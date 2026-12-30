(* Apply last-map naturality to the canonical lift and a map in its target's relative context. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation CarrierSourceFormation ConeSubstitution
  LiftCarrierFormation LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation
  RecordedSignatureSyntax RenamingSound RenamingSyntax RuleWidths SourceSubstitution SubstitutionJudgment
  TypedRenaming.
From CaTTExp.Derived Require Import LastCarrierUnits LastMapNaturality.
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
  pose proof (weaken_typed_term_aligned Σ (sg_ctx es ++ Γ) H _ _ checked shifted_frame F_typed) as full_F.
  rewrite H_width, app_assoc in full_F.
  change (derivable Σ (j_tm (morphism_frame P σ ++ Γ) (wk m F)
    (mapT (v (m + (n - 1))) (wk m (wk n U))))) in full_F.
  rewrite wk_add, (Nat.add_comm m n) in full_F.
  assert (index : m + (n - 1) = k - 1) by (unfold k; rewrite n_first; lia).
  rewrite index in full_F. fold k in full_F.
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
  pose proof (natural_last_map_typed Σ Γ P σ (gens P) (lifts P σ m) U F checked) as comp.
  unfold LastMapNaturality.first_structure, LastMapNaturality.first_morphism, LastMapNaturality.natural_width in comp.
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
End LastRelative.
