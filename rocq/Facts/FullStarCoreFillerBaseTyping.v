(* The projected arrow of the filler source and its lower Core comparison (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering FullStarCoreBoundaries FullStarCoreChosenArrowTyping FullStarCoreProduct FullStarCoreProductTyping Presupposition
  ProductProjectionTyping PullbackSquarePastingLaws SelfPullSupportingCoherences RenamingSound SourceSubstitution SubstitutionJudgment TypedRenaming UnaryArrowTransport.
Import ListNotations.

Theorem full_star_core_arrow_restricted_typed Σ Γ s W H C X h a b p g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W H)) -> derivable Σ (j_tm Γ a (mapT H X)) ->
  derivable Σ (j_tm Γ b (mapT H X)) -> derivable Σ (j_tm Γ p (mapT X C)) ->
  let a' := thenm H X C a p in let b' := thenm H X C b p in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  derivable Σ (j_tm Γ g (arrv Cocart s H C a' b')) ->
  derivable Σ (j_tm Γ (full_star_core_arrow_restricted s W H C X h a b p g)
    (arrv Cocart s W C (thenm W X C ha p) (thenm W X C hb p))).
Proof.
  intros checked W_type H_type C_type X_type h_type a_type b_type p_type a' b' ha hb g_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ H_type X_type C_type a_type p_type) as a'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ H_type X_type C_type b_type p_type) as b'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ha_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as hb_type.
  unfold full_star_core_arrow_restricted.
  apply move_unary_arrow_typed; try assumption.
  - destruct s; cbn; lia.
  - now apply thenm_typed.
  - now apply thenm_typed.
  - now apply thenm_typed.
  - now apply thenm_typed.
  - now apply assoc3_typed.
  - now apply assoc3_typed.
  - exact (pre_lift_cell_typed Σ Γ Cocart s W H C h a' b' g
      checked W_type H_type C_type h_type a'_type b'_type g_type).
Qed.

Theorem full_star_core_anchor_typed Σ Γ W H C X h a p q qH oa oh :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W H)) -> derivable Σ (j_tm Γ a (mapT H X)) ->
  derivable Σ (j_tm Γ p (mapT X C)) -> derivable Σ (j_tm Γ q (mapT W C)) ->
  derivable Σ (j_tm Γ qH (mapT H C)) ->
  derivable Σ (j_tm Γ oa (eqm H C (thenm H X C a p) qH)) ->
  derivable Σ (j_tm Γ oh (eqm W C (thenm W H C h qH) q)) ->
  derivable Σ (j_tm Γ (full_star_core_anchor W H C X h a p q qH oa oh)
    (eqm W C (thenm W X C (thenm W H X h a) p) q)).
Proof.
  intros W_type H_type C_type X_type h_type a_type p_type q_type qH_type oa_type oh_type.
  let D := constr:(tel_ctx FullStarCoreBoundaries.core_anchor_parameters) in
  let T := constr:(eqm (var 10) (var 7)
    (thenm (var 10) (var 8) (var 7) (thenm (var 10) (var 9) (var 8) (var 6) (var 5)) (var 4)) (var 2)) in
  let args := constr:([oh;oa;q;qH;p;a;h;C;X;H;W]) in
  change (derivable Σ (j_tm Γ (coh D T args) (T[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 40 32).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma full_star_core_filler_map_context_formed Σ Γ C X p v s G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) ->
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  derivable Σ (j_tm Γ (H 0) star) ->
  derivable Σ (j_ctx (sg_ctx (FullStarCoreBoundaries.full_star_core_filler_map C X p v s G) ++ Γ)).
Proof.
  intros checked C_type H H_type.
  set (P := full_star_core_carrier C).
  pose proof (FullStarCoreProductTyping.full_star_core_carrier_context_formed Σ Γ C checked C_type) as context.
  pose proof (full_star_core_arrows_base_generators Σ Γ C X p v s G H_type) as [q_type _].
  change (derivable Σ (j_ctx (sg_ctx (full_star_core_leg C (H 0) (H 1) 0 P) ++ Γ))).
  apply FullStarCoreProductTyping.full_star_core_leg_context_formed;
    [exact checked|exact context| | | | |].
  - exact (variable_derivable _ _ 1 star context eq_refl).
  - exact (weaken_typed_term_aligned Σ Γ (sg_ctx P) _ _ checked context H_type).
  - exact (weaken_typed_term_aligned Σ Γ (sg_ctx P) _ _ checked context C_type).
  - pose proof (variable_derivable _ _ 0 _ context eq_refl) as q.
    change (derivable Σ (j_tm (sg_ctx P ++ Γ) (var 0) (maps [var 1] (wk 1 (wk 1 C))))) in q.
    now rewrite wk_add in q.
  - exact (weaken_typed_term_aligned Σ Γ (sg_ctx P) _ _ checked context q_type).
Qed.

Theorem full_star_core_filler_prefix_context_formed Σ Γ C X p v s G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT X C)) ->
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  derivable Σ (j_tm Γ (H 0) star) ->
  derivable Σ (j_ctx (sg_ctx (full_star_core_filler_prefix C X p v s G) ++ Γ)).
Proof.
  intros checked C_type X_type p_type H H_type.
  set (P := FullStarCoreBoundaries.full_star_core_filler_map C X p v s G).
  set (D := sg_ctx P).
  set (Δ := D ++ Γ).
  pose proof (full_star_core_filler_map_context_formed Σ Γ C X p v s G checked C_type H_type) as base.
  destruct (full_star_core_arrows_base_generators Σ Γ C X p v s G H_type)
    as (qH_type & a_type & b_type & oa_type & ob_type).
  pose proof (fun t T d => weaken_typed_term_aligned Σ Γ D t T checked base d) as shift.
  set (H' := gen (wk_sg 4 (full_star_core_arrows C X p (Fam v s G)))).
  set (C' := wk 4 C). set (X' := wk 4 X). set (p' := wk 4 p).
  set (a := H' 2). set (b := H' 4).
  set (aC := thenm (H' 0) X' C' a p'). set (bC := thenm (H' 0) X' C' b p').
  set (W := var 3). set (q := var 2). set (h := var 1).
  assert (C'_type : derivable Σ (j_tm Δ C' star)) by exact (shift _ _ C_type).
  assert (X'_type : derivable Σ (j_tm Δ X' star)) by exact (shift _ _ X_type).
  assert (p'_type : derivable Σ (j_tm Δ p' (mapT X' C'))) by exact (shift _ _ p_type).
  assert (H'_type : derivable Σ (j_tm Δ (H' 0) star)) by exact (shift _ _ H_type).
  assert (qH'_type : derivable Σ (j_tm Δ (H' 1) (mapT (H' 0) C'))) by exact (shift _ _ qH_type).
  assert (a'_type : derivable Σ (j_tm Δ a (mapT (H' 0) X'))) by exact (shift _ _ a_type).
  assert (b'_type : derivable Σ (j_tm Δ b (mapT (H' 0) X'))) by exact (shift _ _ b_type).
  assert (oa'_type : derivable Σ (j_tm Δ (H' 3) (eqm (H' 0) C' aC (H' 1))))
    by exact (shift _ _ oa_type).
  assert (ob'_type : derivable Σ (j_tm Δ (H' 5) (eqm (H' 0) C' bC (H' 1))))
    by exact (shift _ _ ob_type).
  pose proof (variable_derivable Σ Δ 3 star base eq_refl) as W_type.
  pose proof (variable_derivable Σ Δ 2 (mapT (var 0) (wk 1 C)) base eq_refl) as q_type.
  pose proof (variable_derivable Σ Δ 1 (mapT (var 1) (wk 2 (H 0))) base eq_refl) as h_type.
  pose proof (variable_derivable Σ Δ 0 _ base eq_refl) as oh_type.
  change (derivable Σ (j_tm Δ q (mapT W (wk 3 (wk 1 C))))) in q_type.
  change (derivable Σ (j_tm Δ h (mapT W (wk 2 (wk 2 (H 0)))))) in h_type.
  change (derivable Σ (j_tm Δ (var 0) (eqm W (wk 1 (wk 1 (wk 2 C)))
    (thenm W (wk 1 (wk 1 (wk 2 (H 0)))) (wk 1 (wk 1 (wk 2 C))) h (wk 1 (wk 1 (wk 2 (H 1))))) q))) in oh_type.
  rewrite wk_add in q_type, h_type.
  repeat rewrite wk_add in oh_type.
  set (ha := thenm W (H' 0) X' h a). set (hb := thenm W (H' 0) X' h b).
  set (g := full_star_core_arrow s (H' 0) C' aC bC (H' 1) (H' 3) (H' 5)).
  assert (q_exact : derivable Σ (j_tm Δ q (mapT W C'))) by exact q_type.
  assert (h_exact : derivable Σ (j_tm Δ h (mapT W (H' 0)))) by exact h_type.
  assert (oh_exact : derivable Σ (j_tm Δ (var 0) (eqm W C' (thenm W (H' 0) C' h (H' 1)) q)))
    by exact oh_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ H'_type X'_type C'_type a'_type p'_type) as aC_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ H'_type X'_type C'_type b'_type p'_type) as bC_type.
  pose proof (full_star_core_arrow_typed Σ Δ s _ _ _ _ _ _ _
    H'_type C'_type aC_type bC_type qH'_type oa'_type ob'_type) as g_type.
  pose proof (full_star_core_arrow_restricted_typed Σ Δ s _ _ _ _ _ _ _ _ _
    checked W_type H'_type C'_type X'_type h_exact a'_type b'_type p'_type g_type) as restricted.
  pose proof (full_star_core_anchor_typed Σ Δ _ _ _ _ _ _ _ _ _ _ _
    W_type H'_type C'_type X'_type h_exact a'_type p'_type q_exact qH'_type oa'_type oh_exact) as anchor.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H'_type X'_type h_exact a'_type) as ha_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H'_type X'_type h_exact b'_type) as hb_type.
  exact (core_directed_annotation_context Σ Δ s _ _ _ _ _ _ _ _ _
    checked W_type C'_type X'_type ha_type hb_type p'_type q_exact restricted anchor).
Qed.
