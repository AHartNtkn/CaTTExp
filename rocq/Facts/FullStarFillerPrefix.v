(* Form the carrier, source map and arrow of the filler classifier (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FullStarClassifierFormation FullStarClassifierTyping FullStarFillers
  LastCommaCovariance Presupposition ProductProjectionTyping RenamingSound RelativePlacementTransport ResidualFormation ResultTypeFormation SourceSubstitution TermFormation.
From CaTTExp.Facts Require Import TypedRenaming.
Import ListNotations.

Theorem full_star_filler_prefix_formed Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size -> derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in let P := full_star_arrows X F in
  let Δ := sg_ctx (full_star_filler_prefix X v s G) ++ Γ in
  let H := gen (wk_sg 3 P) in let S_ := H 0 in let W := var 2 in let h := var 1 in let X' := wk 3 X in
  let ha := thenm W S_ X' h (H 1) in let hb := thenm W S_ X' h (H 2) in
  derivable Σ (j_ctx Δ) /\ derivable Σ (j_tm Δ W star) /\
  derivable Σ (j_tm Δ h (mapT W S_)) /\
  derivable Σ (j_tm Δ (var 0) (cell To (gap_at s) (mapT W X') ha hb)).
Proof.
  intros checked width X_type family F P Δ H S_ W h X' ha hb.
  pose proof (full_star_classifier_formed Σ Γ X v s G checked width X_type family) as P_type.
  destruct (full_star_classifier_legs_typed Σ Γ X F P_type) as [a_type b_type].
  set (T := mapT (var 0) (gen (wk_sg 1 P) 0)).
  assert (star_formed : derivable Σ (j_ty Γ star)).
  { eapply derive; [apply r_star|constructor; [exact (term_context _ _ _ _ X_type)|constructor]]. }
  pose proof (reflexivity_context_extend Σ Γ star star_formed) as one.
  pose proof (weaken_typed_term_aligned Σ Γ [star] _ _ checked one P_type) as P1.
  assert (T_type : derivable Σ (j_ty (star :: Γ) T)).
  { apply maps_formation_iff. split; [exact one|]. split; [exact P1|].
    constructor; [exact (variable_derivable Σ _ 0 star one eq_refl)|constructor]. }
  pose proof (reflexivity_context_extend Σ (star :: Γ) T T_type) as two.
  set (h0 := var 0). set (W1 := var 1). set (H2 := gen (wk_sg 2 P)).
  pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ [T;star] t A checked two typed) as shift.
  pose proof (shift _ _ X_type) as X2.
  pose proof (shift _ _ P_type) as P2.
  pose proof (shift _ _ a_type) as a2.
  pose proof (shift _ _ b_type) as b2.
  pose proof (variable_derivable Σ _ 1 star two eq_refl) as W2.
  pose proof (variable_derivable Σ _ 0 T two eq_refl) as h2.
  change (derivable Σ (j_tm (T :: star :: Γ) h0 (mapT W1 (wk 1 (gen (wk_sg 1 P) 0))))) in h2.
  change (wk 1 (gen (wk_sg 1 P) 0)) with (wk 1 (wk 1 (gen P 0))) in h2.
  rewrite wk_add in h2.
  pose proof (thenm_typed Σ (T :: star :: Γ) W1 (H2 0) (wk 2 X) h0 (H2 1)
    W2 P2 X2 h2 a2) as ha2.
  pose proof (thenm_typed Σ (T :: star :: Γ) W1 (H2 0) (wk 2 X) h0 (H2 2)
    W2 P2 X2 h2 b2) as hb2.
  set (R := cell To (gap_at s) (mapT W1 (wk 2 X))
    (thenm W1 (H2 0) (wk 2 X) h0 (H2 1)) (thenm W1 (H2 0) (wk 2 X) h0 (H2 2))).
  assert (R_type : derivable Σ (j_ty (T :: star :: Γ) R)).
  { unfold R. apply reflexivity_cell_formation; try assumption.
    - apply maps_formation_iff. split; [exact two|]. split; [exact X2|now constructor].
    - destruct s; cbn; auto. }
  pose proof (reflexivity_context_extend Σ (T :: star :: Γ) R R_type) as three.
  change (derivable Σ (j_ctx Δ)) in three.
  pose proof (variable_derivable Σ Δ 2 star three eq_refl) as W_type.
  pose proof (variable_derivable Σ Δ 1 T three eq_refl) as h_type.
  pose proof (variable_derivable Σ Δ 0 R three eq_refl) as r_type.
  change (derivable Σ (j_tm Δ h (mapT W (wk 2 (wk 1 (gen P 0)))))) in h_type.
  rewrite wk_add in h_type.
  change (derivable Σ (j_tm Δ (var 0) (cell To (gap_at s) (mapT W (wk 1 (wk 2 X)))
    (thenm W (wk 1 (wk 2 (gen P 0))) (wk 1 (wk 2 X)) h (wk 1 (wk 2 (gen P 1))))
    (thenm W (wk 1 (wk 2 (gen P 0))) (wk 1 (wk 2 X)) h (wk 1 (wk 2 (gen P 2))))))) in r_type.
  rewrite !wk_add in r_type.
  exact (conj three (conj W_type (conj h_type r_type))).
Qed.

Lemma full_star_filler_prefix_relative vis X v s G :
  cov vis [] None X -> cov vis [] None (gen (full_star_arrows X (Fam v s G)) 0) ->
  all_entries LastOnly vis [] None (full_star_filler_prefix X v s G).
Proof.
  intros X_place H_place.
  set (Z := gen (full_star_arrows X (Fam v s G)) 0).
  change (all_entries LastOnly vis [] None
    [nth 0 (full_star_filler_prefix X v s G) carrier;canonical_first Z;carrier]).
  apply more_entries.
  - apply more_entries; [repeat constructor|].
    apply (LastCommaCovariance.field_over_last_carrier vis None [] _ Z).
    all: try solve [constructor|exact I|reflexivity].
    exact (covariance_after_prefix [carrier] vis Z H_place).
  - apply (LastCommaCovariance.field_over_last_carrier vis None [canonical_first Z] _ X).
    all: try solve [repeat constructor|exact I|reflexivity].
    exact (covariance_after_prefix [canonical_first Z;carrier] vis X X_place).
Qed.

Lemma full_star_filler_prefix_placed X v s G :
  all_entries LastOnly [] [] None (full_star_filler_prefix X v s G).
Proof.
  apply full_star_filler_prefix_relative;
    apply cov_fixed, fixed_over;
    eexists; apply wk_zero.
Qed.
