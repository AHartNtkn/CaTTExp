(* Formation of the chosen arrow and its two over-El witnesses (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FamilyPairContextFormation
  FibrationPremiseTyping FullStarClassifierFormation FullStarClassifierTyping FullStarFillerClassifierFormation
  FullStarTransportValueTyping ProductProjectionTyping PullbackFormation RelativeElAtCut
  Presupposition RenamingSound ResultTypeFormation TypedRenaming.
Import ListNotations.

Local Lemma full_star_chosen_arrow_comparison_context Σ Γ v s G X H a b d g c :
  definitions_ok Σ ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  derivable Σ (j_tm Γ d (arrv v s H X b a)) ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let P := gen (pull_sg E H X p b) in let M := P 0 in
  let z := thenm M H X (P 2) a in
  derivable Σ (j_tm Γ g (mapT M E)) ->
  derivable Σ (j_tm Γ c (eqm M X (thenm M E X g p) z)) ->
  let old := comma_pair F H X To b a d in
  let value := Pair (pT old) (pS old) g c in
  derivable Σ (j_ctx (eq_snd_over old value :: eq_fst old value :: Γ)).
Proof.
  intros checked family X_type H_type a_type b_type d_type F E p P M z g_type c_type old value.
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type)
    as [base_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type H_type X_type base_type a_type) as z_type.
  destruct (full_star_transport_value_typed Σ Γ v s G H X b a d checked family X_type H_type b_type a_type d_type)
    as [old_map old_square].
  exact (family_map_comparison_context_formed Σ Γ M E X p z (fst_ old) g (snd_ old) c
    checked M_type E_type X_type p_type z_type old_map g_type old_square c_type).
Qed.

Theorem full_star_chosen_arrow_context_formed Σ Γ es i v s G chosen :
  definitions_ok Σ -> el_of es i = Some (Fam v s G) -> length G = fib_size ->
  full_star_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx es ++ Γ in
  derivable Σ (j_tm Δ (var i) star) ->
  Forall (derivable Σ) (families_ok Δ [Fibration (var i) v s G]) ->
  derivable Σ (j_ctx (sg_ctx chosen ++ Γ)).
Proof.
  intros checked lookup width entries Δ X_type family.
  set (X := var i).
  set (F := Fam v s G).
  set (C := full_star_arrows X F).
  set (H := gen C).
  set (A := cell To (gap_at s) (mapT (H 0) X) (H 1) (H 2)).
  set (first := record es (field A [])).
  pose proof (full_star_classifier_formed Σ Δ X v s G checked width X_type family) as H_type.
  destruct (full_star_classifier_legs_typed Σ Δ X F H_type) as [a_type b_type].
  assert (A_type : derivable Σ (j_ty Δ A)).
  { unfold A. apply reflexivity_cell_formation; try assumption.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)).
    - cbn. split; [intros _; constructor|destruct s; cbn; lia]. }
  pose proof (reflexivity_context_extend Σ Δ A A_type) as frame.
  pose proof (full_star_family_weakening Σ Δ [A] X v s G checked width frame family) as shifted_family.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked frame X_type) as shifted_X.
  assert (shifted_width : length (map (wk 1) G) = fib_size) by now rewrite length_map.
  pose proof (full_star_classifier_value_typed Σ (A :: Δ) (wk 1 X) v s (map (wk 1) G)
    checked shifted_width shifted_X shifted_family) as value.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked frame H_type) as shifted_H.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked frame a_type) as shifted_a.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked frame b_type) as shifted_b.
  pose proof (variable_derivable Σ (A :: Δ) 0 A frame eq_refl) as d_type.
  pose proof (el_of_shifted_present [first] es i F lookup) as shifted_lookup.
  unfold full_star_chosen_arrow in entries. rewrite lookup in entries.
  cbv beta iota zeta delta [family_sign] in entries.
  fold X F C H A first in entries.
  change (wk_fam 1 F) with (Fam v s (map (wk 1) G)) in entries.
  set (value' := full_star_classifier_value (wk_sg 1 C) (wk 1 X) (Fam v s (map (wk 1) G))) in *.
  destruct value' as [g c] eqn:observed. unfold value' in observed. injection entries as <-.
  cbn [sg_ctx map rev seq entry_size app part_ty cell_over].
  change (field (cell To (gap_at s) (maps [H 0] X) (H 1) (H 2)) [shortest es (H 0)]) with first.
  assert (transported : cell_transport (first :: es) =
    transport 1 (wk_fam 1 F) (view (wk_ty 1 A)) (var 0)).
  { unfold cell_transport.
    change (declared (first :: es)) with (wk_ty 1 A, [shortest es (H 0)], 0).
    cbv zeta. unfold target_fam.
    change (target_of (wk_ty 1 A)) with (1+i).
    change (el_of (first :: es) (1+i) = Some (wk_fam 1 F)) in shifted_lookup.
    now rewrite shifted_lookup. }
  rewrite transported.
  assert (weakened : wk_sg 1 C = full_star_arrows (wk 1 X) (Fam v s (map (wk 1) G)))
    by apply FullStarFillerClassifierFormation.weaken_classifier.
  cbv zeta in value. rewrite <- weakened, observed in value.
  destruct v; cbv beta iota zeta in value |- *; destruct value as [g_type c_type].
  - exact (full_star_chosen_arrow_comparison_context Σ (A :: Δ) Cocart s (map (wk 1) G)
      (wk 1 X) (wk 1 (H 0)) (wk 1 (H 2)) (wk 1 (H 1)) (var 0) g c
      checked shifted_family shifted_X shifted_H shifted_b shifted_a d_type g_type c_type).
  - exact (full_star_chosen_arrow_comparison_context Σ (A :: Δ) Cart s (map (wk 1) G)
      (wk 1 X) (wk 1 (H 0)) (wk 1 (H 1)) (wk 1 (H 2)) (var 0) g c
      checked shifted_family shifted_X shifted_H shifted_a shifted_b d_type g_type c_type).
Qed.
