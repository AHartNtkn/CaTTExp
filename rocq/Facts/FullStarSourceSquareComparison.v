(* Compare the pullback square with the rebased transport square (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FullStarSourceSquarePasting FullStarSourceSquareTyping
  ProductProjectionTyping SelfPullCellCoherences SelfPullPasteFormation SelfPullSupportingCoherences
  SphereBridgeTyping TransportDirectedCoherences TransportSourceSquare UnaryArrowTransport.
Import ListNotations.

Theorem full_star_source_square_compatibility_typed Σ Γ W P E S_ X k e d p b square q e' sq' beta_e beta_d κ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W P)) -> derivable Σ (j_tm Γ e (mapT P E)) ->
  derivable Σ (j_tm Γ d (mapT P S_)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ square (eqm P X (thenm P E X e p) (thenm P S_ X d b))) ->
  derivable Σ (j_tm Γ q (mapT W S_)) -> derivable Σ (j_tm Γ e' (mapT W E)) ->
  derivable Σ (j_tm Γ sq' (eqm W X (thenm W E X e' p) (thenm W S_ X q b))) ->
  derivable Σ (j_tm Γ beta_e (eqm W E (thenm W P E k e) e')) ->
  derivable Σ (j_tm Γ beta_d (eqm W S_ (thenm W P S_ k d) q)) ->
  derivable Σ (j_tm Γ κ (TransportSourceSquare.projection_data W P E S_ X k e d p b square q e' sq' beta_e beta_d)) ->
  derivable Σ (j_tm Γ (source_square_compatibility W P E S_ X k e d p b square q e' sq' beta_e beta_d κ)
    (TransportSourceSquare.square_type W P E S_ X k e d p b square q e' sq' beta_e beta_d)).
Proof.
  intros checked W_type P_type E_type S_type X_type k_type e_type d_type p_type b_type
    square_type q_type e'_type sq'_type beta_e_type beta_d_type κ_type.
  set (Z := thenm P E X e p). set (V := thenm P S_ X d b).
  set (z' := thenm W E X e' p). set (v' := thenm W S_ X q b).
  set (ke := thenm W P E k e). set (kd := thenm W P S_ k d).
  set (ze := thenm W E X ke p). set (vd := thenm W S_ X kd b).
  set (kz := thenm W P X k Z). set (kv := thenm W P X k V).
  assert (Z_type : derivable Σ (j_tm Γ Z (mapT P X))) by (apply thenm_typed; assumption).
  assert (V_type : derivable Σ (j_tm Γ V (mapT P X))) by (apply thenm_typed; assumption).
  assert (z'_type : derivable Σ (j_tm Γ z' (mapT W X))) by (apply thenm_typed; assumption).
  assert (v'_type : derivable Σ (j_tm Γ v' (mapT W X))) by (apply thenm_typed; assumption).
  assert (ke_type : derivable Σ (j_tm Γ ke (mapT W E))) by (apply thenm_typed; assumption).
  assert (kd_type : derivable Σ (j_tm Γ kd (mapT W S_))) by (apply thenm_typed; assumption).
  assert (ze_type : derivable Σ (j_tm Γ ze (mapT W X))) by (apply thenm_typed; assumption).
  assert (vd_type : derivable Σ (j_tm Γ vd (mapT W X))) by (apply thenm_typed; assumption).
  assert (kz_type : derivable Σ (j_tm Γ kz (mapT W X))) by (apply thenm_typed; assumption).
  assert (kv_type : derivable Σ (j_tm Γ kv (mapT W X))) by (apply thenm_typed; assumption).
  set (ka := assoc3 W P E X k e p). set (kb := assoc3 W P S_ X k d b).
  assert (ka_type : derivable Σ (j_tm Γ ka (eqm W X ze kz))) by (apply assoc3_typed; assumption).
  assert (kb_type : derivable Σ (j_tm Γ kb (eqm W X vd kv))) by (apply assoc3_typed; assumption).
  set (ka_inv := reverse_map_equality W X ze kz ka).
  assert (ka_inv_type : derivable Σ (j_tm Γ ka_inv (eqm W X kz ze)))
    by (apply reverse_map_equality_typed; assumption).
  pose proof (full_star_association_directions_typed _ _ _ _ _ _ _ _ _ W_type P_type S_type X_type
    k_type d_type b_type) as kb_comparison.
  pose proof (Logic.proj2 (ResultTypeFormation.term_presupposition _ _ _ _ checked kb_comparison)) as kb_shape.
  destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ kb_shape) as [_ [kb_inv_type _]].
  set (l := TransportSourceSquare.post W E X p ke e' beta_e).
  set (r := TransportSourceSquare.post W S_ X b kd q beta_d).
  assert (l_type : derivable Σ (j_tm Γ l (eqm W X ze z')))
    by exact (sphere_post_equation_typed Σ Γ W E X ke e' beta_e p checked W_type E_type X_type
      ke_type e'_type beta_e_type p_type).
  assert (r_type : derivable Σ (j_tm Γ r (eqm W X vd v')))
    by exact (sphere_post_equation_typed Σ Γ W S_ X kd q beta_d b checked W_type S_type X_type
      kd_type q_type beta_d_type b_type).
  set (base := wh W P X k Z V square).
  assert (base_type : derivable Σ (j_tm Γ base (eqm W X kz kv))) by (apply wh_typed; assumption).
  set (chain := TransportSourceSquare.chain).
  set (left := chain W X ze z' v' l sq').
  set (back := reverse_map_equality W X ze z' l).
  assert (back_type : derivable Σ (j_tm Γ back (eqm W X z' ze)))
    by (apply reverse_map_equality_typed; assumption).
  assert (left_type : derivable Σ (j_tm Γ left (eqm W X ze v')))
    by (apply full_star_map_chain_typed; assumption).
  set (outer := three (mH W X) ze kz kv vd ka base kb).
  assert (outer_type : derivable Σ (j_tm Γ outer (eqm W X ze vd))) by (apply three_typed; assumption).
  set (right := chain W X ze vd v' outer r).
  assert (right_type : derivable Σ (j_tm Γ right (eqm W X ze v')))
    by (apply full_star_map_chain_typed; assumption).
  pose proof (full_star_chain_congruence_typed Σ Γ W X z' ze v' back left right κ checked
    W_type X_type z'_type ze_type v'_type back_type left_type right_type κ_type) as at_κ.
  pose proof (full_star_cancel_concatenation_typed _ _ _ _ _ _ _ _ _ W_type X_type ze_type z'_type v'_type l_type sq'_type) as cancellation.
  pose proof (full_star_reverse_association_typed _ _ _ _ _ _ _ _ _ _ _ checked W_type P_type E_type X_type
    k_type e_type p_type z'_type l_type) as reverse_association.
  set (old_beta := source_square_total_beta W P E X k e e' p beta_e).
  set (standardized := chain W X kz ze z' ka_inv l).
  assert (old_beta_type : derivable Σ (j_tm Γ old_beta (eqm W X kz z')))
    by exact (full_star_source_square_total_typed _ _ _ _ _ _ _ _ _ _ _ checked W_type P_type E_type X_type
      k_type e_type e'_type p_type beta_e_type).
  assert (standardized_type : derivable Σ (j_tm Γ standardized (eqm W X kz z')))
    by (apply full_star_map_chain_typed; assumption).
  set (rβ := base_end W P S_ X k d q beta_d b).
  assert (rβ_type : derivable Σ (j_tm Γ rβ (eqm W X kv v')))
    by exact (full_star_source_square_total_typed _ _ _ _ _ _ _ _ _ _ _ checked W_type P_type S_type X_type
      k_type d_type q_type b_type beta_d_type).
  pose proof (full_star_rebased_path_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type z'_type kz_type kv_type v'_type
    old_beta_type base_type rβ_type) as lhs_type.
  pose proof (full_star_rebased_path_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type z'_type kz_type kv_type v'_type
    standardized_type base_type rβ_type) as middle1_type.
  pose proof (full_star_map_chain_typed _ _ _ _ _ _ _ _ _ W_type X_type z'_type ze_type v'_type back_type right_type) as middle2_type.
  pose proof (full_star_map_chain_typed _ _ _ _ _ _ _ _ _ W_type X_type z'_type ze_type v'_type back_type left_type) as middle3_type.
  pose proof (full_star_rebased_congruence_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked W_type X_type
    z'_type kz_type kv_type v'_type old_beta_type standardized_type base_type rβ_type reverse_association) as change_l.
  pose proof (full_star_normalize_square_start_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type ze_type kz_type kv_type vd_type z'_type v'_type ka_type kb_type l_type r_type base_type
    kb_inv_type kb_comparison) as normalization.
  exact (full_star_square_path_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type z'_type v'_type lhs_type middle1_type middle2_type middle3_type sq'_type
    change_l normalization at_κ cancellation).
Qed.
