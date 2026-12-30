(* Compare the image of the right cone with the right cone itself. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping LiftCarrierFormation
  Presupposition ResidualFormation RunSound SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiIdentityCancellation
  ChiRightSpecialization ChiRightFrameSupport ChiRightKNormalization ChiRightMChange.
Import ListNotations.
Local Abbreviation v := var.

Local Definition chain_map_zigzag W X a b c d p q r :=
  glue (mH W X) [a; b; c; d] [(0, 1, p); (2, 1, q); (3, 2, r)] 0 3.
Local Definition chain_template := chain_map_zigzag (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition chain_domain := match chain_template with coh D _ _ => D | _ => [] end.
Local Definition chain_codomain := match chain_template with coh _ A _ => A | _ => star end.
Local Lemma chain_map_zigzag_typed Σ Γ W X a b c d p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) -> derivable Σ (j_tm Γ q (eqm W X c b)) ->
  derivable Σ (j_tm Γ r (eqm W X d c)) ->
  derivable Σ (j_tm Γ (chain_map_zigzag W X a b c d p q r) (eqm W X a d)).
Proof.
  intros W_typed X_typed a_typed b_typed c_typed d_typed p_typed q_typed r_typed.
  change (derivable Σ (j_tm Γ (coh chain_domain chain_codomain [r; q; p; d; c; b; a; X; W])
    (chain_codomain[^ [r; q; p; d; c; b; a; X; W]]))).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Σ (j_ty chain_domain chain_codomain)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 27 [] _ empty). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply (coherent_b_sound 14). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Definition pointwise_m sign side := nth 2 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0).
Local Definition pointwise_k sign side := nth 1 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0).
Local Definition pointwise_r sign side := nth 0 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0).
Local Definition pointwise_delta sign side := chi_source_unit sign side (v 5) (v 7) (v 10) (v 4) (v 6) (v 3) (v 2).
Local Definition pointwise_transported sign side := m_transport sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
  (v 2) (pointwise_m sign side) (v 1) (v 0) (pointwise_delta sign side).

Definition right_pointwise_template sign side :=
  let R := identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) in
  let W := v 5 in let t := v 4 in let z := v 3 in
  let m' := pointwise_m sign side in let k' := pointwise_k sign side in let r' := pointwise_r sign side in
  let d := pointwise_transported sign side in
  let P := chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2) in
  let Q := right_canonical sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' in
  let U := lft R [d; v 1; m'; z; t; W] 0 in
  let H := lft R (vs 0 6) 0 in
  chain_map_zigzag W (gen R 0) P Q U H
    (right_normalization sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' k' r')
    (right_normalization sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' (v 1) d)
    (m_change sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2) m' (v 1) (v 0) (pointwise_delta sign side)).

Theorem right_pointwise_template_typed Σ sign side :
  let R := identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) in
  derivable Σ (j_tm (right_body_context sign side) (right_pointwise_template sign side)
    (eqm (v 5) (gen R 0) (chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2))
      (lft R (vs 0 6) 0))).
Proof.
  intro R.
  apply (derivable_registry_extension [] Σ). clear Σ.
  assert (checked : definitions_ok []) by now constructor.
  pose proof (chi_m_change_generic sign side) as change_m.
  set (Γ := right_body_context sign side).
  set (W := v 5). set (t := v 4). set (z := v 3).
  set (m' := pointwise_m sign side). set (k' := pointwise_k sign side). set (r' := pointwise_r sign side).
  set (d := pointwise_transported sign side).
  set (P := chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2)).
  set (Q := right_canonical sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m').
  set (U := lft R [d; v 1; m'; z; t; W] 0).
  set (H := lft R (vs 0 6) 0).
  set (ρ := m_change sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2) m' (v 1) (v 0) (pointwise_delta sign side)).
  change (derivable [] (j_tm Γ ρ (eqm W (gen R 0) H U))) in change_m.
  pose proof (term_context _ _ _ _ change_m) as ctx.
  destruct (right_body_variable_fields sign side) as (E_typed & X_typed & p_typed & T_typed & u_typed & t_typed & z_typed & W_typed).
  assert (m_eq : derivable [] (j_ty Γ (eqm W (gen R 0) H U))).
  { unfold ρ, m_change in change_m. apply term_derivation_iff in change_m as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ m_eq) as (map_formed & H_typed & U_typed & _).
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] (gen R 0)) map_formed) as (_ & R_typed & _).
  assert (m_typed : derivable [] (j_tm Γ (v 2) (arrv sign side W (v 10) (thenm W (v 7) (v 10) t (v 6)) z))).
  { eapply (run_at_sound [] 40 65 Γ _ ctx). destruct sign, side; vm_compute; reflexivity. }
  pose proof (chi_into_right_typed [] Γ sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2)
    checked E_typed X_typed p_typed T_typed u_typed W_typed t_typed z_typed m_typed) as P_typed.
  cbv zeta in P_typed. fold P R in P_typed.
  assert (P_args : derivable [] (j_args Γ [r'; k'; m'; z; t; W] (sg_ctx (entries R)))).
  { change (derivable [] (j_tm Γ (lft R [r'; k'; m'; z; t; W] 0) (mapT W (gen R 0)))) in P_typed.
    apply term_derivation_iff in P_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args). exact args. }
  assert (U_args : derivable [] (j_args Γ [d; v 1; m'; z; t; W] (sg_ctx (entries R)))).
  { unfold U in U_typed. apply term_derivation_iff in U_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args). exact args. }
  pose proof (right_normalization_typed [] Γ sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' k' r'
    checked E_typed X_typed p_typed T_typed u_typed P_args) as from_P.
  pose proof (right_normalization_typed [] Γ sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' (v 1) d
    checked E_typed X_typed p_typed T_typed u_typed U_args) as from_U.
  assert (P_eq : derivable [] (j_ty Γ (eqm W (gen R 0) P Q))).
  { unfold right_normalization, ChiRightKNormalization.normalize_right_point in from_P.
    apply term_derivation_iff in from_P as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ P_eq) as [_ Q_typed].
  unfold right_pointwise_template. cbv zeta. fold Γ R W t z m' k' r' d P Q U H ρ.
  exact (chain_map_zigzag_typed [] Γ W (gen R 0) P Q U H _ _ _ W_typed R_typed P_typed Q_typed U_typed H_typed
    from_P from_U change_m).
Qed.
