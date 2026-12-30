(* Normalize the two base entries of a right cone by changing its base arrow. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationSubstitution CoherenceSound
  ContractionReflexivityTyping EqualityTelescopeFormation LiftCarrierFormation NamedTermSubstitution
  PasteSubstitution Presupposition ResidualFormation RunSound SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiRightConeTyping ChiRightLiftChanges
  ChiRightNormalization ChiIdentityCancellation ChiRightSpecialization EqualityMapCongruence
  UnaryInverseTransport WeightedArrowComparison.
From CaTTExp.Derived Require Import ChiRightFrameSupport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition k_transport sign side E X p T u W t z m k k' r κ :=
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let M := chi_right_image sign side W T E X t u p z m in
  transport_weighted_at sign side W X a b i M k k' r κ.

Local Definition k_change_motive sign side E X p T u W t z m k r :=
  let R := identity_chi_right sign side E X p T u in let w := wk 2 in
  eqm (w W) (w (gen R 0)) (w (lft R [r; k; m; z; t; W] 0))
    (lft (wk_sg 2 R) [k_transport sign side (w E) (w X) (w p) (w T) (w u) (w W) (w t) (w z)
      (w m) (w k) (v 1) (w r) (v 0); v 1; w m; w z; w t; w W] 0).

Local Definition k_change_refl sign side E X p T u W t z m k r :=
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p in
  let M := chi_right_image sign side W T E X t u p z m in
  let d := k_transport sign side E X p T u W t z m k k r (reflT (chi_right_base_type sign side E X p T u W t z) k) in
  chi_right_change_comparison sign side E X p T u W t z m k r d
    (transport_weighted_refl sign side W X a b i unit M k r).

Local Definition k_change sign side E X p T u W t z m k k' r κ :=
  con (ordinary_motive (ePt true (gap_at side) (chi_right_base_type sign side E X p T u W t z) k))
    (k_change_motive sign side E X p T u W t z m k r)
    (k_change_refl sign side E X p T u W t z m k r) [κ; k'].

Local Definition normalize_right_point sign side E X p T u W t z m k r :=
  let R := identity_chi_right sign side E X p T u in
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p in
  let M := chi_right_image sign side W T E X t u p z m in
  let κ := chi_right_normalize_k sign side E X p T u W t z m k r in
  let d := k_transport sign side E X p T u W t z m k M r κ in
  let e := canonical_weighted_map sign side W X a b i unit M in
  glue (mH W (gen R 0))
    [lft R [r; k; m; z; t; W] 0; lft R [d; M; m; z; t; W] 0; lft R [e; M; m; z; t; W] 0]
    [(0, 1, k_change sign side E X p T u W t z m k M r κ);
     (1, 2, chi_right_change_comparison sign side E X p T u W t z m M d e
       (compare_weighted_map sign side W X a b i unit M k r))] 0 2.

Definition right_canonical sign side E X p T u W t z m :=
  let R := identity_chi_right sign side E X p T u in
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p in
  let M := chi_right_image sign side W T E X t u p z m in
  let e := canonical_weighted_map sign side W X a b i unit M in
  lft R [e; M; m; z; t; W] 0.


Local Lemma k_transport_substitution f sign side E X p T u W t z m k k' r κ :
  sub f (k_transport sign side E X p T u W t z m k k' r κ) =
  k_transport sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f W) (sub f t) (sub f z)
    (sub f m) (sub f k) (sub f k') (sub f r) (sub f κ).
Proof.
  unfold k_transport. rewrite WeightedArrowComparison.transport_weighted_at_substitution,
    chi_right_base_whisk_substitution, chi_right_image_substitution.
  unfold chi_right_base_source, chi_right_base_target. now rewrite !subst_thenm.
Qed.

Local Lemma sub_of_lift f R σ n : sub f (lft R σ n) = lft (sub_sg f R) (sub_args f σ) n.
Proof. reflexivity. Qed.

Local Lemma k_change_motive_instance sign side E X p T u W t z m k k' r κ :
  let R := identity_chi_right sign side E X p T u in
  (k_change_motive sign side E X p T u W t z m k r)[^ [κ; k']] =
  eqm W (gen R 0) (lft R [r; k; m; z; t; W] 0)
    (lft R [k_transport sign side E X p T u W t z m k k' r κ; k'; m; z; t; W] 0).
Proof.
  unfold k_change_motive. cbv zeta.
  rewrite subst_eqm, (SourceSubstitution.subst_args_cancel_wk [κ; k']), (SourceSubstitution.subst_args_cancel_wk [κ; k']),
    (SourceSubstitution.subst_args_cancel_wk [κ; k']).
  rewrite sub_of_lift, chi_right_signature_after_weakening, ChiConeAction.identity_R_substitution.
  cbn [sub_args map]. rewrite k_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [κ; k']).
Qed.

Local Definition pair_map_comparison W X a b c p q := glue (mH W X) [a; b; c] [(0, 1, p); (1, 2, q)] 0 2.
Local Definition pair_comparison_template := pair_map_comparison (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition pair_domain := match pair_comparison_template with coh D _ _ => D | _ => [] end.
Local Definition pair_codomain := match pair_comparison_template with coh _ A _ => A | _ => star end.

Local Lemma pair_map_comparison_typed Σ Γ W X a b c p q :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) -> derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ (pair_map_comparison W X a b c p q) (eqm W X a c)).
Proof.
  intros W_typed X_typed a_typed b_typed c_typed p_typed q_typed.
  change (derivable Σ (j_tm Γ (coh pair_domain pair_codomain [q; p; c; b; a; X; W])
    (pair_codomain[^ [q; p; c; b; a; X; W]]))).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Σ (j_ty pair_domain pair_codomain)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 22 [] _ empty). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply (coherent_b_sound 12). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Section NormalizeTemplate.
Context (sign : sign) (side : side).
Let Γ := right_body_context sign side.
Let E := v 10. Let X := v 9. Let p := v 8. Let T := v 7. Let u := v 6.
Let W := v 5. Let t := v 4. Let z := v 3. Let m := v 2. Let k := v 1. Let r := v 0.
Let R := identity_chi_right sign side E X p T u.
Let a := chi_right_base_source W T E X t u p.
Let b := chi_right_base_target W E X z p.
Let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p).
Let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p.
Let M := chi_right_image sign side W T E X t u p z m.
Let κ := chi_right_normalize_k sign side E X p T u W t z m k r.
Let e := canonical_weighted_map sign side W X a b i unit M.
Let d := k_transport sign side E X p T u W t z m k M r κ.
Let F := lft R (vs 0 6) 0.
Let G := lft R [d; M; m; z; t; W] 0.
Let H := right_canonical sign side E X p T u W t z m.
Let change_k := k_change sign side E X p T u W t z m k M r κ.
Let change_r := chi_right_change_comparison sign side E X p T u W t z m M d e
  (compare_weighted_map sign side W X a b i unit M k r).
Let A := chi_right_base_type sign side E X p T u W t z.
Let C k := chi_right_comparison_type sign side E X p T u W t z m k.

Local Lemma normalization_key_premises :
  derivable [] (j_ty Γ A) /\ derivable [] (j_tm Γ k A) /\ derivable [] (j_tm Γ M A) /\
  derivable [] (j_tm Γ κ (equality_path_type true (gap_at side) A k M)).
Proof.
  assert (checked : definitions_ok []) by constructor.
  destruct (right_body_variable_fields sign side) as (E_typed & X_typed & p_typed & T_typed & u_typed & t_typed & z_typed & W_typed).
  destruct (right_body_lift_fields sign side) as (prefix & k_typed & r_formed & r_typed).
  pose proof (chi_right_normalization_data [] Γ sign side E X p T u W t z m k r checked W_typed
    T_typed E_typed X_typed t_typed u_typed p_typed z_typed k_typed r_formed r_typed) as [κ_typed _].
  assert (κ_formed : derivable [] (j_ty Γ (eqT A k M))).
  { unfold κ, chi_right_normalize_k, cancel_weighted_map, gencoh in κ_typed.
    apply term_derivation_iff in κ_typed as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (base_data : derivable [] (j_ty Γ A) /\ derivable [] (j_tm Γ M A)).
  { unfold A, chi_right_base_type in κ_formed |- *. fold a b in κ_formed |- *.
    clearbody a b. destruct sign, side; destruct (reflexivity_cell_premises _ _ _ _ _ _ _ κ_formed) as (ty & _ & target & _);
      now split. }
  destruct base_data as [A_formed M_typed].
  repeat split; try assumption. unfold A, chi_right_base_type. now rewrite right_arrow_eq_path.
Qed.

Local Lemma key_change_reflexive_typed :
  let body := k_change_motive sign side E X p T u W t z m k r in
  let point := k_change_refl sign side E X p T u W t z m k r in
  derivable [] (j_tm Γ point (body[^ equality_path_point (gap_at side) A k])).
Proof.
  cbv zeta. assert (checked : definitions_ok []) by constructor.
  destruct (right_body_variable_fields sign side) as (E_typed & X_typed & p_typed & T_typed & u_typed & t_typed & z_typed & W_typed).
  destruct (right_body_lift_fields sign side) as (prefix & k_typed & r_formed & r_typed).
  destruct (chi_right_weights_typed [] Γ sign side E X p T u W t z m k checked W_typed T_typed E_typed X_typed
    t_typed u_typed p_typed z_typed r_formed) as (a_typed & b_typed & i_typed & unit_typed & M_typed).
  assert (weighted_r : derivable [] (j_tm Γ r (compared_with_weight sign side W X a b i M k))).
  { unfold C in r_typed. now rewrite chi_right_comparison_is_weighted in r_typed. }
  pose proof (transport_weighted_refl_typed [] Γ sign side W X a b i unit M k r checked W_typed X_typed
    a_typed b_typed i_typed unit_typed M_typed k_typed weighted_r) as unit_comparison.
  set (d0 := k_transport sign side E X p T u W t z m k k r (reflT A k)).
  assert (unit_typed' : derivable [] (j_tm Γ (transport_weighted_refl sign side W X a b i unit M k r) (eqT (C k) r d0))).
  { unfold C. now rewrite chi_right_comparison_is_weighted. }
  assert (unit_formed : derivable [] (j_ty Γ (eqT (C k) r d0))).
  { unfold transport_weighted_refl, gencoh in unit_typed'. apply term_derivation_iff in unit_typed' as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (d0_typed : derivable [] (j_tm Γ d0 (C k))).
  { unfold C in unit_formed |- *. rewrite chi_right_comparison_is_weighted in unit_formed |- *.
    unfold compared_with_weight in unit_formed |- *.
    exact (Logic.proj2 (Logic.proj2 (right_comparison_fields _ _ _ _ _ _ _ _ _ _ _ _ unit_formed))). }
  destruct (identity_chi_right_structure [] Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  assert (path_refl : equality_path_point (gap_at side) A k = [reflT A k; k])
    by (unfold A, chi_right_base_type; apply right_arrow_point).
  rewrite path_refl, k_change_motive_instance.
  exact (chi_right_change_comparison_typed [] Γ sign side E X p T u W t z m k r d0 _ checked signature prefix
    k_typed r_formed r_typed d0_typed unit_typed').
Qed.

Local Lemma normalize_key_template : derivable [] (j_tm Γ change_k (eqm W (gen R 0) F G)).
Proof.
  assert (checked : definitions_ok []) by constructor.
  destruct normalization_key_premises as (A_formed & k_typed & M_typed & κ_typed).
  assert (gap : side_holds (s_gap Eq (gap_at side) A)) by (unfold A, chi_right_base_type; apply right_arrow_eq_gap).
  set (body := k_change_motive sign side E X p T u W t z m k r).
  set (point := k_change_refl sign side E X p T u W t z m k r).
  pose proof (equality_path_contraction [] Γ true (gap_at side) A k A_formed k_typed gap) as contract.
  destruct (equality_telescope_formation [] Γ true (gap_at side) A k _ _ checked contract) as [framed _].
  assert (motive : derivable [] (j_ty (equality_path_frame true (gap_at side) A k ++ Γ) body)).
  { apply (run_at_sound [] 39 55 _ _ framed). destruct sign, side; vm_compute; reflexivity. }
  pose proof key_change_reflexive_typed as refl_point.
  assert (instance : body[^ [κ; M]] = eqm W (gen R 0) F G) by apply k_change_motive_instance.
  rewrite <- instance. unfold change_k, k_change. fold body point A.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.

Local Lemma normalized_top_typed :
  derivable [] (j_tm Γ H (mapT W (gen R 0))) /\ derivable [] (j_tm Γ change_r (eqm W (gen R 0) G H)).
Proof.
  assert (checked : definitions_ok []) by constructor.
  destruct (right_body_variable_fields sign side) as (E_typed & X_typed & p_typed & T_typed & u_typed & t_typed & z_typed & W_typed).
  destruct (right_body_lift_fields sign side) as (prefix & k_typed & r_formed & r_typed).
  destruct (normalization_key_premises) as (_ & _ & M_typed & _).
  destruct (identity_chi_right_structure [] Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  pose proof (chi_right_normalization_data [] Γ sign side E X p T u W t z m k r checked W_typed
    T_typed E_typed X_typed t_typed u_typed p_typed z_typed k_typed r_formed r_typed) as [_ comparison].
  change (derivable [] (j_tm Γ (compare_weighted_map sign side W X a b i unit M k r) (eqT
    (compared_with_weight sign side W X a b i M M) d e))) in comparison.
  assert (higher_formed : derivable [] (j_ty Γ (eqT (C M) d e))).
  { unfold C. rewrite chi_right_comparison_is_weighted. fold a b i M.
    unfold compare_weighted_map, gencoh in comparison.
    apply term_derivation_iff in comparison as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (r_data : derivable [] (j_ty Γ (C M)) /\ derivable [] (j_tm Γ d (C M)) /\ derivable [] (j_tm Γ e (C M))).
  { unfold C in higher_formed |- *. rewrite chi_right_comparison_is_weighted in higher_formed |- *.
    unfold compared_with_weight in higher_formed |- *.
    exact (right_comparison_fields _ _ _ _ _ _ _ _ _ _ _ _ higher_formed). }
  destruct r_data as (new_formed & d_typed & e_typed).
  assert (higher : derivable [] (j_tm Γ (compare_weighted_map sign side W X a b i unit M k r) (eqT (C M) d e))).
  { unfold C. now rewrite chi_right_comparison_is_weighted. }
  split.
  - unfold H, right_canonical. cbv zeta. fold R a b i unit M e.
    exact (chi_right_lift_of_cone_typed [] Γ sign side E X p T u W t z m M e signature prefix M_typed e_typed).
  - exact (chi_right_change_comparison_typed [] Γ sign side E X p T u W t z m M d e _ checked signature prefix
      M_typed new_formed d_typed e_typed higher).
Qed.

Local Lemma normalize_right_generic :
  derivable [] (j_tm Γ (normalize_right_point sign side E X p T u W t z m k r) (eqm W (gen R 0) F H)).
Proof.
  assert (checked : definitions_ok []) by constructor.
  destruct normalized_top_typed as [H_typed top].
  pose proof normalize_key_template as key.
  assert (formed : derivable [] (j_ty Γ (eqm W (gen R 0) F G))).
  { unfold change_k, k_change in key. apply term_derivation_iff in key as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (map_formed & F_typed & G_typed & _).
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] (gen R 0)) map_formed) as (_ & R_typed & Ws).
  pose proof (Forall_inv Ws) as W_typed.
  exact (pair_map_comparison_typed [] Γ W (gen R 0) F G H change_k change_r W_typed R_typed F_typed G_typed H_typed key top).
Qed.
End NormalizeTemplate.

Local Lemma canonical_weighted_map_substitution f sign side W X a b i u M :
  sub f (canonical_weighted_map sign side W X a b i u M) =
  canonical_weighted_map sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f u) (sub f M).
Proof. unfold canonical_weighted_map. now rewrite subst_gencoh. Qed.

Local Lemma chi_base_whisk_identity_substitution f sign side W T E X t u p :
  sub f (ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p) =
  ChiIdentityCancellation.base_whisk_identity sign side (sub f W) (sub f T) (sub f E) (sub f X)
    (sub f t) (sub f u) (sub f p).
Proof. unfold ChiIdentityCancellation.base_whisk_identity. now rewrite subst_gencoh. Qed.

Lemma right_canonical_substitution f sign side E X p T u W t z m :
  sub f (right_canonical sign side E X p T u W t z m) =
  right_canonical sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u)
    (sub f W) (sub f t) (sub f z) (sub f m).
Proof.
  unfold right_canonical at 1. cbv zeta.
  change (lft (sub_sg f (identity_chi_right sign side E X p T u))
    [sub f (canonical_weighted_map sign side W X (chi_right_base_source W T E X t u p) (chi_right_base_target W E X z p)
        (term (ChiIdentityCancellation.base_whisk sign side W T E X t u p)) (ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p)
        (chi_right_image sign side W T E X t u p z m)); sub f (chi_right_image sign side W T E X t u p z m);
      sub f m; sub f z; sub f t; sub f W] 0 = right_canonical sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u)
        (sub f W) (sub f t) (sub f z) (sub f m)).
  rewrite ChiConeAction.identity_R_substitution, canonical_weighted_map_substitution,
    !chi_right_image_substitution, chi_right_base_whisk_substitution, chi_base_whisk_identity_substitution.
  unfold chi_right_base_source, chi_right_base_target. now rewrite !subst_thenm.
Qed.

Definition right_normalization sign side E X p T u W t z m k r :=
  sub (at_ [r; k; m; z; t; W; u; T; p; X; E])
    (normalize_right_point sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).

Theorem right_normalization_typed Σ Γ sign side E X p T u W t z m k r :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_args Γ [r; k; m; z; t; W] (sg_ctx (entries R))) ->
  derivable Σ (j_tm Γ (right_normalization sign side E X p T u W t z m k r)
    (eqm W (gen R 0) (lft R [r; k; m; z; t; W] 0) (right_canonical sign side E X p T u W t z m))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed R args.
  pose proof (derivable_registry_extension [] Σ _ (normalize_right_generic sign side)) as template.
  cbn [app] in template. cbv zeta in template.
  pose proof (right_template_substitution Σ Γ sign side E X p T u [r; k; m; z; t; W]
    E_typed X_typed p_typed T_typed u_typed (term_context _ _ _ _ template) args) as input.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  rewrite subst_eqm in instance.
  change (derivable Σ (j_tm Γ (right_normalization sign side E X p T u W t z m k r)
    (eqm W
      (gen (sub_sg (at_ [r; k; m; z; t; W; u; T; p; X; E]) (identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6))) 0)
      (lft (sub_sg (at_ [r; k; m; z; t; W; u; T; p; X; E]) (identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6))) [r; k; m; z; t; W] 0)
      (sub (at_ [r; k; m; z; t; W; u; T; p; X; E]) (right_canonical sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)))))) in instance.
  rewrite ChiConeAction.identity_R_substitution, right_canonical_substitution in instance.
  exact instance.
Qed.
