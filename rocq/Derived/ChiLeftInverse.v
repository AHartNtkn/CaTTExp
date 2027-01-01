(* The left inverse comparison for χ at an identity lift. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping JudgmentPresentations
  Presupposition ProductProjectionTyping RecordedSignatureSyntax ResidualFormation RunSound
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityCancellation ChiIdentityMaps
  ChiReverseNaturality ChiSourceChange FibrationCommaTyping LastCarrierUnits.
Import ListNotations.
Local Abbreviation v := var.

Definition chain_three_maps W X a b c d p q r :=
  glue (mH W X) [a; b; c; d] [(0, 1, p); (1, 2, q); (2, 3, r)] 0 3.

Local Definition chain_template := chain_three_maps (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition chain_domain := match chain_template with coh D _ _ => D | _ => [] end.
Local Definition chain_codomain := match chain_template with coh _ A _ => A | _ => star end.

Lemma chain_three_maps_typed Σ Γ W X a b c d p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) -> derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ r (eqm W X c d)) ->
  derivable Σ (j_tm Γ (chain_three_maps W X a b c d p q r) (eqm W X a d)).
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

Local Definition left_fields sign side E T u := firstn 3 (entries (identity_chi_left sign side E T u)).
Local Lemma left_carrier_shape sign side E T u :
  Sg Last (left_fields sign side E T u ++ [carrier]) = identity_chi_left sign side E T u.
Proof. unfold left_fields, identity_chi_left. now rewrite ChiSourceChange.left_chi_shape. Qed.

Local Definition chi_left_source_sign sign side E X p T u :=
  let L := identity_chi_left sign side E T u in
  let W := gen L 0 in let t := gen L 1 in let z := gen L 2 in let m := gen L 3 in
  let m' := nth 2 (identity_chi_arguments sign side E X p T u) (v 0) in
  chi_left_change sign side E T u W t z m' m (chi_source_unit sign side W T E t u z m).

Definition chi_identity_left_inverse sign side E X p T u :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen L 0 in let σ := identity_chi_arguments sign side E X p T u in
  let comparison := thenm B (gen R 0) B (identity_chi sign side E X p T u) (identity_chi_reverse sign side E X p T u) in
  chain_three_maps B B comparison (lft L (skipn 2 σ) 0) (lft L (gens L) 0) (id_ob B)
    (chi_then_back_naturality sign side E X p T u)
    (chi_left_source_sign sign side E X p T u)
    (last_first_carrier_unit (left_fields sign side E T u)).

Theorem chi_identity_left_inverse_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen L 0 in let ζ := thenm B (gen R 0) B (identity_chi sign side E X p T u) (identity_chi_reverse sign side E X p T u) in
  derivable Σ (j_tm Γ (chi_identity_left_inverse sign side E X p T u) (eqm B B ζ (id_ob B))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R B ζ.
  set (σ := identity_chi_arguments sign side E X p T u).
  set (t := gen L 1). set (z := gen L 2). set (w := gen L 3). set (w' := nth 2 σ (v 0)).
  destruct (lax_comma_generators_typed Σ Γ sign side T E u checked T_typed E_typed u_typed)
    as (B_typed & t_typed & z_typed & w_typed).
  change (derivable Σ (j_tm Γ B star)) in B_typed.
  change (derivable Σ (j_tm Γ t (mapT B T))) in t_typed.
  change (derivable Σ (j_tm Γ z (mapT B E))) in z_typed.
  change (derivable Σ (j_tm Γ w (arrv sign side B E (thenm B T E t u) z))) in w_typed.
  pose proof (chi_source_unit_typed Σ Γ sign side B T E t u z w checked B_typed T_typed
    E_typed t_typed u_typed z_typed w_typed) as unit.
  set (A := arrv sign side B E (thenm B T E t u) z).
  set (r := chi_source_unit sign side B T E t u z w).
  assert (typed_unit : derivable Σ (j_tm Γ r (eqT A w' w))).
  { unfold A, w', σ. destruct sign, side; exact unit. }
  assert (unit_type : derivable Σ (j_ty Γ (eqT A w' w))).
  { unfold r, chi_source_unit, cancel_identity_action, gencoh in typed_unit.
    apply term_derivation_iff in typed_unit as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (unit_fields : derivable Σ (j_ty Γ A) /\ derivable Σ (j_tm Γ w' A)).
  { destruct sign, side;
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ unit_type) as (formed & first & _);
    now split. }
  destruct unit_fields as [A_formed w'_typed].
  pose proof (chi_left_change_typed Σ Γ sign side E T u B t z w' w r checked E_typed T_typed
    u_typed B_typed t_typed z_typed A_formed w'_typed w_typed typed_unit) as altered.
  cbv zeta in altered. fold L B in altered.
  assert (σ_tail : skipn 2 σ = [w'; z; t; B]) by reflexivity.
  assert (gen_L : gens L = [w; z; t; B]) by (unfold w, z, t, B, L, identity_chi_left; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite <- σ_tail, <- gen_L in altered.
  pose proof (lax_comma_signature_formed Σ Γ sign side T E u checked T_typed E_typed u_typed) as signature.
  change (signature_over Σ Γ Last (entries L)) in signature.
  pose proof (identity_chi_left_operations sign side E T u) as operations.
  assert (shape : Sg Last (left_fields sign side E T u ++ [carrier]) = L) by apply left_carrier_shape.
  assert (last_unit : derivable Σ (j_tm Γ (last_first_carrier_unit (left_fields sign side E T u))
    (eqm B B (lft L (gens L) 0) (id_ob B)))).
  { set (P := Sg Last (left_fields sign side E T u ++ [carrier])).
    pose proof (last_first_carrier_unit_typed (left_fields sign side E T u) Σ Γ checked) as witness.
    change (operation_entries (entries P) -> signature_over Σ Γ Last (entries P) ->
      derivable Σ (j_tm Γ (last_first_carrier_unit (left_fields sign side E T u))
        (eqm (gen P 0) (gen P 0) (lft P (gens P) 0) (id_ob (gen P 0))))) in witness.
    change (P = L) in shape. rewrite shape in witness. now apply witness. }
  pose proof (chi_then_back_naturality_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed
    T_typed u_typed) as comparison.
  cbv zeta in comparison. fold L R B σ ζ in comparison.
  assert (type_comparison : derivable Σ (j_ty Γ (eqm B B ζ (lft L (skipn 2 σ) 0)))).
  { unfold chi_then_back_naturality, LastMapNaturalitySyntax.natural_last_map in comparison.
    apply term_derivation_iff in comparison as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ type_comparison) as [ζ_typed short_typed].
  pose proof (chi_into_left_typed Σ Γ sign side E T u B t z w checked E_typed T_typed u_typed
    B_typed t_typed z_typed w_typed) as full_typed. cbv zeta in full_typed. fold L B in full_typed.
  rewrite <- gen_L in full_typed.
  unfold chi_identity_left_inverse. cbv zeta. fold L R B σ ζ.
  exact (chain_three_maps_typed Σ Γ B B ζ (lft L (skipn 2 σ) 0) (lft L (gens L) 0) (id_ob B) _ _ _
    B_typed B_typed ζ_typed short_typed full_typed (object_identity_typed Σ Γ B B_typed) comparison altered last_unit).
Qed.
