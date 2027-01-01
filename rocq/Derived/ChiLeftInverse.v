From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierSourceFormation ConeSubstitution FibrationSubstitution
  JudgmentPresentations LiftCarrierFormation LiftRenaming MorphismTelescopeFormation
  OrdinaryMorphismFormation Presupposition RecordedSignatureSyntax RenamingSound RuleWidths
  SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming CoherenceSound
  ContractionReflexivityTyping ProductProjectionTyping ResidualFormation RunSound.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityMaps ChiSourceChange FibrationCommaTyping
  LastCarrierUnits LastMapNaturality ChiIdentityCancellation.

Section ChiReverseNaturalityProofs.
(* The composite of χ with its proposed reverse is a lift of the shortened cone. *)
Import ListNotations.
Local Abbreviation v := var.

Local Definition reverse_body L := lft (wk_sg 6 L) [v 2; v 3; v 4; v 5] 0.

Local Lemma reverse_body_at L s :
  length s = 6 -> (reverse_body L)[! s] = lft L (skipn 2 s) 0.
Proof.
  intro width. unfold reverse_body.
  change (lft (sub_sg (at_ s) (wk_sg 6 L))
    [(v 2)[! s]; (v 3)[! s]; (v 4)[! s]; (v 5)[! s]] 0 = lft L (skipn 2 s) 0).
  assert (same : sub_sg (at_ s) (wk_sg 6 L) = L).
  { pose proof (instantiate_weakened_telescope_term 6 s (gen L 0) width) as eq.
    change (gen (sub_sg (at_ s) (wk_sg 6 L)) 0 = gen L 0) in eq. now injection eq. }
  rewrite same.
  destruct s as [|s0 [|s1 [|s2 [|s3 [|s4 [|s5 [|extra tail]]]]]]]; try discriminate width.
  reflexivity.
Qed.

Local Lemma into_L_from_args Σ Γ sign side E T u s :
  let L := identity_chi_left sign side E T u in
  signature_over Σ Γ Last (entries L) ->
  derivable Σ (j_args Γ s (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ (lft L s 0) (mapT (nth 3 s (v 0)) (gen L 0))).
Proof.
  cbv zeta. unfold identity_chi_left. rewrite ChiSourceChange.left_chi_shape.
  intros signed args.
  lazymatch goal with
  | |- derivable _ (j_tm _ (lft (Sg Last (?a :: ?b :: ?c :: [carrier])) _ _) _) =>
      exact (last_first_carrier_lift_typed [a; b; c] Σ Γ s signed args)
  end.
Qed.

Local Lemma width_R sign side E X p T u : sg_size (identity_chi_right sign side E X p T u) = 6.
Proof. exact (Logic.proj1 (identity_chi_right_widths sign side E X p T u)). Qed.

Local Lemma width_R_mor sign side E X p T u : sg_mor (identity_chi_right sign side E X p T u) = 6.
Proof. exact (Logic.proj2 (identity_chi_right_widths sign side E X p T u)). Qed.

Local Lemma reverse_body_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let Δ := sg_ctx (entries R) ++ Γ in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_tm Δ (reverse_body L) (mapT (v 5) (wk 6 (gen L 0)))).
Proof.
  intros checked E_typed T_typed u_typed L R Δ formed.
  assert (size : length (sg_ctx (entries R)) = 6) by (rewrite sg_ctx_length; apply width_R).
  pose proof (weaken_typed_term_aligned Σ Γ (sg_ctx (entries R)) _ _ checked formed E_typed) as e.
  pose proof (weaken_typed_term_aligned Σ Γ (sg_ctx (entries R)) _ _ checked formed T_typed) as t.
  pose proof (weaken_typed_term_aligned Σ Γ (sg_ctx (entries R)) _ _ checked formed u_typed) as f.
  rewrite size in e, t, f. fold Δ in e, t, f.
  pose proof (lax_comma_signature_formed Σ Δ sign side (wk 6 T) (wk 6 E) (wk 6 u) checked t e f) as signed.
  set (P := identity_chi_left sign side (wk 6 E) (wk 6 T) (wk 6 u)).
  change (signature_over Σ Δ Last (entries P)) in signed.
  assert (sig_image : wk_sg 6 L = P).
  { unfold L, P, identity_chi_left. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  pose proof (variables_of_weakened_telescope Σ Γ (sg_ctx (entries R)) [] formed) as values.
  change (derivable Σ (j_args Δ (vs 0 (length (sg_ctx (entries R))))
    (sub_ctx (shift_variables (length (sg_ctx (entries R)))) (sg_ctx (entries R))))) in values.
  pose proof (identity_chi_right_context sign side E X p T u) as display.
  cbv zeta in display. fold R L in display.
  rewrite size, display in values.
  change (vs 0 6) with [v 0; v 1; v 2; v 3; v 4; v 5] in values.
  apply arguments_ext_iff in values as [values _]. apply arguments_ext_iff in values as [values _].
  assert (left_values : derivable Σ (j_args Δ [v 2; v 3; v 4; v 5] (sg_ctx (entries P)))).
  { rewrite <- sig_image.
    change (derivable Σ (j_args Δ [v 2; v 3; v 4; v 5] (sg_ctx (entries (wk_sg 6 (Sg Last (entries L))))))).
    now rewrite weakened_operation_signature_context by apply identity_chi_left_operations. }
  unfold reverse_body. rewrite sig_image.
  change (wk 6 (gen L 0)) with (gen (wk_sg 6 L) 0). rewrite sig_image.
  exact (into_L_from_args Σ Δ sign side (wk 6 E) (wk 6 T) (wk 6 u) _ signed left_values).
Qed.

Definition chi_then_back_naturality sign side E X p T u :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let σ := identity_chi_arguments sign side E X p T u in
  natural_last_map R σ (gens R) (lifts R σ 6) (gen L 0) (reverse_body L).

Theorem chi_then_back_naturality_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let σ := identity_chi_arguments sign side E X p T u in
  derivable Σ (j_tm Γ (chi_then_back_naturality sign side E X p T u)
    (eqm (gen L 0) (gen L 0)
      (thenm (gen L 0) (gen R 0) (gen L 0)
        (identity_chi sign side E X p T u) (identity_chi_reverse sign side E X p T u))
      (lft L (skipn 2 σ) 0))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R σ.
  assert (R_width : sg_size R = 6) by apply width_R.
  assert (R_mor : sg_mor R = 6) by apply width_R_mor.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signed args]. fold R in signed, args. fold σ in args.
  pose proof (identity_chi_right_operations sign side E X p T u) as operation.
  assert (Rη : Sg Last (entries R) = R) by apply identity_chi_right_direction.
  destruct (last_operation_lift_morphism Σ Γ (entries R) σ checked operation signed args)
    as (contract & frame & morphism).
  rewrite Rη in contract, frame, morphism. rewrite R_mor in morphism.
  pose proof (lax_comma_signature_formed Σ Γ sign side T E u checked T_typed E_typed u_typed) as left_formed.
  change (signature_over Σ Γ Last (entries L)) in left_formed.
  pose proof (lax_comma_generators_typed Σ Γ sign side T E u checked T_typed E_typed u_typed)
    as (L_typed & _). change (derivable Σ (j_tm Γ (gen L 0) star)) in L_typed.
  assert (σ_width : length σ = 6) by (rewrite (arguments_length _ _ _ _ args), sg_ctx_length; apply width_R).
  assert (σ_left : derivable Σ (j_args Γ (skipn 2 σ) (sg_ctx (entries L)))).
  { pose proof (identity_chi_right_context sign side E X p T u) as display.
    cbv zeta in display. fold R L in display. rewrite display in args.
    destruct σ as [|r [|k σ]]; try discriminate σ_width.
    apply arguments_ext_iff in args as [args _]. now apply arguments_ext_iff in args as [args _]. }
  pose proof (into_L_from_args Σ Γ sign side E T u _ left_formed σ_left) as source.
  change (derivable Σ (j_tm Γ (lft L (skipn 2 σ) 0) (mapT (nth 5 σ (v 0)) (gen L 0)))) in source.
  assert (source_carrier : nth 5 σ (v 0) = gen L 0) by (unfold σ; reflexivity).
  rewrite source_carrier in source.
  pose proof (morphism_frame_context Σ Γ R σ frame) as carrier_frame.
  pose proof (reverse_body_typed Σ Γ sign side E X p T u checked E_typed T_typed u_typed carrier_frame) as body.
  set (Δ := morphism_frame R σ ++ Γ).
  set (M := mor_ctx (wk_sg (sg_size R) R) (wks (sg_size R) σ) (vs 0 (sg_size R))
    (wks (sg_size R) (one_mor Last (entries R) σ))).
  assert (M_size : length M = 6).
  { unfold M. now rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length, R_mor. }
  assert (frame_view : M ++ sg_ctx (entries R) ++ Γ = Δ).
  { pose proof (f_equal dir_of Rη) as direction.
    change (Last = dir_of R) in direction.
    now unfold Δ, morphism_frame, M; rewrite <- direction, <- app_assoc. }
  pose proof frame as extended. change (derivable Σ (j_ctx Δ)) in extended.
  rewrite <- frame_view in extended.
  change (derivable Σ (j_tm (sg_ctx (entries R) ++ Γ) (reverse_body L) (mapT (v 5) (wk 6 (gen L 0))))) in body.
  pose proof (weaken_typed_term_aligned Σ (sg_ctx (entries R) ++ Γ) M _ _ checked extended body) as full_body.
  rewrite frame_view, M_size in full_body.
  change (derivable Σ (j_tm Δ (wk 6 (reverse_body L)) (mapT (v 11) (wk 6 (wk 6 (gen L 0)))))) in full_body.
  rewrite wk_add in full_body.
  assert (target_carrier : derivable Σ (j_tm Δ (v 11) star)).
  { change (derivable Σ (j_tm Δ (v 11) (wk_ty 12 star))). apply variable_derivable; [exact frame|].
    rewrite <- frame_view, nth_error_app2 by (rewrite M_size; lia).
    rewrite M_size.
    rewrite nth_error_app1 by (rewrite sg_ctx_length; change (5 < sg_size R); lia).
    unfold R. destruct sign, side; reflexivity. }
  assert (h_frame : derivable Σ (j_tm Δ (v 5) (mapT (wk 12 (gen L 0)) (v 11)))).
  { replace (mapT (wk 12 (gen L 0)) (v 11)) with (wk_ty 6 (mapT (wk 6 (gen L 0)) (v 5))).
    2: { change (mapT (wk 6 (wk 6 (gen L 0))) (v 11) = mapT (wk 12 (gen L 0)) (v 11)).
      now rewrite SourceSubstitution.wk_add. }
    apply variable_derivable; [exact frame|]. rewrite <- frame_view. rewrite nth_error_app1 by (rewrite M_size; lia).
    unfold M. rewrite R_width.
    set (Q := wk_sg 6 R).
    set (tail := firstn 5 (entries Q)).
    assert (computed : Q = Sg Last (tail ++ [carrier])) by (unfold Q, tail, R; destruct sign, side; reflexivity).
    assert (count_mor : total mor_size tail = 5) by (unfold tail, Q, R; destruct sign, side; reflexivity).
    assert (count_ty : total entry_size tail = 5) by (unfold tail, Q, R; destruct sign, side; reflexivity).
    pose proof (CarrierSourceFormation.mor_ctx_carrier_binding Last tail [] (wks 6 σ) (vs 0 6)
      (wks 6 (one_mor Last (entries R) σ))) as binding.
    cbv zeta in binding. cbn [total] in binding.
    rewrite <- computed, count_mor, count_ty in binding.
    rewrite !(map_ext (wk 0) (fun t => t)), !map_id in binding by apply wk_zero.
    rewrite binding.
    assert (left_endpoint : nth 5 (wks 6 σ) (v 0) = wk 6 (nth 5 σ (v 0))).
    { unfold wks. rewrite (@nth_indep tm _ 5 (v 0) (wk 6 (v 0))) by (rewrite length_map, σ_width; lia).
      now rewrite map_nth. }
    now rewrite left_endpoint, source_carrier. }
  assert (source_F : derivable Σ (j_tm Γ ((reverse_body L)[! σ]) (mapT (gen L 0) (gen L 0)))).
  { now rewrite reverse_body_at. }
  assert (applied : derivable Σ (j_tm Γ (chi_then_back_naturality sign side E X p T u)
    (eqm (gen L 0) (gen L 0)
      (thenm (gen L 0) (gen R 0) (gen L 0) (lft R σ 0) ((reverse_body L)[! gens R]))
      ((reverse_body L)[! σ])))).
  { unfold chi_then_back_naturality. fold L R σ.
    pose proof (natural_last_map_typed Σ Γ R σ (gens R) (lifts R σ 6) (gen L 0) (reverse_body L)
      checked) as natural.
    unfold LastMapNaturalitySyntax.first_structure, LastMapNaturalitySyntax.first_morphism, LastMapNaturalitySyntax.natural_width in natural.
    rewrite R_width, R_mor, LiftRenaming.gens_length, R_width, LiftRenaming.lifts_length in natural.
    assert (source_index : nth (6 - 1) σ (v 0) = gen L 0) by exact source_carrier.
    assert (target_index : nth (6 - 1) (gens R) (v 0) = gen R 0)
      by (unfold gens; rewrite R_width; reflexivity).
    assert (lift_index : nth (6 - 1) (lifts R σ 6) (v 0) = lft R σ 0) by reflexivity.
    rewrite source_index, target_index, lift_index in natural.
    apply natural; try assumption; try lia.
    unfold R, σ, L. destruct sign, side; reflexivity. }
  rewrite (reverse_body_at L σ σ_width) in applied.
  rewrite (reverse_body_at L (gens R)) in applied by now rewrite LiftRenaming.gens_length, R_width.
  assert (reverse_at_generators :
    lft L (skipn 2 (gens R)) 0 = identity_chi_reverse sign side E X p T u).
  { unfold gens. now rewrite R_width. }
  rewrite reverse_at_generators in applied.
  rewrite identity_chi_is_lift. exact applied.
Qed.
End ChiReverseNaturalityProofs.

Section ChiLeftInverseProofs.
(* The left inverse comparison for χ at an identity lift. *)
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
End ChiLeftInverseProofs.
