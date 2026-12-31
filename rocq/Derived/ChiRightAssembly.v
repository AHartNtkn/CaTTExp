(* The right inverse comparison for χ at an identity lift. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LiftCarrierFormation Presupposition ProductProjectionTyping
  RecordedSignatureSyntax SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiForwardNaturality ChiIdentityMaps
  ChiLeftInverse ChiRightLiftChanges LastCarrierUnits LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition right_fields R := firstn 5 (entries R).
Local Lemma right_carrier_shape sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in Sg Last (right_fields R ++ [carrier]) = R.
Proof. unfold right_fields; destruct sign, side; reflexivity. Qed.

Definition chi_identity_right_comparison sign side E X p T u pointwise :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen R 0 in
  let composite := thenm B (gen L 0) B (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u) in
  chain_three_maps B B composite (chi_into_right sign side E X p T u B (gen R 1) (gen R 2) (gen R 3))
    (lft R (gens R) 0) (id_ob B) (back_then_chi_naturality sign side E X p T u) pointwise
    (last_first_carrier_unit (right_fields R)).

Theorem chi_identity_right_comparison_typed Σ Γ sign side E X p T u pointwise :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen R 0 in
  let composite := thenm B (gen L 0) B (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u) in
  let cone_image := chi_into_right sign side E X p T u B (gen R 1) (gen R 2) (gen R 3) in
  derivable Σ (j_tm Γ pointwise (eqm B B cone_image (lft R (gens R) 0))) ->
  derivable Σ (j_tm Γ (chi_identity_right_comparison sign side E X p T u pointwise) (eqm B B composite (id_ob B))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R B composite cone_image typed_pointwise.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  fold R in signature.
  assert (shape : Sg Last (right_fields R ++ [carrier]) = R) by apply right_carrier_shape.
  pose proof (generated_structure_typed Σ Γ Last (entries R) signature) as points.
  assert (eta : Sg Last (entries R) = R) by apply identity_chi_right_eta.
  rewrite eta in points.
  assert (binding : nth_error (sg_ctx (entries R)) 5 = Some star) by (unfold R; destruct sign, side; reflexivity).
  pose proof (typed_argument_at _ _ _ _ _ _ points binding) as B_typed.
  assert (g : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0]) by apply identity_chi_right_gens.
  rewrite g in B_typed. change (derivable Σ (j_tm Γ B star)) in B_typed.
  pose proof (last_first_carrier_lift_typed (right_fields R) Σ Γ (gens R)) as inferred_self.
  change (signature_over Σ Γ Last (entries (Sg Last (right_fields R ++ [carrier]))) ->
    derivable Σ (j_args Γ (gens R) (sg_ctx (entries (Sg Last (right_fields R ++ [carrier]))))) ->
    derivable Σ (j_tm Γ (lft (Sg Last (right_fields R ++ [carrier])) (gens R) 0)
      (mapT (nth (total entry_size (right_fields R)) (gens R) (v 0)) (gen (Sg Last (right_fields R ++ [carrier])) 0))))
    in inferred_self.
  rewrite shape in inferred_self. specialize (inferred_self signature points).
  assert (width : total entry_size (right_fields R) = 5) by (unfold right_fields, R; destruct sign, side; reflexivity).
  assert (head : nth (total entry_size (right_fields R)) (gens R) (v 0) = B) by (rewrite width, g; reflexivity).
  rewrite head in inferred_self.
  change (derivable Σ (j_tm Γ (lft R (gens R) 0) (mapT B B))) in inferred_self.
  pose proof (last_first_carrier_unit_typed (right_fields R) Σ Γ checked) as unit.
  change (operation_entries (entries (Sg Last (right_fields R ++ [carrier]))) ->
    signature_over Σ Γ Last (entries (Sg Last (right_fields R ++ [carrier]))) ->
    derivable Σ (j_tm Γ (last_first_carrier_unit (right_fields R))
      (eqm (gen (Sg Last (right_fields R ++ [carrier])) 0) (gen (Sg Last (right_fields R ++ [carrier])) 0)
      (lft (Sg Last (right_fields R ++ [carrier])) (gens (Sg Last (right_fields R ++ [carrier]))) 0)
      (id_ob (gen (Sg Last (right_fields R ++ [carrier])) 0))))) in unit.
  rewrite shape in unit.
  specialize (unit (identity_chi_right_operations sign side E X p T u) signature).
  pose proof (back_then_chi_naturality_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed
    T_typed u_typed) as natural.
  cbv zeta in natural. fold R L B composite cone_image in natural.
  assert (formed : derivable Σ (j_ty Γ (eqm B B composite cone_image))).
  { unfold back_then_chi_naturality, chi_left_lift_naturality, natural_last_map in natural.
    apply term_derivation_iff in natural as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [composite_typed image_typed].
  unfold chi_identity_right_comparison. cbv zeta. fold L R B composite cone_image.
  exact (chain_three_maps_typed Σ Γ B B composite cone_image (lft R (gens R) 0) (id_ob B) _ _ _
    B_typed B_typed composite_typed image_typed inferred_self (object_identity_typed Σ Γ B B_typed)
    natural typed_pointwise unit).
Qed.
