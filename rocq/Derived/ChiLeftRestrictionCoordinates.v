From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require FibrationSubstitution.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Facts Require LiftCarrierFormation.
From CaTTExp.Facts Require MorphismTelescopeFormation.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RenamingSound.
From CaTTExp.Facts Require SourceSubstitution.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Facts Require RuleWidths.
From CaTTExp.Facts Require RecordedSignatureSyntax.
From CaTTExp.Facts Require UnaryMapEquations.
From CaTTExp.Derived Require ChiConeStructures.
From CaTTExp.Derived Require ChiLeftCoordinates.
From CaTTExp.Derived Require ChiLeftInverse.
From CaTTExp.Derived Require ChiLeftRestriction.
From CaTTExp.Derived Require ChiLeftRestrictionNaturality.
From CaTTExp.Derived Require ChiRestrictionEquation.
From CaTTExp.Derived Require ChiForwardNaturality.
From CaTTExp.Derived Require ChiSourceChange.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require LastMapNaturality.
From CaTTExp.Derived Require LastRelativeEquationAction.
From CaTTExp.Derived Require LastRelativeMapEquations.
From CaTTExp.Derived Require LastRelativeMapNaturality.
From CaTTExp.Facts Require ContractionReflexivity.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require SelfPullSupportingCoherences.
From CaTTExp.Facts Require EqualityTelescopeFormation.
From CaTTExp.Facts Require InverseResidualSubstitution.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require PullbackConeCenterComputation.
From CaTTExp.Facts Require SphereBridgeTyping.
From CaTTExp.Facts Require TypedRenaming.
From CaTTExp.Facts Require UnaryArrowTransport.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Derived Require ChiLeftCanonicalCoordinate.
From CaTTExp.Derived Require ChiPostMapPasting.
From CaTTExp.Derived Require ChiPostMapTriple.
From CaTTExp.Derived Require ChiRightCoordinatePostcomposition.
From Stdlib Require Lia.
From CaTTExp.Facts Require FamilyPullbackCommaTyping.
From CaTTExp.Facts Require FibrationPremiseTyping.
From CaTTExp.Derived Require FamilyChiTriangleCoordinates.
From CaTTExp.Derived Require FamilyChiTriangleArrows.

Module ChiLeftRestrictionCoordinateNaturality.
(* Project left restriction naturality to the first cone coordinate. *)
Import Judgments.
Import ConeSubstitution FibrationCommaFormation FibrationSubstitution JudgmentPresentations LiftCarrierFormation MorphismTelescopeFormation PasteSubstitution Presupposition RenamingSound SourceSubstitution TermFormation ProductProjectionTyping RuleWidths RecordedSignatureSyntax UnaryMapEquations.
Import ChiConeStructures ChiLeftCoordinates ChiLeftInverse ChiLeftRestriction ChiLeftRestrictionNaturality ChiRestrictionEquation ChiForwardNaturality ChiSourceChange FibrationCommaTyping LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Restriction.
Context (variance : sign) (side : side) (E T a V h : tm).
Local Abbreviation J := (restricted_chi_left variance side E T a V h).
Local Abbreviation L := (Lsg variance side T E a).
Local Definition frame := sg_ctx (entries J).
Local Abbreviation body := (ChiLeftRestrictionNaturality.body variance side E T a V h).
Definition coordinate := thenm (v 3) (wk 4 V) (wk 4 T) (v 2) (wk 4 h).
Definition point_equation W t z m :=
  left_coordinate_beta variance side E T a true W (thenm W V T t h) z
    (restrict_m variance side E T a V h W t z m).
Local Definition equation :=
  left_coordinate_beta variance side (wk 4 E) (wk 4 T) (wk 4 a) true (v 3) coordinate (v 1)
    (restrict_m variance side (wk 4 E) (wk 4 T) (wk 4 a) (wk 4 V) (wk 4 h) (v 3) (v 2) (v 1) (v 0)).

Lemma widths : sg_size J = 4 /\ sg_mor J = 4.
Proof. unfold restricted_chi_left. rewrite ChiSourceChange.left_chi_shape. split; reflexivity. Qed.

Lemma coordinate_at W t z m :
  coordinate[! [m;z;t;W]] = thenm W V T t h.
Proof. unfold coordinate. rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk. Qed.

Local Lemma equation_at W t z m :
  equation[! [m;z;t;W]] = point_equation W t z m.
Proof.
  unfold equation, point_equation, left_coordinate_beta.
  rewrite FibrationCommaFormation.first_beta_substitution by reflexivity.
  cbn [sub_args map]; rewrite restrict_m_substitution, coordinate_at.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition chi_left_restriction_coordinate_naturality W t z m :=
  let args := [m;z;t;W] in
  natural_last_map_equation J args (gen L 0) T (gen L 1) body coordinate equation (gens J) (lifts J args 4).
Definition chi_left_restriction_coordinate_naturality_type W t z m :=
  let args := [m;z;t;W] in
  relative_map_equation_naturality_type W (gen J 0) (gen L 0) T (lft J args 0) (gen L 1)
    (chi_left_restricted_lift variance side E T a V h W t z m)
    (chi_left_restriction variance side E T a V h)
    (thenm W V T t h) (thenm (gen J 0) V T (gen J 1) h)
    (point_equation W t z m) (point_equation (gen J 0) (gen J 1) (gen J 2) (gen J 3))
    (chi_left_restriction_naturality variance side E T a V h W t z m)
    (natural_last_map J args (gens J) (lifts J args 4) T coordinate).
Local Lemma framed_equation Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) coordinate (mapT (v 3) (wk 4 T))) /\
  derivable Sigma (j_tm (frame ++ Gamma) equation
    (eqm (v 3) (wk 4 T) (thenm (v 3) (wk 4 (gen L 0)) (wk 4 T) body (wk 4 (gen L 1))) coordinate)).
Proof.
  intros registry E_type T_type a_type V_type h_type formed.
  assert (width : length frame = 4) by (unfold frame; rewrite sg_ctx_length; exact (Logic.proj1 widths)).
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma frame t A registry formed typed) as weaken.
  rewrite width in weaken.
  pose proof (weaken _ _ E_type) as E_w.
  pose proof (weaken _ _ T_type) as T_w.
  pose proof (weaken _ _ a_type) as a_w.
  pose proof (weaken _ _ V_type) as V_w.
  pose proof (weaken _ _ h_type) as h_w.
  pose proof (variables_of_weakened_telescope Sigma Gamma frame [] formed) as values.
  change (derivable Sigma (j_args (frame ++ Gamma) (vs 0 (length frame))
    (sub_ctx (shift_variables (length frame)) frame))) in values.
  rewrite width in values.
  assert (shape : Sg Last (entries J) = J)
    by (unfold restricted_chi_left; now rewrite ChiSourceChange.left_chi_shape).
  unfold frame at 2 in values.
  rewrite <- (weakened_operation_signature_context Last 4 (entries J)) in values
    by (unfold restricted_chi_left; apply identity_chi_left_operations).
  rewrite shape in values.
  assert (J_wk : wk_sg 4 J = restricted_chi_left variance side (wk 4 E) (wk 4 T) (wk 4 a) (wk 4 V) (wk 4 h)).
  { unfold restricted_chi_left. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution, subst_thenm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  rewrite J_wk in values.
  destruct (read_left_cone Sigma (frame ++ Gamma) variance side (wk 4 E) (wk 4 V)
    (thenm (wk 4 V) (wk 4 T) (wk 4 E) (wk 4 h) (wk 4 a)) (v 3) (v 2) (v 1) (v 0) values)
    as (carrier & coord & _).
  split.
  - exact (thenm_typed Sigma (frame ++ Gamma) (v 3) (wk 4 V) (wk 4 T) (v 2) (wk 4 h)
      carrier V_w T_w coord h_w).
  - assert (L_wk : wk_sg 4 L = Lsg variance side (wk 4 T) (wk 4 E) (wk 4 a)).
    { rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution.
      now rewrite <- !SourceSubstitution.wk_as_sub. }
    pose proof (ChiLeftRestrictionNaturality.body_typed Sigma Gamma variance side E T a V h registry
      E_type T_type a_type V_type h_type formed) as typed_body.
    change (derivable Sigma (j_tm (frame ++ Gamma) body (mapT (v 3) (gen (wk_sg 4 L) 0)))) in typed_body.
    rewrite L_wk in typed_body.
    change (wk 4 (gen L 0)) with (gen (wk_sg 4 L) 0).
    change (wk 4 (gen L 1)) with (gen (wk_sg 4 L) 1).
    rewrite L_wk. unfold equation.
    exact (Logic.proj1 (left_lift_coordinate_pair_typed variance side (wk 4 E) (wk 4 T) (wk 4 a)
      Sigma (frame ++ Gamma) (v 3) coordinate (v 1) _ registry T_w E_w a_w typed_body)).
Qed.

Theorem chi_left_restriction_coordinate_naturality_typed Sigma Gamma W t z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [m;z;t;W] frame) ->
  derivable Sigma (j_tm Gamma (chi_left_restriction_coordinate_naturality W t z m)
    (chi_left_restriction_coordinate_naturality_type W t z m)).
Proof.
  intros registry E_type T_type a_type V_type h_type fields.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  pose proof (lax_comma_signature_formed Sigma Gamma variance side V E (thenm V T E h a)
    registry V_type E_type endpoint_type) as signed.
  change (signature_over Sigma Gamma Last (entries J)) in signed.
  pose proof (Logic.proj1 (signature_over_iff _ _ _ _) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (lax_comma_generators_typed Sigma Gamma variance side T E a registry T_type E_type a_type)
    as (L_type & projection_type & _).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h a) W t z m fields)
    as (W_type & t_type & _).
  assert (point_F : derivable Sigma (j_tm Gamma (body[! [m;z;t;W]]) (mapT W (gen L 0)))).
  { rewrite ChiLeftRestrictionNaturality.body_at.
    exact (ChiLeftRestrictionNaturality.restricted_lift_typed Sigma Gamma variance side E T a V h W t z m
      registry E_type T_type a_type V_type h_type fields). }
  assert (point_G : derivable Sigma (j_tm Gamma (coordinate[! [m;z;t;W]]) (mapT W T))).
  { rewrite coordinate_at. exact (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type). }
  destruct (framed_equation Sigma Gamma registry E_type T_type a_type V_type h_type formed)
    as (coordinate_type & equation_type).
  set (later := ChiLeftInverse.left_fields variance side E V (thenm V T E h a)).
  assert (shape : Sg Last (later ++ [carrier]) = J) by apply ChiLeftInverse.left_carrier_shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma [m;z;t;W]
    (gen L 0) T (gen L 1) body coordinate equation registry) as naturality.
  cbv zeta in naturality. rewrite shape in naturality.
  destruct widths as (size & mor). rewrite size, mor in naturality.
  pose proof (naturality (identity_chi_left_operations variance side E V (thenm V T E h a)) signed
    fields L_type T_type projection_type point_F point_G
    (ChiLeftRestrictionNaturality.body_typed Sigma Gamma variance side E T a V h registry
      E_type T_type a_type V_type h_type formed) coordinate_type equation_type) as comparison.
  fold (chi_left_restriction_coordinate_naturality W t z m) in comparison.
  assert (generators : gens J = [gen J 3;gen J 2;gen J 1;gen J 0]) by (unfold gens; now rewrite size).
  unfold chi_left_restriction_coordinate_naturality_type; cbv zeta.
  rewrite ChiLeftRestrictionNaturality.body_at, coordinate_at, equation_at in comparison.
  rewrite generators in comparison.
  rewrite ChiLeftRestrictionNaturality.body_at, coordinate_at, equation_at in comparison.
  exact comparison.
Qed.
End Restriction.
End ChiLeftRestrictionCoordinateNaturality.

Module ChiLeftRestrictionCoordinatePostcomposition.
(* Identify the natural posted coordinate with the canonical first projection. *)
Import Judgments.
Import ContractionReflexivity ContractionReflexivityTyping SelfPullSupportingCoherences EqualityTelescopeFormation ConeSubstitution FibrationCommaFormation InverseResidualSubstitution JudgmentPresentations Presupposition ResidualFormation ResultTypeFormation ProductProjectionTyping PullbackConeCenterComputation RenamingSound RuleWidths SphereBridgeTyping SourceSubstitution TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations PullbackConeComparison.
Import ChiConeStructures ChiForwardNaturality ChiLeftCanonicalCoordinate ChiLeftCoordinates ChiLeftInverse ChiLeftRestriction ChiLeftRestrictionNaturality ChiPostMapPasting ChiPostMapTriple ChiRightCoordinatePostcomposition ChiSourceChange FibrationCommaTyping LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations LastRelativeMapNaturality.
Import ChiLeftRestrictionCoordinateNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Post.
Context (variance : sign) (side : side) (E T a V h W t z m : tm).
Local Abbreviation J := (restricted_chi_left variance side E T a V h).
Local Abbreviation U := (gen J 0).
Local Abbreviation q := (gen J 1).
Local Abbreviation args := [m;z;t;W].
Local Abbreviation k := (lft J args 0).
Local Abbreviation coordinate := (ChiLeftRestrictionCoordinateNaturality.coordinate T V h).
Local Abbreviation frame := (sg_ctx (entries J)).
Local Definition identity := reflT (mapT (v 3) (wk 4 T)) coordinate.
Local Definition relative :=
  natural_last_map_equation J args V T h (v 2) coordinate identity (gens J) (lifts J args 4).
Local Definition original := natural_last_map J args (gens J) (lifts J args 4) V (v 2).
Local Definition posted := natural_last_map J args (gens J) (lifts J args 4) T coordinate.
Local Definition canonical := left_coordinate_beta variance side E V (thenm V T E h a) true W t z m.
Local Definition middle := thenm W V T (thenm W U V k q) h.
Local Definition start := thenm W U T k (thenm U V T q h).
Local Definition finish := thenm W V T t h.
Local Definition rebracket := reverse_map_equality W T middle start (assoc3 W U V T k q h).
Local Definition post e := PullbackEndpointProjectionPasting.post_path W V T h (thenm W U V k q) t e.
Local Definition normalized := post_chi_coordinate W U V T k q h t.
Local Definition raw := ChiRightCoordinatePostcomposition.extract W U V T k q h t original posted relative.
Local Definition canonical_compare :=
  left_canonical_coordinate_comparison variance side E V (thenm V T E h a) W t z m.
Local Definition normalize := chi_map_paste_congruence W T start middle finish rebracket rebracket
  (post original) (post canonical) (reflT (eqm W T start middle) rebracket)
  (PullbackConeCenterComputation.post_equation W V T h (thenm W U V k q) t original canonical canonical_compare).

Definition chi_left_restriction_coordinate_postcomposition :=
  PullbackConeComparison.square_chain W T start finish posted (normalized original) (normalized canonical) raw normalize.
Definition chi_left_restriction_coordinate_postcomposition_type :=
  eqq W T start finish posted (normalized canonical).

Local Lemma identity_at carrier f z' m' :
  identity[! [m';z';f;carrier]] = reflT (mapT carrier T) (thenm carrier V T f h).
Proof.
  unfold identity, mapT. rewrite subst_reflT, InverseResidualSubstitution.subst_maps,
    ChiLeftRestrictionCoordinateNaturality.coordinate_at.
  now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma coordinate_in_frame Sigma Gamma :
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (v 3) star) /\
  derivable Sigma (j_tm (frame ++ Gamma) (v 2) (mapT (v 3) (wk 4 V))).
Proof.
  intro formed. split.
  - change star with (wk_ty 4 star).
    apply variable_derivable; [exact formed|].
    unfold restricted_chi_left. rewrite ChiSourceChange.left_chi_shape. reflexivity.
  - replace (wk 4 V) with (wk 3 (wk 1 V)) by now rewrite wk_add.
    change (derivable Sigma (j_tm (frame ++ Gamma) (v 2) (wk_ty 3 (mapT (v 0) (wk 1 V))))).
    apply variable_derivable; [exact formed|].
    unfold restricted_chi_left. rewrite ChiSourceChange.left_chi_shape. reflexivity.
Qed.

Local Lemma normalize_postcomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) -> derivable Sigma (j_tm Gamma q (mapT U V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma original (eqm W V (thenm W U V k q) t)) ->
  derivable Sigma (j_tm Gamma canonical (eqm W V (thenm W U V k q) t)) ->
  derivable Sigma (j_tm Gamma posted (eqm W T start finish)) ->
  derivable Sigma (j_tm Gamma canonical_compare (eqq W V (thenm W U V k q) t original canonical)) ->
  derivable Sigma (j_tm Gamma raw (eqq W T start finish posted (normalized original))) ->
  derivable Sigma (j_tm Gamma chi_left_restriction_coordinate_postcomposition
    chi_left_restriction_coordinate_postcomposition_type).
Proof.
  intros registry W_type U_type V_type T_type k_type q_type h_type t_type original_type canonical_type
    posted_type compare_canonical raw_type.
  pose proof (thenm_typed Sigma Gamma W U V k q W_type U_type V_type k_type q_type) as projection.
  pose proof (thenm_typed Sigma Gamma U V T q h U_type V_type T_type q_type h_type) as qh_type.
  pose proof (thenm_typed Sigma Gamma W U T k (thenm U V T q h) W_type U_type T_type k_type qh_type) as start_type.
  pose proof (thenm_typed Sigma Gamma W V T (thenm W U V k q) h W_type V_type T_type projection h_type) as middle_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as finish_type.
  pose proof (assoc3_typed Sigma Gamma W U V T k q h W_type U_type V_type T_type k_type q_type h_type) as associator.
  pose proof (reverse_map_equality_typed Sigma Gamma W T middle start _
    W_type T_type middle_type start_type associator) as rebracket_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rebracket_type)) as boundary.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm W T start middle) rebracket rebracket
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ boundary rebracket_type rebracket_type)) as unchanged.
  pose proof (sphere_post_equation_typed Sigma Gamma W V T (thenm W U V k q) t original h
    registry W_type V_type T_type projection t_type original_type h_type) as posted_original_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W V T (thenm W U V k q) t canonical h
    registry W_type V_type T_type projection t_type canonical_type h_type) as posted_canonical_type.
  pose proof (PullbackConeCenterComputation.post_equation_typed Sigma Gamma W V T h (thenm W U V k q) t
    original canonical canonical_compare W_type V_type T_type h_type projection t_type
    original_type canonical_type compare_canonical) as post_compare.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma W T start middle finish rebracket rebracket
    (post original) (post canonical) _ _ W_type T_type start_type middle_type finish_type
    rebracket_type rebracket_type posted_original_type posted_canonical_type unchanged post_compare) as normalization.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalization)) as normalization_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ normalization_formed)
    as (_ & normalized_original_type & normalized_canonical_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma W T start finish posted
    (normalized original) (normalized canonical) raw normalize
    W_type T_type start_type finish_type posted_type normalized_original_type normalized_canonical_type raw_type normalization).
Qed.

Theorem chi_left_restriction_coordinate_postcomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma args frame) ->
  derivable Sigma (j_tm Gamma chi_left_restriction_coordinate_postcomposition
    chi_left_restriction_coordinate_postcomposition_type).
Proof.
  intros registry E_type T_type a_type V_type h_type fields.
  pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as endpoint_type.
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h a) W t z m fields)
    as (W_type & t_type & z_type & m_type).
  pose proof (lax_comma_signature_formed Sigma Gamma variance side V E (thenm V T E h a)
    registry V_type E_type endpoint_type) as signed.
  change (signature_over Sigma Gamma Last (entries J)) in signed.
  pose proof (Forall_inv (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signed))) as formed.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E (thenm V T E h a) registry V_type E_type endpoint_type)
    as (U_type & q_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side V E (thenm V T E h a) W t z m
    registry V_type E_type endpoint_type W_type t_type z_type m_type) as (k_type & canonical_type & _).
  destruct (ChiLeftRestrictionCoordinateNaturality.widths variance side E T a V h) as (size & mor).
  assert (width : length frame = 4) by now rewrite sg_ctx_length.
  pose proof (fun t A typed => weaken_typed_term_aligned Sigma Gamma frame t A registry formed typed) as weaken.
  rewrite width in weaken.
  destruct (coordinate_in_frame Sigma Gamma formed) as (W_frame & source_coordinate).
  pose proof (thenm_typed Sigma (frame ++ Gamma) (v 3) (wk 4 V) (wk 4 T) (v 2) (wk 4 h)
    W_frame (weaken _ _ V_type) (weaken _ _ T_type) source_coordinate (weaken _ _ h_type)) as target_coordinate.
  fold coordinate in target_coordinate.
  pose proof (unary_map_refl_typed Sigma (frame ++ Gamma) (v 3) (wk 4 T) coordinate
    W_frame (weaken _ _ T_type) target_coordinate) as equation.
  set (later := ChiLeftInverse.left_fields variance side E V (thenm V T E h a)).
  assert (shape : Sg Last (later ++ [carrier]) = J) by apply ChiLeftInverse.left_carrier_shape.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma args V T h (v 2)
    coordinate identity registry) as naturality.
  cbv zeta in naturality. rewrite shape, size, mor in naturality.
  assert (source : derivable Sigma (j_tm Gamma (coordinate[! args]) (mapT W T))).
  { rewrite ChiLeftRestrictionCoordinateNaturality.coordinate_at.
    exact (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type). }
  pose proof (naturality (identity_chi_left_operations variance side E V (thenm V T E h a)) signed
    fields V_type T_type h_type t_type source source_coordinate target_coordinate equation) as compared.
  assert (generators : gens J = [gen J 3;gen J 2;gen J 1;gen J 0]) by (unfold gens; now rewrite size).
  assert (v_target : (v 2)[! gens J] = q) by now rewrite generators.
  assert (coord_target : coordinate[! gens J] = thenm U V T q h)
    by now rewrite generators, ChiLeftRestrictionCoordinateNaturality.coordinate_at.
  assert (id_target : identity[! gens J] = reflT (mapT U T) (thenm U V T q h))
    by now rewrite generators, identity_at.
  change ((v 2)[! args]) with t in compared.
  rewrite v_target, coord_target, id_target, ChiLeftRestrictionCoordinateNaturality.coordinate_at, identity_at in compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compared_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & right_route & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T _ _ _ _ _ _ _ right_route)
    as (_ & _ & _ & _ & _ & _ & posted_type).
  pose proof (left_canonical_coordinate_comparison_typed Sigma Gamma variance side E V (thenm V T E h a) W t z m
    registry E_type V_type endpoint_type fields) as compare_canonical.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compare_canonical)) as canonical_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canonical_formed) as (_ & original_type & _ & _).
  pose proof (ChiRightCoordinatePostcomposition.extract_typed Sigma Gamma W U V T k q h t original posted relative
    registry W_type U_type V_type T_type k_type q_type h_type t_type original_type posted_type compared) as raw_type.
  exact (normalize_postcomposition_typed Sigma Gamma registry W_type U_type V_type T_type
    k_type q_type h_type t_type original_type canonical_type posted_type compare_canonical raw_type).
Qed.
End Post.
End ChiLeftRestrictionCoordinatePostcomposition.

Module FamilyChiReverseLeftCoordinate.
(* First-coordinate compatibility of restricting the reverse cone. *)
Import Lia.
Import Judgments.
Import FamilyPullbackCommaTyping FibrationCommaFormation FibrationPremiseTyping JudgmentPresentations LiftCarrierFormation TermFormation.
Import FamilyChiTriangleCoordinates FibrationCommaTyping.
Import FamilyChiTriangleArrows.
Import ChiLeftRestrictionCoordinateNaturality ChiLeftRestrictionCoordinatePostcomposition FamilyChiTriangleArrow.
Import ListNotations.

Section Reverse.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation E := (part_of G 0).
Local Abbreviation p := (part_of G 1).
Local Abbreviation a := (part_of G 2).
Local Abbreviation T := (FamilyChiTriangleCoordinates.T variance side X G).
Local Abbreviation V := (FamilyChiTriangleCoordinates.V variance side S X t G).
Local Abbreviation h := (FamilyChiTriangleCoordinates.h variance side S X t G).
Local Abbreviation J := (FamilyChiTriangleCoordinates.J variance side S X t G).
Local Abbreviation W := (gen J 0).
Local Abbreviation A := (FamilyChiTriangleCoordinates.A variance side S X t G).
Local Abbreviation t_R := (FamilyChiTriangleCoordinates.reverse_t variance side S X t G).
Local Abbreviation z := (FamilyChiTriangleCoordinates.reverse_z variance side S X t G).
Local Abbreviation w := (FamilyChiTriangleCoordinates.reverse_w variance side S X t G).

Definition family_chi_reverse_left_coordinate :=
  chi_left_restriction_coordinate_naturality variance side E T a V h A t_R z w.
Definition family_chi_reverse_left_coordinate_type :=
  chi_left_restriction_coordinate_naturality_type variance side E T a V h A t_R z w.

Definition family_chi_reverse_left_coordinate_postcomposition :=
  chi_left_restriction_coordinate_postcomposition variance side E T a V h A t_R z w.
Definition family_chi_reverse_left_coordinate_postcomposition_type :=
  chi_left_restriction_coordinate_postcomposition_type variance side E T a V h A t_R z w.

Theorem family_chi_reverse_left_coordinates_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_reverse_left_coordinate family_chi_reverse_left_coordinate_type) /\
  derivable Sigma (j_tm Gamma family_chi_reverse_left_coordinate_postcomposition
    family_chi_reverse_left_coordinate_postcomposition_type).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family) as parts.
  pose proof (parts 0 ltac:(cbv; lia)) as E_type.
  pose proof (parts 1 ltac:(cbv; lia)) as p_type.
  pose proof (parts 2 ltac:(cbv; lia)) as a_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type) as (T_type & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & reverse).
  change (derivable Sigma (j_tm Gamma (lft J [w;z;t_R;A] 0) (mapT A W))) in reverse.
  apply term_derivation_iff in reverse as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & fields).
  split.
  - exact (chi_left_restriction_coordinate_naturality_typed variance side E T a V h
      Sigma Gamma A t_R z w registry E_type T_type a_type V_type h_type fields).
  - exact (chi_left_restriction_coordinate_postcomposition_typed variance side E T a V h A t_R z w
      Sigma Gamma registry E_type T_type a_type V_type h_type fields).
Qed.
End Reverse.
End FamilyChiReverseLeftCoordinate.
