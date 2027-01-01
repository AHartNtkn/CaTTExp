(* Identify the natural posted coordinate with the canonical first projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping SelfPullSupportingCoherences EqualityTelescopeFormation ConeSubstitution FibrationCommaFormation
  InverseResidualSubstitution JudgmentPresentations Presupposition ResidualFormation ResultTypeFormation ProductProjectionTyping PullbackConeCenterComputation
  RenamingSound RuleWidths SphereBridgeTyping SourceSubstitution TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations PullbackConeComparison.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiLeftCanonicalCoordinate ChiLeftCoordinates
  ChiLeftInverse ChiLeftRestriction ChiLeftRestrictionCoordinateNaturality ChiLeftRestrictionNaturality ChiPostMapPasting ChiPostMapTriple
  ChiRightCoordinatePostcomposition ChiSourceChange FibrationCommaTyping LastMapNaturality LastRelativeEquationAction
  LastRelativeMapEquations LastRelativeMapNaturality.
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
