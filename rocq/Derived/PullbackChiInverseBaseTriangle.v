(* The total-side inverse identifies the right cone's selected base arrows. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping InverseReadback LastMapNaturalitySyntax LastRelativeEquationSyntax LastRelativeMapEquationSyntax FamilyPullbackCommaTyping FibrationPremiseTyping FibrationUnaryWhiskering
  LiftCarrierFormation Presupposition ProductProjectionTyping PullbackChiFrame ResidualFormation ResultTypeFormation TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection ChiLeftCoordinates ChiPostMapTriple ChiForwardNaturality ChiRightBaseEndpointNaturality LeftConeArrowAtMap ChiIdentityMaps ChiConeStructures FibrationCommaTyping ChiRightBaseCoordinate FamilyChiLeftRestriction
  PullbackChiInverseTotal PullbackChiInverseTotalTriangle PullbackChiRightProjection.
Import PrefixedLeftConeArrow ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality natural_last_map natural_last_map_equation.
Section Triangle.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition zE := PullbackChiRightProjection.zE v s S X t G.
Local Definition uE := PullbackChiRightProjection.uE v s S X t G.
Local Definition aE := PullbackChiRightProjection.aE v s S X t G.
Local Definition ellE := PullbackChiRightProjection.ellE v s S X t G.
Local Definition L := pulled_chi_restricted_left v s S X t G.
Local Definition R := pulled_chi_restricted_right v s S X t G.
Local Definition J := gen L 0.
Local Definition H := gen R 0.
Local Definition a_base := thenm V E X aE p.
Local Definition B_sig := Lsg v s V X a_base.
Local Definition B := gen B_sig 0.
Local Definition inv := pullback_chi_inverse_total v s S X t G.
Local Definition chi_E := family_restricted_chi v s S X t G.
Local Definition projected := pullback_chi_right_projection v s S X t G.
Local Definition forget := right_base_projection v s E X p V uE aE ellE.
Local Definition m := pullback_chi_right_projected_arrow v s S X t G.
Local Definition k := pullback_chi_right_projected_base v s S X t G.
Local Definition r := pullback_chi_right_projected_equation v s S X t G.
Local Definition k_L := post_lift_cell v s J E X (thenm J V E (gen L 1) aE) (gen L 2) (gen L 3) p.
Local Definition args := chi_arguments v s E X p V uE aE ellE.
Local Definition left_cone := right_base_cone v s E X p V aE J (gen L 1) (gen L 2) k_L.
Local Definition right_cone := right_base_cone v s E X p V aE W h zE k.
Local Definition left_beta := right_base_cone_naturality v s E X p V uE aE ellE
  J (gen L 1) (gen L 2) (nth 2 args (var 0)) k_L (nth 0 args (var 0)).
Local Definition right_beta := right_base_cone_naturality v s E X p V uE aE ellE W h zE m k r.

Definition pullback_chi_inverse_base_triangle :=
  chi_base_triangle_pasting W J H B inv chi_E projected forget left_cone right_cone
    (pullback_chi_inverse_total_triangle v s S X t G) left_beta right_beta.

Local Definition left_a := right_base_arrow v s E X p V aE J (gen L 1) (gen L 2) k_L.
Local Definition right_a := right_base_arrow v s E X p V aE W h zE k.
Local Definition left_z := thenm J E X (gen L 2) p.
Local Definition right_z := thenm W E X zE p.
Local Definition prefixed := thenm W J B inv left_cone.
Local Definition source := thenm W B X prefixed (thenm B V X (gen B_sig 1) a_base).
Local Definition target := thenm W B X prefixed (gen B_sig 2).

Definition pullback_chi_inverse_base_arrow_comparison :=
  prefixed_left_cone_arrow_comparison v s X V a_base J W inv (gen L 1) left_z left_a
    h right_z right_a pullback_chi_inverse_base_triangle.

Definition pullback_chi_inverse_base_arrow_comparison_type :=
  eqT (arrv v s W X source target)
    (prefixed_left_cone_arrow v s X V a_base J W inv (gen L 1) left_z left_a)
    (compared_left_cone_arrow v s X V a_base J W inv (gen L 1) left_z left_a h right_z right_a
      pullback_chi_inverse_base_triangle).

Local Definition a_kind (first : bool) := if first then V else X.
Local Definition a_projection (first : bool) := gen B_sig (if first then 1 else 2).
Local Definition r_projection (first : bool) := if first then gen R 1 else thenm H E X (gen R 2) p.
Local Definition value_left (first : bool) := if first then gen L 1 else left_z.
Local Definition value_right (first : bool) := if first then h else right_z.

Local Definition chi_m := nth 2 args (var 0).
Local Definition chi_r := nth 0 args (var 0).
Local Definition right_base_beta (first : bool) A (f z k : tm) :=
  left_coordinate_beta v s X V a_base first A f (thenm A E X z p)
    (right_base_arrow v s E X p V aE A f z k).
Local Definition forget_path (first : bool) :=
  right_base_beta first H (gen R 1) (gen R 2) (gen R 4).
Local Definition left_path (first : bool) := right_base_beta first J (gen L 1) (gen L 2) k_L.
Local Definition right_path (first : bool) := right_base_beta first W h zE k.
Local Definition canonical_left_coord first :=
  right_base_readback_coordinate v s E X p V uE aE ellE first J (gen L 1) (gen L 2) chi_m k_L chi_r.
Local Definition canonical_right_coord first :=
  right_base_readback_coordinate v s E X p V uE aE ellE first W h zE m k r.
Local Definition left_square first :=
  normalized_right_base_endpoint_naturality v s E X p V uE aE ellE first J (gen L 1) (gen L 2) chi_m k_L chi_r.
Local Definition right_square first :=
  normalized_right_base_endpoint_naturality v s E X p V uE aE ellE first W h zE m k r.

Definition pullback_chi_inverse_base_endpoint (first : bool) :=
  chi_base_triangle_projection W J H B (a_kind first) inv chi_E projected forget left_cone right_cone
    (a_projection first) (r_projection first) (value_left first) (value_right first)
    (pullback_chi_inverse_total_triangle v s S X t G) left_beta right_beta (forget_path first)
    (canonical_left_coord first) (canonical_right_coord first) (left_path first) (right_path first)
    (relative_final_path_comparison J H B (a_kind first) chi_E (a_projection first) left_cone forget
      (value_left first) (r_projection first) (left_path first) (forget_path first) left_beta
      (canonical_left_coord first) (left_square first))
    (relative_final_path_comparison W H B (a_kind first) projected (a_projection first) right_cone forget
      (value_right first) (r_projection first) (right_path first) (forget_path first) right_beta
      (canonical_right_coord first) (right_square first)).
Definition pullback_chi_inverse_base_endpoint_type (first : bool) :=
  chi_base_triangle_projection_type W J H B (a_kind first) inv chi_E projected forget left_cone right_cone
    (a_projection first) (r_projection first) (value_left first) (value_right first)
    (pullback_chi_inverse_total_triangle v s S X t G) left_beta right_beta
    (canonical_left_coord first) (canonical_right_coord first) (left_path first) (right_path first).

Local Lemma base_triangle_data_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ E star) /\
  derivable Σ (j_tm Γ p (mapT E X)) /\
  derivable Σ (j_tm Γ V star) /\
  derivable Σ (j_tm Γ aE (mapT V E)) /\
  signature_over Σ Γ Last (entries R) /\
  derivable Σ (j_args Γ [r;k;m;zE;h;W] (sg_ctx (entries R))) /\
  derivable Σ (j_args Γ [nth 0 args (var 0);k_L;nth 2 args (var 0);gen L 2;gen L 1;J] (sg_ctx (entries R))) /\
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ J star) /\
  derivable Σ (j_tm Γ H star) /\
  derivable Σ (j_tm Γ B star) /\
  derivable Σ (j_tm Γ inv (mapT W J)) /\
  derivable Σ (j_tm Γ chi_E (mapT J H)) /\
  derivable Σ (j_tm Γ projected (mapT W H)) /\
  derivable Σ (j_tm Γ forget (mapT H B)) /\
  derivable Σ (j_tm Γ left_cone (mapT J B)) /\
  derivable Σ (j_tm Γ right_cone (mapT W B)) /\
  derivable Σ (j_tm Γ (pullback_chi_inverse_total_triangle v s S X t G) (eqm W H (thenm W J H inv chi_E) projected)) /\
  derivable Σ (j_tm Γ left_beta (eqm J B (thenm J H B chi_E forget) left_cone)) /\
  derivable Σ (j_tm Γ right_beta (eqm W B (thenm W H B projected forget) right_cone)).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as atype.
  pose proof (field 4 ltac:(cbv; lia)) as ellt.
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & Tt & _ & _ & h0t & _ & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t atype) as aEt.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & _ & _ & projected_t).
  apply term_derivation_iff in projected_t as (ps & rule & premises).
  change (rule_tm Σ Γ (lft R [r;k;m;zE;h;W] 0) = Some (ps, mapT W H)) in rule.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule premises) as (_ & _ & signed & actual_args).
  pose proof (right_base_cone_naturality_typed v s E X p V uE aE ellE Σ Γ W h zE m k r
    checked Et Xt Vt pt aEt signed actual_args) as rb.
  pose proof (chi_right_structure Σ Γ v s E X p V uE aE ellE) as structure.
  destruct (lax_comma_generators_typed Σ Γ v s E X p checked Et Xt pt) as (_ & old_ut & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t old_ut) as uEt.
  pose proof (pre_lift_cell_typed _ _ v s _ _ _ _ _ _ _ checked Vt Tt Et h0t old_ut atype ellt) as ellEt.
  destruct (structure checked Et Xt pt Vt uEt aEt ellEt) as [_ standard_args].
  change (derivable Σ (j_args Γ [nth 0 args (var 0);k_L;nth 2 args (var 0);gen L 2;gen L 1;J]
    (sg_ctx (entries R)))) in standard_args.
  pose proof (right_base_cone_naturality_typed v s E X p V uE aE ellE Σ Γ J (gen L 1) (gen L 2)
    (nth 2 args (var 0)) k_L (nth 0 args (var 0)) checked Et Xt Vt pt aEt signed standard_args) as lb.
  pose proof (right_base_projection_typed v s E X p V uE aE ellE Σ Γ checked Et Xt Vt pt aEt signed) as forget_t.
  pose proof (pullback_chi_inverse_total_triangle_typed v s S X t G Σ Γ checked St Xt tt family) as tr.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tr)) as tr_form.
  apply typed_cell_endpoints in tr_form as [comp projected_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projected_t))) as (_ & Ht & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ checked St Xt tt family) as inv_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked inv_t))) as (_ & Jt & _).
  pose proof (chi_map_typed Σ Γ v s E X p V uE aE ellE checked Et Xt pt Vt uEt aEt ellEt) as chi_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [H] B)
    (Logic.proj2 (term_presupposition _ _ _ _ checked forget_t))) as (_ & Bt & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lb)) as lb_form.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rb)) as rb_form.
  apply typed_cell_endpoints in lb_form as [_ left_t].
  apply typed_cell_endpoints in rb_form as [_ right_t].
  repeat first [assumption | split].
Qed.

Theorem pullback_chi_inverse_base_triangle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_base_triangle (eqm W B prefixed right_cone)) /\
  derivable Σ (j_tm Γ pullback_chi_inverse_base_arrow_comparison pullback_chi_inverse_base_arrow_comparison_type).
Proof.
  intros checked St Xt tt family.
  destruct (base_triangle_data_typed Σ Γ checked St Xt tt family)
    as (Et & pt & Vt & aEt & _ & _ & _ & Wt & Jt & Ht & Bt & inv_t & chi_t & projected_t & forget_t & left_t & right_t & tr & lb & rb).
  pose proof (chi_base_triangle_pasting_typed W J H B inv chi_E projected forget left_cone right_cone _ _ _
    Σ Γ checked Wt Jt Ht Bt inv_t chi_t projected_t forget_t left_t right_t tr lb rb) as triangle.
  split; [exact triangle|].
  apply term_derivation_iff in left_t as (lps & lr & lpret).
  apply term_derivation_iff in right_t as (rps & rr & rpret).
  change (rule_tm Σ Γ (lft B_sig [left_a;left_z;gen L 1;J] 0) = Some (lps, mapT J B)) in lr.
  change (rule_tm Σ Γ (lft B_sig [right_a;right_z;h;W] 0) = Some (rps, mapT W B)) in rr.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ lr lpret) as (_ & _ & _ & left_fields).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rr rpret) as (_ & _ & _ & right_fields).
  destruct (read_left_cone Σ Γ v s X V a_base J (gen L 1) left_z left_a left_fields)
    as (_ & left_tt & left_zt & left_at).
  destruct (read_left_cone Σ Γ v s X V a_base W h right_z right_a right_fields)
    as (_ & right_tt & right_zt & right_at).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Et Xt aEt pt) as base_map_t.
  exact (prefixed_left_cone_arrow_comparison_typed v s X V a_base J W inv (gen L 1) left_z left_a
    h right_z right_a pullback_chi_inverse_base_triangle Σ Γ checked Xt Vt base_map_t Jt Wt inv_t
    left_tt left_zt left_at right_tt right_zt right_at triangle).
Qed.

Theorem pullback_chi_inverse_base_endpoint_typed first Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_inverse_base_endpoint first) (pullback_chi_inverse_base_endpoint_type first)).
Proof.
  intros checked St Xt tt family.
  destruct (base_triangle_data_typed Σ Γ checked St Xt tt family)
    as (Et & pt & Vt & aEt & signed & actual_args & standard_args & Wt & Jt & Ht & Bt & inv_t & chi_t & projected_t & forget_t & left_t & right_t & tr & lb & rb).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Et Xt aEt pt) as base_map_t.
  destruct (lax_comma_generators_typed Σ Γ v s V X a_base checked Vt Xt base_map_t)
    as (_ & pi1 & pi2 & _).
  pose proof (left_lift_coordinate_pair_typed v s X V a_base Σ Γ J (gen L 1) left_z left_a
    checked Vt Xt base_map_t left_t) as [left_b1 left_b2].
  pose proof (left_lift_coordinate_pair_typed v s X V a_base Σ Γ W h right_z right_a
    checked Vt Xt base_map_t right_t) as [right_b1 right_b2].
  pose proof (left_lift_coordinate_pair_typed v s X V a_base Σ Γ H (gen R 1) (thenm H E X (gen R 2) p)
    (right_base_arrow v s E X p V aE H (gen R 1) (gen R 2) (gen R 4)) checked Vt Xt base_map_t forget_t)
    as [forget_b1 forget_b2].
  assert (Ct : derivable Σ (j_tm Γ (a_kind first) star)) by (unfold a_kind; destruct first; assumption).
  assert (proj_t : derivable Σ (j_tm Γ (a_projection first) (mapT B (a_kind first))))
    by (unfold a_projection, a_kind; destruct first; assumption).
  assert (fc : derivable Σ (j_tm Γ (forget_path first)
    (eqm H (a_kind first) (thenm H B (a_kind first) forget (a_projection first)) (r_projection first))))
    by (unfold forget_path, right_base_beta, a_kind, a_projection, r_projection; destruct first; assumption).
  assert (lc : derivable Σ (j_tm Γ (left_path first)
    (eqm J (a_kind first) (thenm J B (a_kind first) left_cone (a_projection first)) (value_left first))))
    by (unfold left_path, right_base_beta, a_kind, a_projection, value_left; destruct first; assumption).
  assert (rc : derivable Σ (j_tm Γ (right_path first)
    (eqm W (a_kind first) (thenm W B (a_kind first) right_cone (a_projection first)) (value_right first))))
    by (unfold right_path, right_base_beta, a_kind, a_projection, value_right; destruct first; assumption).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked fc)) as fc_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lc)) as lc_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rc)) as rc_type.
  apply typed_cell_endpoints in fc_type as [_ rho_t].
  apply typed_cell_endpoints in lc_type as [_ old_t].
  apply typed_cell_endpoints in rc_type as [_ new_t].
  pose proof (normalized_right_base_endpoint_naturality_typed v s E X p V uE aE ellE first Σ Γ J
    (gen L 1) (gen L 2) chi_m k_L chi_r checked Et Xt Vt pt aEt signed standard_args) as ls.
  pose proof (normalized_right_base_endpoint_naturality_typed v s E X p V uE aE ellE first Σ Γ W
    h zE m k r checked Et Xt Vt pt aEt signed actual_args) as rs.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ls)) as ls_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rs)) as rs_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ ls_type) as (_ & _ & left_route & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ rs_type) as (_ & _ & right_route & _).
  destruct (ChiPostMapTriple.triple_inputs Σ Γ false J (a_kind first) _ _ _ _ _ _ _ left_route)
    as (_ & _ & _ & _ & _ & _ & chi_coord_type).
  destruct (ChiPostMapTriple.triple_inputs Σ Γ false W (a_kind first) _ _ _ _ _ _ _ right_route)
    as (_ & _ & _ & _ & _ & _ & projected_coord_type).
  pose proof (relative_final_path_comparison_typed Σ Γ J H B (a_kind first) chi_E (a_projection first)
    left_cone forget (value_left first) (r_projection first) (left_path first) (forget_path first) left_beta
    (canonical_left_coord first) (left_square first) checked Jt Ht Bt Ct chi_t proj_t forget_t old_t rho_t
    fc chi_coord_type ls) as left_norm.
  pose proof (relative_final_path_comparison_typed Σ Γ W H B (a_kind first) projected (a_projection first)
    right_cone forget (value_right first) (r_projection first) (right_path first) (forget_path first) right_beta
    (canonical_right_coord first) (right_square first) checked Wt Ht Bt Ct projected_t proj_t forget_t new_t rho_t
    fc projected_coord_type rs) as right_norm.
  exact (chi_base_triangle_projection_typed Σ Γ W J H B (a_kind first) inv chi_E projected forget left_cone right_cone
    (a_projection first) (r_projection first) (value_left first) (value_right first)
    (pullback_chi_inverse_total_triangle v s S X t G) left_beta right_beta (forget_path first)
    (canonical_left_coord first) (canonical_right_coord first) (left_path first) (right_path first)
    _ _ Wt Jt Ht Bt Ct inv_t chi_t projected_t forget_t left_t right_t
    proj_t rho_t old_t new_t tr lb rb fc chi_coord_type projected_coord_type lc rc left_norm right_norm).
Qed.
End Triangle.
