From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules Equal.
From CaTTExp.Facts Require Import MorphismContractionComputation MorphismContextSubstitution
  LiftSignatureSubstitution LiftRenaming RuleWidths SignatureSourceSubstitution
  PlacesAmbientSyntax SourceSubstitution ConeSubstitution StructureSourceSubstitution Substitution
  SharedArgumentSubstitution PlacementDepthComplete.

Local Lemma at_weakening h k n :
  length h = k -> at_ h (k + n) = var n.
Proof.
  intro width. unfold at_. rewrite nth_overflow by lia. f_equal. lia.
Qed.



Local Lemma instantiate_shifted_term h k t :
  length h = k -> sub (at_ h) (wk k t) = t.
Proof.
  intro width. rewrite wk_as_sub.
  rewrite (sub_tm_comp _ _ _ var) by (intro n; apply at_weakening; assumption).
  apply sub_tm_identity. intro n. reflexivity.
Qed.

Local Lemma instantiate_shifted_signature h k d es :
  length h = k -> sub_sg (at_ h) (wk_sg k (Sg d es)) = Sg d es.
Proof.
  intro width. pose proof (instantiate_shifted_term h k (gen (Sg d es) 0) width) as cancellation.
  change (gen (sub_sg (at_ h) (wk_sg k (Sg d es))) 0 = gen (Sg d es) 0) in cancellation.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg d es end) cancellation).
Qed.

Local Lemma instantiate_shifted_arguments h k xs :
  length h = k -> sub_args (at_ h) (map (wk k) xs) = xs.
Proof.
  intro width. unfold sub_args. rewrite map_map.
  rewrite <- (map_id xs) at 2. apply map_ext.
  now intros t; apply instantiate_shifted_term.
Qed.

Local Lemma instantiate_component_variables h k :
  length h = k -> sub_args (at_ h) (vs 0 k) = h.
Proof.
  intro width. subst k. unfold sub_args, vs. rewrite map_map.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_seq.
  - intros index bound. rewrite length_map, length_seq in bound.
    rewrite (@nth_indep _ _ index (var 0) (at_ h 0)) by now rewrite length_map, length_seq.
    rewrite map_nth, seq_nth by assumption.
    unfold at_. apply nth_indep. assumption.
Qed.

Lemma instantiated_morphism_component m d es σ τ h ones i bz :
  all_entries m [] [] bz es ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = i -> length ones = total mor_size es -> i < total mor_size es ->
  sub_ty (at_ h)
    (mor_ty d (entries (wk_sg i (Sg d es))) i
      (map (wk i) σ) (map (wk i) τ) (vs 0 i) (map (wk i) ones)) =
  mor_ty d es i σ τ h ones.
Proof.
  intros placed σ_width τ_width h_width ones_width bound.
  pose proof (morphism_placement_weakening i d es m placed) as weaker.
  set (shifted := wk_sg i (Sg d es)) in *.
  assert (sg_width : total entry_size (entries shifted) = total entry_size es).
  { unfold shifted. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
    apply substitute_entries_size. }
  assert (mor_width : total mor_size (entries shifted) = total mor_size es).
  { apply (RuleWidths.wk_signature_mor_length i (Sg d es)). }
  pose proof (placed_signature_cut_atoms_substitution (at_ h) d m [] [] _ _ weaker) as atoms.
  rewrite (mor_ty_placed_substitution _ _ _ _ _ _ _ _ _ weaker atoms).
  - rewrite <- (substitute_entries_direction (at_ h) shifted).
    unfold shifted.
    rewrite (instantiate_shifted_signature h i d es h_width).
    now rewrite !instantiate_shifted_arguments, instantiate_component_variables.
  - now rewrite mor_width.
  - now rewrite length_map, sg_width.
  - now rewrite length_map, sg_width.
  - unfold vs. now rewrite length_map, length_seq.
  - now rewrite length_map, mor_width.
Qed.


Local Lemma lift_component_order width row :
  row < width ->
  let i := width - S row in
  rev (seq 0 width) = rev (seq (S i) row) ++ i :: rev (seq 0 i).
Proof.
  intro bound. cbn zeta. set (i := width - S row).
  replace width with (i + S row) at 1 by (unfold i; lia).
  rewrite seq_app, rev_app_distr, Nat.add_0_l. cbn [seq rev]. now rewrite <- app_assoc.
Qed.

Local Lemma lift_component_suffix P s row :
  row < sg_mor P ->
  let i := sg_mor P - S row in
  skipn row (lifts P s (sg_mor P)) = lft P s i :: lifts P s i.
Proof.
  intro bound. cbn zeta. unfold lifts at 1.
  rewrite (lift_component_order (sg_mor P) row bound).
  rewrite map_app, skipn_app.
  rewrite length_map, length_rev, length_seq, Nat.sub_diag.
  rewrite skipn_all2 by now rewrite length_map, length_rev, length_seq.
  reflexivity.
Qed.

Local Lemma lift_component_context P σ τ ones row :
  row < sg_mor P ->
  let i := sg_mor P - S row in
  nth row (mor_ctx P σ τ ones) star =
  mor_ty (dir_of P) (entries (wk_sg i P)) i
    (map (wk i) σ) (map (wk i) τ) (vs 0 i) (map (wk i) ones).
Proof.
  intro bound. cbn zeta. unfold mor_ctx.
  rewrite (lift_component_order (sg_mor P) row bound).
  rewrite map_app. rewrite app_nth2 by (rewrite length_map, length_rev, length_seq; lia).
  now rewrite length_map, length_rev, length_seq, Nat.sub_diag.
Qed.

Local Lemma lift_contraction_context Γ P s K :
  contracts_to Γ (eLift P s) = Some K ->
  let '(σ, τ) := match dir_of P with First => (gens P, s) | Last => (s, gens P) end in
  telescope K = mor_ctx P σ τ (one_mor (dir_of P) (entries P) σ) /\
  point_ K = lifts P s (sg_mor P) /\ length s = sg_size P.
Proof.
  cbn zeta. cbn [contracts_to sg_ok].
  destruct (dir_of P) eqn:direction;
    destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args;
    cbn [option_map]; try discriminate; intro selected; injection selected as <-.
  all: pose proof (subst_ok_length _ _ _ _ args) as width.
  all: rewrite sg_ctx_length in width; now repeat split.
Qed.

Theorem instantiated_prepared_lift_row Γ P s ps width types row suffix j :
  prepare_contraction Γ (eLift P s) = Some (ps, width, types, row, suffix) ->
  first_or_last P -> j < sg_mor P ->
  let i := sg_mor P - S j in
  suffix j = lft P s i :: lifts P s i /\
  shared_sub_ty (lifts P s i) (row j) = lift_result_type P s i.
Proof.
  intros computed placed bound. cbn zeta.
  pose proof (prepare_contraction_exact Γ (eLift P s)) as exact.
  unfold prepared_contraction_spec, prepared_rows_spec in exact.
  rewrite computed in exact.
  destruct (compute_contraction Γ (eLift P s)) as [K|] eqn:contracted; [|contradiction].
  destruct exact as [_ [_ [_ pointwise]]].
  destruct (pointwise j) as [actual_row actual_point]. rewrite actual_row, actual_point.
  rewrite compute_contraction_eq in contracted.
  pose proof (lift_contraction_context Γ P s K contracted) as telescope_point.
  destruct P as [d es]. destruct (first_or_last_entries _ placed) as [bz entries_placed].
  destruct d; cbn [dir_of] in telescope_point.
  all: destruct telescope_point as [-> [-> args_width]].
  all: rewrite lift_component_suffix, lift_component_context by assumption; split; [reflexivity|].
  all: unfold lift_result_type; cbn [dir_of entries].
  all: rewrite shared_sub_ty_eq.
  all: apply (instantiated_morphism_component _ _ _ _ _ _ _ _ _ entries_placed);
    try apply LiftRenaming.gens_length; try apply LiftRenaming.lifts_length; try apply one_mor_length;
    try assumption.
  all: change (j < total mor_size es) in bound.
  all: change (total mor_size es - S j < total mor_size es); lia.
Qed.
