(* The exact filler comparison from the typed Def 19 boundary data. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DependentPairPathTyping FamilyPairCompleteReadbackTyping
 FamilyPairPathComposition FibrationPremiseTyping FullStarDirectedMotionTyping FullStarDirectedSource
 FullStarFillerComparison FullStarTransportValueTyping MovedFamilyComposition ProductProjectionTyping
 PullbackFormation PullbackPairProjection RestrictedFamilyPairTyping ResultTypeFormation TransportFamilyRestriction
 TransportFamilyValueTyping.
Import ListNotations.

Theorem full_star_filler_comparison_from_transport_typed Σ Γ v s G X H W h a b d r g square δ δc κ κc actual :
  definitions_ok Σ -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ h (mapT W H)) -> derivable Σ (j_tm Γ a (mapT H X)) ->
  derivable Σ (j_tm Γ b (mapT H X)) ->
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  derivable Σ (j_tm Γ d (arrv v s H X b a)) -> derivable Σ (j_tm Γ r (arrv v s W X hb ha)) ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let P := gen (pull_sg E H X p b) in let M := P 0 in
  let A := mapT M E in let B := PullbackPairProjection.family_condition M E X (thenm M H X (P 2) a) p in
  let previous := comma_pair F H X To b a d in
  derivable Σ (j_tm Γ g A) -> derivable Σ (j_tm Γ square (B[^ [g]])) ->
  derivable Σ (j_tm Γ δ (eqm M E (fst_ previous) g)) ->
  derivable Σ (j_tm Γ δc (eqT (B[^ [g]]) (moved A B (fst_ previous) (snd_ previous) g δ) square)) ->
  let Q := gen (pull_sg E W X p hb) in let N := Q 0 in
  let T := gen (pull_sg E W X p ha) in let U := T 0 in
  let chosen := Pair A B g square in
  let restricted := restricted_family_map F W H X h a b chosen in
  let supplied := comma_pair F W X To hb ha r in
  let L := into_pull E W X p ha N (fst_ restricted) (Q 2) (snd_ restricted) in
  let R := into_pull E W X p ha N (fst_ supplied) (Q 2) (snd_ supplied) in
  let LC := cone_beta (pull_sg E W X p ha) [snd_ restricted;Q 2;fst_ restricted;N] 2 in
  let RC := cone_beta (pull_sg E W X p ha) [snd_ supplied;Q 2;fst_ supplied;N] 2 in
  let K := mapT N U in let KC := PullbackPairProjection.family_condition N U W (Q 2) (T 2) in
  derivable Σ (j_tm Γ κ (eqm N U L R)) ->
  derivable Σ (j_tm Γ κc (eqT (KC[^ [R]]) (moved K KC L LC R κ) RC)) ->
  let first := comma_pair F W X To hb ha (prefix_oriented v s W H X h b a d) in
  let previous_restricted := restricted_family_map F W H X h a b previous in
  derivable Σ (j_tm Γ (fst actual) (eq_fst first previous_restricted)) ->
  derivable Σ (j_tm Γ (snd actual) (eq_snd first previous_restricted (fst actual))) ->
  let comparison := full_star_filler_comparison_from_transport F X H W h a b previous first supplied
    actual g square δ δc κ κc in
  derivable Σ (j_tm Γ (fst comparison) (eq_fst first supplied)) /\
  derivable Σ (j_tm Γ (snd comparison) (eq_snd first supplied (fst comparison))).
Proof.
  intros checked family X_type H_type W_type h_type a_type b_type ha hb d_type r_type F E p P M A B previous
    g_type square_type δ_type δc_type Q N T U chosen restricted supplied L R LC RC K KC κ_type κc_type first previous_restricted actual_map actual_eq comparison.
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ha_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as hb_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W H X h b a d checked
    W_type H_type X_type h_type b_type a_type d_type) as rho_type.
  destruct (full_star_transport_value_typed Σ Γ v s G H X b a d checked family X_type H_type b_type a_type d_type)
    as [previous_map previous_eq].
  destruct (full_star_transport_value_typed Σ Γ v s G W X hb ha (prefix_oriented v s W H X h b a d)
    checked family X_type W_type hb_type ha_type rho_type) as [first_map first_eq].
  destruct (full_star_transport_value_typed Σ Γ v s G W X hb ha r
    checked family X_type W_type hb_type ha_type r_type) as [supplied_map supplied_eq].
  set (g0 := restricted_family_map F W H X h a b previous).
  destruct (restricted_family_map_typed Σ Γ F W H X h a b previous checked E_type X_type H_type W_type p_type
    h_type a_type b_type previous_map previous_eq) as [g0_map g0_eq].
  pose proof square_type as square_eq. unfold B in square_eq. rewrite family_condition_instance in square_eq.
  destruct (restricted_family_map_typed Σ Γ F W H X h a b chosen checked E_type X_type H_type W_type p_type
    h_type a_type b_type g_type square_eq) as [g1_map g1_eq].
  assert (previous_at : derivable Σ (j_tm Γ (snd_ previous) (B[^ [fst_ previous]])))
    by (unfold B; now rewrite family_condition_instance).
  destruct (restricted_family_pair_path_typed Σ Γ W H E X p a b h (fst_ previous) g (snd_ previous)
    square δ δc checked E_type X_type H_type W_type p_type h_type a_type b_type previous_map g_type
    previous_at square_type δ_type δc_type) as [restriction_map restriction_eq].
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hb_type) as N_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hb_type)
    as [base_type _].
  set (z := thenm N W X (Q 2) ha).
  set (D := PullbackPairProjection.family_condition N E X z p).
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type base_type ha_type) as z_type.
  assert (first_at : derivable Σ (j_tm Γ (snd_ first) (D[^ [fst_ first]])))
    by (unfold D; now rewrite family_condition_instance).
  assert (g0_at : derivable Σ (j_tm Γ (snd_ g0) (D[^ [fst_ g0]])))
    by (unfold D; now rewrite family_condition_instance).
  assert (g1_at : derivable Σ (j_tm Γ (snd_ restricted) (D[^ [fst_ restricted]])))
    by (unfold D; now rewrite family_condition_instance).
  assert (supplied_at : derivable Σ (j_tm Γ (snd_ supplied) (D[^ [fst_ supplied]])))
    by (unfold D; now rewrite family_condition_instance).
  destruct (family_pair_complete_readback_typed Σ Γ E W X p ha N (Q 2) (fst_ restricted) (snd_ restricted)
    (fst_ supplied) (snd_ supplied) κ κc checked E_type W_type X_type N_type p_type ha_type base_type
    g1_map supplied_map g1_at supplied_at κ_type κc_type) as [k_map k_eq].
  pose proof (composed_family_map_path_typed Σ Γ N E (fst_ first) (fst_ g0) (fst_ restricted) _ _
    checked first_map g0_map g1_map actual_map restriction_map) as middle_map.
  pose proof (compose_dependent_family_comparisons_typed Σ Γ N E X p z (fst_ first) (fst_ g0) (fst_ restricted)
    (snd_ first) (snd_ g0) (snd_ restricted) _ _ _ _ checked N_type E_type X_type p_type z_type
    first_map g0_map g1_map actual_map restriction_map first_at g0_at g1_at actual_eq restriction_eq) as middle_eq.
  split.
  - exact (composed_family_map_path_typed Σ Γ N E (fst_ first) (fst_ restricted) (fst_ supplied) _ _
      checked first_map g1_map supplied_map middle_map k_map).
  - exact (compose_dependent_family_comparisons_typed Σ Γ N E X p z (fst_ first) (fst_ restricted) (fst_ supplied)
      (snd_ first) (snd_ restricted) (snd_ supplied) _ _ _ _ checked N_type E_type X_type p_type z_type
      first_map g1_map supplied_map middle_map k_map first_at g1_at supplied_at middle_eq k_eq).
Qed.
