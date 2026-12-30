From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ProductProjectionTyping PostcompositionSubstitution TypedRenaming ConeSubstitution EqualityCongruenceTyping OrderedTensorBeta OrderedTensorSources PlanarPostcompositionTyping
  AmbientOperationFormation OrdinaryMorphismFormation EqualityTelescopeFormation
  ContractionReflexivityTyping RenamingSound ResidualFormation SubstitutionJudgment
  SourceSubstitution Substitution SimultaneousWhiskDiskTyping JudgmentPresentations Presupposition TermFormation.
Import ListNotations.

Definition equality_span_map sources Z a b c p q :=
  let B := maps sources Z in
  con (ordinary_motive (path_from B a))
    (eqT (wk_ty 2 B) (var 1) (wk 2 c)) q [p; b].

Local Lemma equality_span_motive B c e y :
  (eqT (wk_ty 2 B) (var 1) (wk 2 c))[^ [e; y]] = eqT B y c.
Proof.
  rewrite subst_eqT.
  change (eqT ((wk_ty (length [e; y]) B)[^[e; y]]) y
    (sub (at_ [e;y]) (wk (length [e;y]) c)) = eqT B y c).
  now rewrite EqualityCongruenceTyping.cancel_type_weakening, SourceSubstitution.subst_args_cancel_wk.
Qed.

Lemma equality_span_map_typed Σ Γ sources Z a b c p q :
  definitions_ok Σ -> derivable Σ (j_ty Γ (maps sources Z)) ->
  derivable Σ (j_tm Γ a (maps sources Z)) ->
  derivable Σ (j_tm Γ b (maps sources Z)) ->
  derivable Σ (j_tm Γ c (maps sources Z)) ->
  derivable Σ (j_tm Γ p (eqT (maps sources Z) a b)) ->
  derivable Σ (j_tm Γ q (eqT (maps sources Z) a c)) ->
  derivable Σ (j_tm Γ (equality_span_map sources Z a b c p q) (eqT (maps sources Z) b c)).
Proof.
  intros checked base a_type b_type c_type p_type q_type.
  set (B := maps sources Z) in *.
  set (g := length sources).
  set (A := cell Eq g (wk_ty 1 B) (wk 1 a) (var 0)).
  set (D := [A; B]).
  set (identity := refl_at g B a).
  set (C := eqT (wk_ty 2 B) (var 1) (wk 2 c)).
  set (K := Contraction [j_ty Γ B; j_tm Γ a B; j_side (s_gap Eq g B)] D [identity; a]
      (fun X => j_side (s_cells X))).
  assert (row : contracts_to Γ (path_from B a) = Some K) by reflexivity.
  assert (prem : Forall (derivable Σ) (premises K)).
  { constructor; [exact base|]. constructor; [exact a_type|]. constructor; [|constructor].
    apply (derive Σ _ []); [apply r_side|constructor]. split; [discriminate|apply Nat.le_refl]. }
  assert (contracted : telescope_contracts Σ Γ (ePt true g B a) D [identity; a]).
  { exact (telescope_contraction Σ Γ (ePt true g B a) K row prem). }
  destruct (equality_telescope_formation Σ Γ true g B a D [identity; a] checked contracted)
    as [frame _].
  assert (motive : derivable Σ (j_ty (D ++ Γ) C)).
  { unfold C. apply equality_type_formation_at_last_gap.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ D B checked frame base).
    - exact (variable_derivable Σ (D ++ Γ) 1 B frame eq_refl).
    - exact (weaken_typed_term_aligned Σ Γ D c B checked frame c_type). }
  assert (args : derivable Σ (j_args Γ [p;b] D)).
  { unfold D. apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split.
      + apply arguments_empty_iff. exact (type_context Σ Γ B base).
      + now rewrite EqualityCongruenceTyping.substitute_empty_type.
    - unfold A. change (derivable Σ (j_tm Γ p
        (cell Eq g ((wk_ty (length [b]) B)[^[b]]) ((wk 1 a)[![b]]) b))).
      now rewrite EqualityCongruenceTyping.cancel_type_weakening, drop_object_weaken. }
  change (derivable Σ (j_tm Γ (con (ordinary_motive (path_from B a)) C q [p;b]) (eqT B b c))).
  replace (eqT B b c) with (C[^ [p;b]]) by (unfold C; apply equality_span_motive).
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact prem|].
  change (Forall (derivable Σ) [j_ty (D ++ Γ) C; j_side (s_cells C);
    j_tm Γ q (C[^ [identity; a]]); j_args Γ [p;b] D]).
  constructor; [exact motive|]. constructor.
  - apply (derive Σ _ []); [apply r_side|constructor]. discriminate.
  - constructor; [unfold C; now rewrite equality_span_motive|now constructor].
Qed.

Local Definition planar_after sources X Z m h := term (postc (map_cel sources X m) Z h).

Local Lemma carrier_after_substitution f sources X Z m h :
  sub f (carrier_postcompose sources X Z m h) =
  carrier_postcompose (map (sub f) sources) (sub f X) (sub f Z) (sub f m) (sub f h).
Proof.
  unfold carrier_postcompose.
  change (con (eMor (Sg First [carrier]) [sub f X])
    (maps (map (sub (up_sub 2 f)) (map (wk 2) sources)) (var 1)) (sub f m) [sub f h; sub f Z] =
    con (eMor (Sg First [carrier]) [sub f X])
    (maps (map (wk 2) (map (sub f) sources)) (var 1)) (sub f m) [sub f h; sub f Z]).
  assert (inputs_eq : map (sub (up_sub 2 f)) (map (wk 2) sources) =
    map (wk 2) (map (sub f) sources)).
  { rewrite !map_map. apply map_ext. apply sub_wk_ambient. }
  now rewrite inputs_eq.
Qed.

Local Lemma planar_after_substitution f sources X Z m h :
  sub f (planar_after sources X Z m h) =
  planar_after (map (sub f) sources) (sub f X) (sub f Z) (sub f m) (sub f h).
Proof.
  unfold planar_after, map_cel.
  change (term (sub_cel f (postc (Cel (Hom (Some (sources, X)) 0 []) m) Z h)) = term (postc (Cel (Hom (Some (map (sub f) sources, sub f X)) 0 []) (sub f m)) (sub f Z) (sub f h))).
  rewrite postc_substitution; [reflexivity|discriminate].
Qed.

Local Definition comparison_motive sources X m :=
  let shifted := map (wk 2) sources in
  eqT (maps shifted (var 1))
    (carrier_postcompose shifted (wk 2 X) (var 1) (wk 2 m) (var 0))
    (planar_after shifted (wk 2 X) (var 1) (wk 2 m) (var 0)).

Local Lemma comparison_motive_instance sources X m h Z :
  (comparison_motive sources X m)[^ [h;Z]] =
  eqT (maps sources Z)
    (carrier_postcompose sources X Z m h)
    (planar_after sources X Z m h).
Proof.
  unfold comparison_motive. rewrite subst_eqT, carrier_after_substitution, planar_after_substitution.
  assert (inputs_eq : map (sub (at_ [h;Z])) (map (wk 2) sources) = sources).
  { change (sub_args (at_ [h;Z]) (wks (length [h;Z]) sources) = sources).
    apply point_substitution_cancel_wks. }
  assert (base_eq : (maps (map (wk 2) sources) (var 1))[^ [h;Z]] = maps sources Z).
  { change (maps (map (sub (at_ [h;Z])) (map (wk 2) sources)) Z = maps sources Z).
    now rewrite inputs_eq. }
  rewrite base_eq, inputs_eq.
  change (eqT (maps sources Z)
    (carrier_postcompose sources ((wk (length [h;Z]) X)[![h;Z]]) Z
      ((wk (length [h;Z]) m)[![h;Z]]) h)
    (planar_after sources ((wk (length [h;Z]) X)[![h;Z]]) Z
      ((wk (length [h;Z]) m)[![h;Z]]) h) =
    eqT (maps sources Z) (carrier_postcompose sources X Z m h) (planar_after sources X Z m h)).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition carrier_planar_comparison sources X Z m h :=
  let left := carrier_postcompose sources X X m (id_ob X) in
  let right := planar_after sources X X m (id_ob X) in
  let beta := conb (ordinary_motive (eMor (Sg First [carrier]) [X]))
      (maps (map (wk 2) sources) (var 1)) m in
  let unit := planar_postcomposition_right_unit sources X m in
  let step := equality_span_map sources X m left right
    (equality_span_map sources X left m left beta (reflT (maps sources X) left)) unit in
  con (ordinary_motive (eMor (Sg First [carrier]) [X]))
    (comparison_motive sources X m) step [h;Z].

Theorem carrier_planar_comparison_typed Σ Γ sources X Z m h :
  definitions_ok Σ ->
  Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ m (maps sources X)) ->
  derivable Σ (j_tm Γ h (maps [X] Z)) ->
  derivable Σ (j_tm Γ (carrier_planar_comparison sources X Z m h)
    (eqT (maps sources Z) (carrier_postcompose sources X Z m h) (planar_after sources X Z m h))).
Proof.
  intros checked source_types X_type Z_type m_type h_type.
  set (P := Sg First [carrier]).
  set (D := morphism_frame P [X]).
  destruct (single_carrier_morphism_contraction_formation Σ Γ First X checked X_type)
    as (contracts & frame & point).
  fold P in contracts, frame, point. fold D in contracts, frame, point.
  set (shifted := map (wk 2) sources).
  assert (shifted_types : Forall (fun s => derivable Σ (j_tm (D ++ Γ) s star)) shifted).
  { unfold shifted. apply Forall_map. eapply Forall_impl; [|exact source_types].
    intros s typed. exact (weaken_typed_term_aligned Σ Γ D s star checked frame typed). }
  assert (X_shifted : derivable Σ (j_tm (D ++ Γ) (wk 2 X) star)).
  { exact (weaken_typed_term_aligned Σ Γ D X star checked frame X_type). }
  assert (Z_frame : derivable Σ (j_tm (D ++ Γ) (var 1) star)).
  { exact (variable_derivable Σ _ 1 star frame eq_refl). }
  assert (m_shifted : derivable Σ (j_tm (D ++ Γ) (wk 2 m) (maps shifted (wk 2 X)))).
  { exact (weaken_typed_term_aligned Σ Γ D m (maps sources X) checked frame m_type). }
  assert (h_frame : derivable Σ (j_tm (D ++ Γ) (var 0) (maps [wk 2 X] (var 1)))).
  { replace (maps [wk 2 X] (var 1)) with (wk_ty 1 (maps [wk 1 X] (var 0))).
    - apply variable_derivable; [exact frame|].
      unfold D, P. now rewrite OrdinaryMorphismFormation.single_carrier_frame.
    - change (maps [wk 1 (wk 1 X)] (var 1) = maps [wk 2 X] (var 1)).
      now rewrite wk_add. }
  assert (motive_type : derivable Σ (j_ty (D ++ Γ) (comparison_motive sources X m))).
  { unfold comparison_motive. fold shifted. apply equality_type_formation_at_last_gap.
    - apply maps_formation_iff. now repeat split.
    - eapply (Logic.proj1 (carrier_postcompose_typed_and_beta Σ (D ++ Γ) shifted
        (wk 2 X) (var 1) (wk 2 m) (var 0) checked shifted_types X_shifted Z_frame m_shifted h_frame)).
    - exact (planar_postcomposition_typed Σ (D ++ Γ) shifted (wk 2 X) (var 1)
        (wk 2 m) (var 0) checked shifted_types X_shifted Z_frame m_shifted h_frame). }
  assert (guard : displayed_natural P (comparison_motive sources X m) no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx 2) shifted).
      unfold shifted. apply Forall_map, Forall_forall. intros s _. now exists s.
    - change (cov (dummies 1 ++ [carrier]) [] None (var 1)).
      apply cov_carrier, AmbientOperationFormation.carrier_is_place. exact (carrier_at_prefix (dummies 1) []). }
  set (left := carrier_postcompose sources X X m (id_ob X)).
  set (right := planar_after sources X X m (id_ob X)).
  set (beta := conb (ordinary_motive (eMor P [X])) (maps shifted (var 1)) m).
  set (unit := planar_postcomposition_right_unit sources X m).
  set (step := equality_span_map sources X m left right
    (equality_span_map sources X left m left beta (reflT (maps sources X) left)) unit).
  assert (X_map : derivable Σ (j_ty Γ (maps sources X))) by (apply maps_formation_iff; split; [exact (term_context Σ Γ X star X_type)|now split]).
  assert (id_type : derivable Σ (j_tm Γ (id_ob X) (maps [X] X))) by now apply object_identity_typed.
  destruct (carrier_postcompose_typed_and_beta Σ Γ sources X X m (id_ob X)
    checked source_types X_type X_type m_type id_type) as [left_type beta_type].
  assert (right_type : derivable Σ (j_tm Γ right (maps sources X))).
  { exact (planar_postcomposition_typed Σ Γ sources X X m (id_ob X)
      checked source_types X_type X_type m_type id_type). }
  assert (step_type : derivable Σ (j_tm Γ step ((comparison_motive sources X m)[^ morphism_point P [X]]))).
  { change (morphism_point P [X]) with [id_ob X; X].
    rewrite comparison_motive_instance. fold left right.
    unfold step. apply equality_span_map_typed; try assumption.
    - apply equality_span_map_typed; try assumption.
      apply (refl_at_typed Σ Γ (length sources) (maps sources X) left left).
      exact (equality_type_formation_at_last_gap Σ Γ (maps sources X) left left X_map left_type left_type).
    - exact (planar_postcomposition_right_unit_typed Σ Γ sources X m checked source_types X_type m_type). }
  destruct (OrdinaryMorphismFormation.ordinary_morphism_contraction_rules Σ Γ P [X]
    (comparison_motive sources X m) step contracts motive_type guard step_type) as [_ action].
  specialize (action [h;Z] (OrdinaryMorphismFormation.single_carrier_morphism_arguments Σ Γ First X Z h Z_type h_type)).
  now rewrite comparison_motive_instance in action.
Qed.

Definition bundle_multimap_direct_beta sources target m :=
  let X := ordered_tensor_source sources in
  let gen_m := ordered_tensor_generator sources in
  let bundled := bundle_multimap sources target m in
  equality_span_map sources target
    (carrier_postcompose sources X target gen_m bundled)
    (planar_after sources X target gen_m bundled) m
    (carrier_planar_comparison sources X target gen_m bundled)
    (lft (ordered_tensor_signature sources) [m;target] 1).

Theorem bundle_multimap_direct_beta_typed Σ Γ sources target m :
  definitions_ok Σ ->
  Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ target star) ->
  derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ (bundle_multimap_direct_beta sources target m)
    (eqT (maps sources target)
      (term (postc (map_cel sources (ordered_tensor_source sources)
        (ordered_tensor_generator sources)) target (bundle_multimap sources target m))) m)).
Proof.
  intros checked source_types target_type m_type.
  pose proof (term_context Σ Γ target star target_type) as context.
  set (X := ordered_tensor_source sources).
  set (gen_m := ordered_tensor_generator sources).
  set (bundled := bundle_multimap sources target m).
  assert (X_type : derivable Σ (j_tm Γ X star)).
  { pose proof (ordered_tensor_signature_formed Σ Γ sources checked context source_types) as signature.
    pose proof (generated_structure_typed Σ Γ First _ signature) as generators.
    change (derivable Σ (j_args Γ [gen_m;X] [maps (map (wk 1) sources) (var 0); star])) in generators.
    apply arguments_ext_iff in generators as [object_args _].
    apply arguments_ext_iff in object_args as [_ object_type]. exact object_type. }
  pose proof (ordered_tensor_generator_typed Σ Γ sources checked context source_types) as gen_type.
  pose proof (bundle_multimap_typed Σ Γ sources target m checked source_types target_type m_type) as bundled_type.
  fold X gen_m bundled in gen_type, bundled_type.
  unfold bundle_multimap_direct_beta. fold X gen_m bundled.
  apply equality_span_map_typed; try assumption.
  - apply maps_formation_iff. now repeat split.
  - exact (Logic.proj1 (carrier_postcompose_typed_and_beta Σ Γ sources X target gen_m bundled
      checked source_types X_type target_type gen_type bundled_type)).
  - exact (planar_postcomposition_typed Σ Γ sources X target gen_m bundled
      checked source_types X_type target_type gen_type bundled_type).
  - now apply carrier_planar_comparison_typed.
  - now apply bundle_multimap_carrier_beta_typed.
Qed.
