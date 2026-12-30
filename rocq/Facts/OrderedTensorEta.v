From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RecordedSignatureSyntax OrderedTensorSources OrderedTensorBeta OrderedTensorDirectBeta
  AmbientLiftFormation AmbientOperationFormation ConeSubstitution EqualityTelescopeFormation
  ContractionReflexivity ContractionReflexivityTyping JudgmentPresentations RenamingSound
  ResidualFormation SourceSubstitution SubstitutionJudgment TypedRenaming Presupposition TermFormation
  PlanarPostcompositionTyping SimultaneousWhiskDiskTyping.
Import ListNotations.

Local Lemma ordered_tensor_object_typed Σ Γ sources :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) ->
  Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ (ordered_tensor_source sources) star).
Proof.
  intros checked context source_types.
  pose proof (ordered_tensor_signature_formed Σ Γ sources checked context source_types) as signature.
  pose proof (generated_structure_typed Σ Γ First _ signature) as generators.
  change (derivable Σ (j_args Γ [ordered_tensor_generator sources;ordered_tensor_source sources]
    [maps (map (wk 1) sources) (var 0); star])) in generators.
  apply arguments_ext_iff in generators as [object_args _].
  now apply arguments_ext_iff in object_args as [_ object_type].
Qed.

Local Definition bundle_frame sources target m :=
  let P := ordered_tensor_signature sources in
  mor_ctx P (gens P) [m;target] (one_mor First (entries P) (gens P)).

Local Lemma ordered_tensor_frame_component sources X target x m h u v :
  let P := ordered_tensor_signature sources in
  mor_ty First (entries P) 1 [x;X] [m;target] [h] [u;v] =
  eqT (maps sources target) (carrier_postcompose sources X target x h) m.
Proof.
  assert (parameters : with_records (map (wk 1) sources) (map (fun _ => None) sources) =
    map (fun X => of_ty (wk 1 X) None) sources).
  { induction sources as [|Y rest IH]; [reflexivity|].
    change (of_ty (wk 1 Y) None :: with_records (map (wk 1) rest) (map (fun _ => None) rest) =
      of_ty (wk 1 Y) None :: map (fun V => of_ty (wk 1 V) None) rest).
    now rewrite IH. }
  cbn [ordered_tensor_signature entries total mor_size mor_ty comp_ty part_ty part_sources].
  cbn [Nat.add Nat.leb Nat.sub cut skipn nth].
  unfold comp_at, carried.
  cbn [view inputs base_of]. rewrite parameters.
  fold (ambient_operation_atom [carrier] sources 0).
  rewrite (ambient_operation_generic_type First [carrier] sources 0 _ _ (Nat.lt_0_succ 0)).
  unfold point_of.
  rewrite !(AmbientOperationFormation.ambient_along First [carrier] sources 0) by reflexivity.
  reflexivity.
Qed.

Local Lemma ordered_tensor_signature_weakening k sources :
  wk_sg k (ordered_tensor_signature sources) =
  ordered_tensor_signature (map (wk k) sources).
Proof.
  pose proof (ordered_tensor_source_weakening k sources) as image.
  change (gen (wk_sg k (ordered_tensor_signature sources)) 0 =
    gen (ordered_tensor_signature (map (wk k) sources)) 0) in image.
  destruct (ordered_tensor_signature (map (wk k) sources)) as [direction fields].
  destruct (wk_sg k (ordered_tensor_signature sources)) as [direction' fields'].
  now inversion image.
Qed.

Local Lemma bundle_frame_shape sources target m :
  let X := ordered_tensor_source sources in
  let t := ordered_tensor_generator sources in
  bundle_frame sources target m =
  [eqT (maps (map (wk 1) sources) (wk 1 target))
      (carrier_postcompose (map (wk 1) sources) (wk 1 X) (wk 1 target) (wk 1 t) (var 0))
      (wk 1 m);
    maps [X] target].
Proof.
  cbn zeta.
  cbn [bundle_frame mor_ctx ordered_tensor_signature sg_mor entries total mor_size seq rev map app Nat.add].
  rewrite !ordered_tensor_signature_weakening.
  cbn [gens sg_size entries total entry_size seq rev app Nat.add map vs one_mor fold_left skipn].
  cbn [gens sg_size ordered_tensor_signature dir_of entries total entry_size mor_size seq rev app Nat.add map one_mor fold_left skipn].
  rewrite (ordered_tensor_frame_component (map (wk 1) sources)).
  cbn [ordered_tensor_signature entries mor_ty total mor_size Nat.add Nat.leb comp_ty skipn nth].
  now rewrite !wk_zero.
Qed.

Local Lemma bundle_frame_arguments Σ Γ sources target m h e :
  derivable Σ (j_tm Γ h (maps [ordered_tensor_source sources] target)) ->
  derivable Σ (j_tm Γ e (eqT (maps sources target)
    (carrier_postcompose sources (ordered_tensor_source sources) target (ordered_tensor_generator sources) h) m)) ->
  derivable Σ (j_args Γ [e;h] (bundle_frame sources target m)).
Proof.
  intros h_type e_type. rewrite bundle_frame_shape.
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + apply arguments_empty_iff. exact (term_context _ _ _ _ h_type).
    + now rewrite EqualityCongruenceTyping.substitute_empty_type.
  - rewrite subst_eqT, OrderedTensorDirectBeta.carrier_after_substitution.
    change (derivable Σ (j_tm Γ e
      (eqT (maps (map (sub (at_ [h])) (map (wk 1) sources)) ((wk 1 target)[![h]]))
        (carrier_postcompose (map (sub (at_ [h])) (map (wk 1) sources))
          ((wk 1 (ordered_tensor_source sources))[![h]]) ((wk 1 target)[![h]])
          ((wk 1 (ordered_tensor_generator sources))[![h]]) h) ((wk 1 m)[![h]])))).
    change (map (sub (at_ [h])) (map (wk 1) sources)) with (sub_args (at_ [h]) (wks (length [h]) sources)).
    now rewrite point_substitution_cancel_wks, !drop_object_weaken.
Qed.

Definition ordered_tensor_carrier_eta sources target m h e :=
  let X := ordered_tensor_source sources in
  let t := bundle_multimap sources target m in
  con (ordinary_motive (eLift (ordered_tensor_signature sources) [m;target]))
    (eqT (maps [wk 2 X] (wk 2 target)) (wk 2 t) (var 1))
    (reflT (maps [X] target) t) [e;h].

Theorem ordered_tensor_carrier_eta_typed Σ Γ sources target m h e :
  definitions_ok Σ -> Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ target star) ->
  derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ h (maps [ordered_tensor_source sources] target)) ->
  derivable Σ (j_tm Γ e (eqT (maps sources target)
    (carrier_postcompose sources (ordered_tensor_source sources) target (ordered_tensor_generator sources) h) m)) ->
  derivable Σ (j_tm Γ (ordered_tensor_carrier_eta sources target m h e)
    (eqT (maps [ordered_tensor_source sources] target) (bundle_multimap sources target m) h)).
Proof.
  intros checked sources_typed target_type m_type h_type e_type.
  set (P := ordered_tensor_signature sources).
  set (X := ordered_tensor_source sources).
  set (t := bundle_multimap sources target m).
  set (B := maps [X] target).
  set (D := bundle_frame sources target m).
  set (C := eqT (wk_ty 2 B) (wk 2 t) (var 1)).
  pose proof (term_context _ _ _ _ target_type) as context.
  pose proof (ordered_tensor_signature_formed Σ Γ sources checked context sources_typed) as signature.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ First _) signature) as signature_premises.
  assert (actual : derivable Σ (j_args Γ [m;target] (sg_ctx (entries P)))).
  { change (derivable Σ (j_args Γ [m;target] [maps (map (wk 1) sources) (var 0);star])).
    apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split; [now apply arguments_empty_iff|exact target_type].
    - now rewrite OrderedTensorBeta.drop_ordered_map. }
  apply arguments_premises_iff in actual as (ps & computed & premises_ok).
  set (K := Contraction (j_side (s_signature P) :: sg_ok Γ P ++ ps)
    D [lft P [m;target] 1; t] (fun A => j_side (s_maps A))).
  assert (row : contracts_to Γ (eLift P [m;target]) = Some K).
  { cbn [contracts_to]. now rewrite computed. }
  assert (prem : Forall (derivable Σ) (premises K)).
  { unfold K. cbn [premises]. rewrite app_comm_cons, Forall_app.
    now split. }
  assert (contracted : telescope_contracts Σ Γ (eLift P [m;target]) D [lft P [m;target] 1; t]).
  { exact (telescope_contraction Σ Γ (eLift P [m;target]) K row prem). }
  assert (operation_entries_P : operation_entries (entries P)).
  { cbn [P ordered_tensor_signature entries]. apply operation_map.
    - repeat constructor.
    - apply operation_carrier_target. exact (carrier_at_prefix [] []).
    - clear - sources. induction sources as [|s rest IH]; [constructor|].
      constructor; [apply omitted_operation_source|exact IH]. }
  destruct (operation_lift_contraction_formation Σ Γ First (entries P) [m;target] D
    [lft P [m;target] 1;t] checked operation_entries_P contracted) as [frame point].
  assert (t_type : derivable Σ (j_tm Γ t B)) by now apply bundle_multimap_typed.
  assert (B_type : derivable Σ (j_ty Γ B)).
  { apply maps_formation_iff. split; [exact context|]. split; [exact target_type|].
    constructor; [now apply ordered_tensor_object_typed|constructor]. }
  assert (motive : derivable Σ (j_ty (D ++ Γ) C)).
  { unfold C. apply equality_type_formation_at_last_gap.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ D B checked frame B_type).
    - exact (weaken_typed_term_aligned Σ Γ D t B checked frame t_type).
    - apply (variable_derivable Σ (D ++ Γ) 1 B frame).
      unfold D. now rewrite bundle_frame_shape. }
  assert (motive_instance : forall q y, C[^ [q;y]] = eqT B t y).
  { intros q y. unfold C. rewrite subst_eqT.
    change (eqT ((wk_ty (length [q;y]) B)[^[q;y]]) ((wk (length [q;y]) t)[![q;y]]) y = eqT B t y).
    now rewrite EqualityCongruenceTyping.cancel_type_weakening, SourceSubstitution.subst_args_cancel_wk. }
  assert (at_point : derivable Σ (j_tm Γ (reflT B t) (C[^ [lft P [m;target] 1;t]]))).
  { rewrite motive_instance. apply (refl_at_typed Σ Γ 1 B t t).
    exact (equality_type_formation_at_last_gap Σ Γ B t t B_type t_type t_type). }
  change (derivable Σ (j_tm Γ (con (ordinary_motive (eLift P [m;target])) C (reflT B t) [e;h]) (eqT B t h))).
  rewrite <- (motive_instance e h).
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact prem|].
  change (Forall (derivable Σ) [j_ty (D ++ Γ) C; j_side (s_maps C);
    j_tm Γ (reflT B t) (C[^ [lft P [m;target] 1;t]]); j_args Γ [e;h] D]).
  constructor; [exact motive|]. constructor.
  - apply (derive Σ _ []); [apply r_side|constructor]. exact I.
  - constructor; [exact at_point|]. constructor; [now apply bundle_frame_arguments|constructor].
Qed.

Definition ordered_tensor_planar_eta sources target m h e :=
  let X := ordered_tensor_source sources in
  let t := ordered_tensor_generator sources in
  let transport := carrier_postcompose sources X target t h in
  let planar := term (postc (map_cel sources X t) target h) in
  let comparison := carrier_planar_comparison sources X target t h in
  let reverse := equality_span_map sources target transport planar transport comparison
    (reflT (maps sources target) transport) in
  ordered_tensor_carrier_eta sources target m h
    (equality_span_map sources target planar transport m reverse e).

Theorem ordered_tensor_planar_eta_typed Σ Γ sources target m h e :
  definitions_ok Σ -> Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ target star) ->
  derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ h (maps [ordered_tensor_source sources] target)) ->
  derivable Σ (j_tm Γ e (eqT (maps sources target)
    (term (postc (map_cel sources (ordered_tensor_source sources) (ordered_tensor_generator sources)) target h)) m)) ->
  derivable Σ (j_tm Γ (ordered_tensor_planar_eta sources target m h e)
    (eqT (maps [ordered_tensor_source sources] target) (bundle_multimap sources target m) h)).
Proof.
  intros checked source_types target_type m_type h_type e_type.
  pose proof (term_context _ _ _ _ target_type) as context.
  set (X := ordered_tensor_source sources).
  set (t := ordered_tensor_generator sources).
  assert (X_type : derivable Σ (j_tm Γ X star)) by now apply ordered_tensor_object_typed.
  pose proof (ordered_tensor_generator_typed Σ Γ sources checked context source_types) as t_type.
  fold X t in t_type.
  pose proof (Logic.proj1 (carrier_postcompose_typed_and_beta Σ Γ sources X target t h
    checked source_types X_type target_type t_type h_type)) as transport_type.
  pose proof (planar_postcomposition_typed Σ Γ sources X target t h
    checked source_types X_type target_type t_type h_type) as planar_type.
  pose proof (carrier_planar_comparison_typed Σ Γ sources X target t h
    checked source_types X_type target_type t_type h_type) as comparison.
  assert (B_type : derivable Σ (j_ty Γ (maps sources target))) by (apply maps_formation_iff; now repeat split).
  unfold ordered_tensor_planar_eta. fold X t.
  apply ordered_tensor_carrier_eta_typed; try assumption.
  apply equality_span_map_typed; try assumption.
  apply equality_span_map_typed; try assumption.
  apply (refl_at_typed Σ Γ (length sources) (maps sources target) _ (carrier_postcompose sources X target t h)).
  exact (equality_type_formation_at_last_gap Σ Γ (maps sources target) _ _
    B_type transport_type transport_type).
Qed.

Definition ordered_tensor_planar_unique sources target m h h' e e' :=
  equality_span_map [ordered_tensor_source sources] target (bundle_multimap sources target m) h h'
    (ordered_tensor_planar_eta sources target m h e) (ordered_tensor_planar_eta sources target m h' e').

Theorem ordered_tensor_planar_unique_typed Σ Γ sources target m h h' e e' :
  definitions_ok Σ -> Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ target star) -> derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ h (maps [ordered_tensor_source sources] target)) ->
  derivable Σ (j_tm Γ h' (maps [ordered_tensor_source sources] target)) ->
  derivable Σ (j_tm Γ e (eqT (maps sources target)
    (term (postc (map_cel sources (ordered_tensor_source sources) (ordered_tensor_generator sources)) target h)) m)) ->
  derivable Σ (j_tm Γ e' (eqT (maps sources target)
    (term (postc (map_cel sources (ordered_tensor_source sources) (ordered_tensor_generator sources)) target h')) m)) ->
  derivable Σ (j_tm Γ (ordered_tensor_planar_unique sources target m h h' e e')
    (eqT (maps [ordered_tensor_source sources] target) h h')).
Proof.
  intros checked source_types target_type m_type h_type h'_type e_type e'_type.
  apply equality_span_map_typed; try assumption.
  - pose proof (term_context _ _ _ _ target_type) as context.
    apply maps_formation_iff. split; [exact context|].
    split; [exact target_type|]. constructor; [now apply ordered_tensor_object_typed|constructor].
  - now apply bundle_multimap_typed.
  - now apply ordered_tensor_planar_eta_typed.
  - now apply ordered_tensor_planar_eta_typed.
Qed.
