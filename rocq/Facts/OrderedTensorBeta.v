(* The generator and lift component of the tensor on an ordered list. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation RelativePlaceLookup RenamingSound SourceSubstitution Substitution TypedRenaming OrderedTensorSources ContractionReflexivityTyping
  OrdinaryMorphismFormation JudgmentPresentations SubstitutionJudgment Presupposition ResidualFormation TermFormation.
Import ListNotations.

Definition ordered_tensor_generator sources := gen (ordered_tensor_signature sources) 1.

Local Lemma drop_ordered_map sources target :
  (maps (map (wk 1) sources) (var 0))[^[target]] = maps sources target.
Proof.
  change (maps (map (sub (at_ [target])) (map (wk 1) sources)) target = maps sources target).
  f_equal. rewrite map_map. transitivity (map (fun x => x) sources); [|apply map_id].
  apply map_ext. intro X. apply drop_object_weaken.
Qed.

Theorem ordered_tensor_generator_typed Σ Γ sources :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) sources ->
  derivable Σ (j_tm Γ (ordered_tensor_generator sources)
    (maps sources (ordered_tensor_source sources))).
Proof.
  intros checked context typed.
  pose proof (ordered_tensor_signature_formed Σ Γ sources checked context typed) as signature.
  pose proof (generated_structure_typed Σ Γ First _ signature) as generators.
  change (derivable Σ (j_args Γ [ordered_tensor_generator sources; ordered_tensor_source sources]
    [maps (map (wk 1) sources) (var 0); star])) in generators.
  apply arguments_ext_iff in generators as [_ generator].
  now rewrite drop_ordered_map in generator.
Qed.

Definition carrier_postcompose sources X Z m h :=
  con (ordinary_motive (eMor (Sg First [carrier]) [X]))
    (maps (map (wk 2) sources) (var 1)) m [h; Z].

Definition ordered_tensor_lift_component_type sources target m :=
  let P := ordered_tensor_signature sources in
  let u := gens P in
  mor_ty First (entries P) 1 u [m; target]
    (lifts P [m; target] 1) (one_mor First (entries P) u).

Lemma ordered_tensor_lift_component_boundary sources target m :
  ordered_tensor_lift_component_type sources target m =
  eqT (maps sources target)
    (carrier_postcompose sources (ordered_tensor_source sources) target
      (ordered_tensor_generator sources) (bundle_multimap sources target m)) m.
Proof.
  assert (parameters : with_records (map (wk 1) sources) (map (fun _ => None) sources) =
    map (fun X => of_ty (wk 1 X) None) sources).
  { induction sources as [|X rest IH]; [reflexivity|].
    change (of_ty (wk 1 X) None :: with_records (map (wk 1) rest) (map (fun _ => None) rest) =
      of_ty (wk 1 X) None :: map (fun Y => of_ty (wk 1 Y) None) rest).
    now rewrite IH. }
  cbn [ordered_tensor_lift_component_type ordered_tensor_signature entries gens lifts sg_size total entry_size mor_size mor_ty one_mor rev seq map fold_left comp_ty part_ty part_sources].
  cbn [Nat.add Nat.leb Nat.sub cut skipn nth rev seq app map one_comp].
  unfold comp_at, carried.
  cbn [view inputs base_of].
  cbn [base_of].
  rewrite parameters.
  fold (ambient_operation_atom [carrier] sources 0).
  rewrite (ambient_operation_generic_type First [carrier] sources 0 _ _ (Nat.lt_0_succ 0)).
  unfold point_of.
  rewrite !(AmbientOperationFormation.ambient_along First [carrier] sources 0) by reflexivity.
  reflexivity.
Qed.

Theorem ordered_tensor_lift_component_typed Σ Γ sources target m :
  definitions_ok Σ ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) sources ->
  derivable Σ (j_tm Γ target star) ->
  derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ (lft (ordered_tensor_signature sources) [m;target] 1)
    (ordered_tensor_lift_component_type sources target m)).
Proof.
  intros checked sources_typed target_typed map_typed.
  pose proof (term_context Σ Γ target star target_typed) as context.
  pose proof (ordered_tensor_signature_formed Σ Γ sources checked context sources_typed) as signature.
  apply signature_over_iff in signature.
  eapply derive; [apply r_tm; reflexivity|].
  change (Forall (derivable Σ) ((j_side (s_signature (ordered_tensor_signature sources)) ::
    sg_ok Γ (ordered_tensor_signature sources)) ++
    [j_args Γ [m; target] [maps (map (wk 1) sources) (var 0); star]])).
  apply Forall_app. split; [exact signature|].
  constructor; [|constructor]. apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [now apply arguments_empty_iff|exact target_typed].
  - now rewrite drop_ordered_map.
Qed.

Local Lemma instantiate_carrier_postcompose sources h Z :
  (maps (map (wk 2) sources) (var 1))[^[h; Z]] = maps sources Z.
Proof.
  change (maps (map (sub (at_ [h; Z])) (map (wk 2) sources)) Z = maps sources Z).
  f_equal. rewrite map_map. transitivity (map (fun x => x) sources); [|apply map_id].
  apply map_ext. intro X. rewrite wk_as_sub.
  transitivity (sub var X); [|apply sub_tm_identity; intro n; reflexivity].
  apply sub_tm_comp. intro n. cbn [sub tr_tm at_ nth length Nat.add Nat.sub].
  destruct n; reflexivity.
Qed.

Theorem carrier_postcompose_typed_and_beta Σ Γ sources X Z m h :
  definitions_ok Σ ->
  Forall (fun s => derivable Σ (j_tm Γ s star)) sources ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ m (maps sources X)) ->
  derivable Σ (j_tm Γ h (maps [X] Z)) ->
  derivable Σ (j_tm Γ (carrier_postcompose sources X Z m h) (maps sources Z)) /\
  derivable Σ (j_tm Γ
    (conb (ordinary_motive (eMor (Sg First [carrier]) [X]))
      (maps (map (wk 2) sources) (var 1)) m)
    (eqT (maps sources X) (carrier_postcompose sources X X m (id_ob X)) m)).
Proof.
  intros checked source_types X_type Z_type m_type h_type.
  set (P := Sg First [carrier]).
  set (C := maps (map (wk 2) sources) (var 1)).
  destruct (single_carrier_morphism_contraction_formation Σ Γ First X checked X_type)
    as (contracts & frame & point).
  assert (C_type : derivable Σ (j_ty (morphism_frame P [X] ++ Γ) C)).
  { unfold C. apply maps_formation_iff.
    split; [exact frame|]. split.
    - exact (variable_derivable Σ (morphism_frame P [X] ++ Γ) 1 star frame eq_refl).
    - apply Forall_map. eapply Forall_impl; [|exact source_types].
      intros s typed.
      exact (weaken_typed_term_aligned Σ Γ (morphism_frame P [X]) s star checked frame typed). }
  assert (guard : displayed_natural P C no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx 2) (map (wk 2) sources)).
      apply Forall_map, Forall_forall. intros s _. now exists s.
    - change (cov (dummies 1 ++ [carrier]) [] None (var 1)).
      apply cov_carrier, RelativePlaceLookup.carrier_is_place.
      exact (carrier_at_prefix (dummies 1) []). }
  assert (point_type : derivable Σ (j_tm Γ m (C[^morphism_point P [X]]))).
  { change (derivable Σ (j_tm Γ m (C[^ [id_ob X; X]]))).
    unfold C. now rewrite instantiate_carrier_postcompose. }
  destruct (OrdinaryMorphismFormation.ordinary_morphism_contraction_rules Σ Γ P [X] C m
    contracts C_type guard point_type) as (beta & action).
  specialize (action [h; Z] (OrdinaryMorphismFormation.single_carrier_morphism_arguments Σ Γ First X Z h Z_type h_type)).
  unfold C in beta, action.
  rewrite instantiate_carrier_postcompose in action.
  split; [exact action|].
  change (derivable Σ (j_tm Γ
    (conb (ordinary_motive (eMor P [X])) C m)
    (eqT (maps sources X) (carrier_postcompose sources X X m (id_ob X)) m))).
  change (morphism_point P [X]) with [id_ob X; X] in beta.
  now rewrite instantiate_carrier_postcompose in beta.
Qed.

Lemma ordered_tensor_binary_signature A B :
  ordered_tensor_signature [A; B] = tensor_sg A B.
Proof. reflexivity. Qed.

Lemma ordered_tensor_binary_source A B :
  ordered_tensor_source [A; B] = tensor A B.
Proof. reflexivity. Qed.

Theorem bundle_multimap_carrier_beta_typed Σ Γ sources target m :
  definitions_ok Σ ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) sources ->
  derivable Σ (j_tm Γ target star) ->
  derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ (lft (ordered_tensor_signature sources) [m; target] 1)
    (eqT (maps sources target)
      (carrier_postcompose sources (ordered_tensor_source sources) target
        (ordered_tensor_generator sources) (bundle_multimap sources target m)) m)).
Proof.
  intros checked sources_typed target_typed map_typed.
  rewrite <- ordered_tensor_lift_component_boundary.
  now apply ordered_tensor_lift_component_typed.
Qed.
