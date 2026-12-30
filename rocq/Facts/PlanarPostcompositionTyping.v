(* Postcomposition of a multimap by a unary map, with its right unit. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia Sorting.Permutation.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping ConeSubstitution CoherenceValueRenaming ContractedSCEquivariance
  FiniteSubstitution NamedScope NamedTermSubstitution PlanarMapValues PostcompositionSubstitution Presupposition ProductProjectionTyping
  RenamingSyntax ResidualFormation ResultTypeFormation SimultaneousWhiskArguments SimultaneousWhiskCoherence
  SimultaneousWhiskFormation SimultaneousWhiskTemplate SubstitutionJudgment TypedPlanarMapValues TypedRenaming.
Import ListNotations.

Local Lemma postcomposition_is_plug Xs X Z m h :
  postc (map_cel Xs X m) Z h = whisk [Some (Xs,m)] None (map_cel [X] Z h).
Proof. reflexivity. Qed.

Theorem planar_postcomposition_typed Σ Γ Xs X Z m h :
  definitions_ok Σ ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) Xs ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ m (maps Xs X)) ->
  derivable Σ (j_tm Γ h (maps [X] Z)) ->
  derivable Σ (j_tm Γ (term (postc (map_cel Xs X m) Z h)) (maps Xs Z)).
Proof.
  intros checked inputs X_typed Z_typed m_typed h_typed.
  rewrite postcomposition_is_plug.
  pose proof (Logic.proj2 (term_presupposition Σ Γ h _ checked h_typed)) as formed.
  pose proof (typed_plugs_insert Σ Γ X [] Xs m [] inputs m_typed
    (typed_plugs_done Σ Γ [])) as plugs.
  pose proof (simultaneous_whisk_map_typed Σ Γ [X] Z _ h formed h_typed plugs) as typed.
  cbn [flat_ins] in typed. now rewrite app_nil_r in typed.
Qed.

Local Abbreviation unit_context n := (whisk_map_context n []).
Local Abbreviation unit_tree n := (whisk_map_tree n []).
Local Abbreviation unit_inputs n := (map var (tree_inputs (unit_tree n))).
Local Abbreviation unit_object n := (var (root (unit_tree n))).
Local Abbreviation unit_map n := (maps (unit_inputs n) (unit_object n)).
Local Abbreviation unit_composite n :=
  (term (postc (map_cel (unit_inputs n) (unit_object n) (var 0)) (unit_object n) (id_ob (unit_object n)))).
Local Definition unit_annotation n := eqT (unit_map n) (var 0) (unit_composite n).

Definition planar_postcomposition_right_unit Xs X m :=
  let n := length Xs in
  coh (unit_context n) (unit_annotation n) (rev (Xs ++ [X; m])).

Local Lemma unit_map_result n : whisk_map_result n [] = unit_map n.
Proof.
  unfold whisk_map_result, whisk_map_tree. cbn [lower_ty ren_ty tr_ty root tree_inputs].
  apply f_equal2; [apply plug_forest_inputs; cbn; lia|reflexivity].
Qed.

Local Lemma unit_generic_map_typed Σ n :
  derivable Σ (j_tm (unit_context n) (var 0) (unit_map n)).
Proof.
  assert (lookup : tyat (unit_context n) 0 = unit_map n).
  { rewrite <- unit_map_result, whisk_map_root_lookup by (cbn; lia).
    unfold whisk_map_result. cbn [numbered_plugs].
    now rewrite flat_inputs_without_plugs by reflexivity. }
  assert (ctx : derivable Σ (j_ctx (unit_context n))) by (apply whisk_map_context_formed; cbn; lia).
  unfold tyat in lookup. destruct (nth_error (unit_context n) 0) as [B|] eqn:declared.
  - rewrite <- lookup. exact (variable_derivable Σ _ 0 B ctx declared).
  - discriminate.
Qed.

Local Lemma unit_composite_free n : operation_free (unit_composite n).
Proof.
  rewrite postcomposition_is_plug, SimultaneousWhiskFormation.whisk_map_formula by reflexivity.
  cbn [map_cel term].
  destruct (whisk_map_coherent 1 [Some (unit_inputs n, var 0)] ltac:(cbn; lia))
    as (_ & free_context & free_type & _).
  apply free_coh; [exact free_context|exact free_type|].
  apply Forall_rev. unfold whisk_map_arguments. cbn [plug_ob_args plug_map_args flat_map app].
  do 2 (constructor; [constructor|]).
  rewrite app_nil_r. apply Forall_app. split.
  - apply Forall_map, Forall_forall. intros; constructor.
  - unfold id_ob, gencoh, tel_ctx. cbn [rev lower_ty].
    repeat constructor.
Qed.

Local Lemma unit_annotation_formed Σ n :
  definitions_ok Σ -> derivable Σ (j_ty (unit_context n) (unit_annotation n)).
Proof.
  intro checked.
  pose proof (unit_generic_map_typed Σ n) as m_typed.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked m_typed)) as formed.
  pose proof formed as map_formed.
  apply maps_formation_iff in map_formed as (_ & output & inputs).
  unfold unit_annotation.
  change (derivable Σ (j_ty (unit_context n)
    (cell Eq (length (unit_inputs n)) (unit_map n) (var 0) (unit_composite n)))).
  apply reflexivity_cell_formation; [exact formed|exact m_typed| |].
  - apply planar_postcomposition_typed; try assumption. now apply object_identity_typed.
  - split; [discriminate|apply Nat.le_refl].
Qed.

Local Lemma unit_annotation_coherent Σ n :
  definitions_ok Σ -> coherent (unit_context n) (unit_annotation n).
Proof.
  intro checked.
  set (D := unit_context n).
  set (xs := seq 0 (length D)).
  assert (width : length (@nil (option (list tm * tm))) <= n) by (cbn; lia).
  pose proof (whisk_map_tree_planar n [] (tyat D) width (fun _ => eq_refl)) as planar.
  pose proof (whisk_map_tree_names n [] width) as names.
  pose proof (seq_NoDup (length D) 0) as distinct.
  pose proof (unit_generic_map_typed Σ n) as m_typed.
  destruct (reflexivity_cell_premises Σ D Eq _ _ _ _ (unit_annotation_formed Σ n checked))
    as (_ & _ & comp_typed & _).
  destruct (typed_operation_free_planar_map_has_value Σ D (unit_tree n) (var 0) _ _
    planar names m_typed (free_var 0)) as (m & value_m).
  destruct (typed_operation_free_planar_map_has_value Σ D (unit_tree n) (unit_composite n) _ _
    planar names comp_typed (unit_composite_free n)) as (comp & value_comp).
  destruct (whisk_map_exactly_one n [] (tyat D) width (fun _ => eq_refl)) as (z & witness).
  rewrite unit_map_result in witness.
  assert (sc : SC (tyat D) xs (unit_map n)) by now exists z.
  destruct (Logic.proj1 (planar_map_sc_iff (tyat D) (unit_tree n) planar xs names distinct _ _) sc)
    as (f & unique).
  assert (same : Permutation
      (planar_map_chain (tyat D) (unit_tree n) _ _ m)
      (planar_map_chain (tyat D) (unit_tree n) _ _ comp)).
  { transitivity (planar_map_chain (tyat D) (unit_tree n) _ _ f).
    - symmetry. apply (Logic.proj1 (planar_map_chain_equal (tyat D) (unit_tree n) xs names distinct _ _ _ _)), unique.
    - apply (Logic.proj1 (planar_map_chain_equal (tyat D) (unit_tree n) xs names distinct _ _ _ _)), unique. }
  destruct (whisk_map_coherent n [] width) as (_ & context_free & map_free & _).
  rewrite unit_map_result in map_free.
  split; [discriminate|]. split; [exact context_free|].
  split; [unfold unit_annotation; now constructor; [exact map_free|constructor|apply unit_composite_free]|].
  exists (State var xs). split.
  - apply (Logic.proj2 (equality_free_contraction D _
      ltac:(pose proof (SimultaneousWhiskCoherence.whisk_map_context_shapes n []) as shapes;
        eapply Forall_impl; [|exact shapes]; intros A [->|(N & Y & ->)]; simpl; tauto))).
    split; [reflexivity|]. now exists (unit_tree n).
  - change (SC (now D (State var xs)) xs (sub_ty var (unit_annotation n))).
    rewrite sub_ty_identity by (intro i; reflexivity).
    assert (same_lookup : forall x, In x xs ->
      now D (State var xs) x = ren_ty (fun i => i) (tyat D x)).
    { intros x known. rewrite ren_ty_id. exact (ContractionIdentity.initial_lookup D x). }
    assert (raw : the_cell (tyat D) xs (unit_annotation n) []).
    { unfold unit_annotation. eapply one_eq; eassumption. }
    pose proof (ContractedSCEquivariance.typed_free_cell_complete Σ D (unit_annotation n)
      (unit_annotation_formed Σ n checked) ltac:(unfold unit_annotation; now constructor;
        [exact map_free|constructor|apply unit_composite_free])) as complete.
    pose proof (the_cell_rename (fun i => i) (fun i => i) (tyat D) (now D (State var xs)) xs
      (unit_annotation n) [] (fun _ => eq_refl) same_lookup complete raw) as contracted.
    rewrite map_id, ren_ty_id in contracted. now exists [].
Qed.

Theorem planar_postcomposition_right_unit_typed Σ Γ Xs X m :
  definitions_ok Σ ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) Xs ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps Xs X)) ->
  derivable Σ (j_tm Γ (planar_postcomposition_right_unit Xs X m)
    (eqT (maps Xs X) m (term (postc (map_cel Xs X m) X (id_ob X))))).
Proof.
  intros checked inputs X_typed m_typed.
  set (n := length Xs).
  set (args := rev (Xs ++ [X; m])).
  pose proof (Logic.proj2 (term_presupposition Σ Γ m _ checked m_typed)) as formed.
  destruct (whisk_map_instantiation Σ Γ Xs X [] m formed m_typed (typed_plugs_done Σ Γ Xs))
    as [substitution map_instance].
  change (derivable Σ (j_sub Γ args (unit_context n))) in substitution.
  change ((whisk_map_result n [])[^args] = maps (flat_ins Xs []) X) in map_instance.
  rewrite unit_map_result, flat_inputs_without_plugs in map_instance by reflexivity.
  set (f := at_ args).
  change (sub_ty f (unit_map n) = maps Xs X) in map_instance.
  assert (m_instance : sub f (var 0) = m).
  { unfold f, args. now rewrite rev_app_distr. }
  assert (instance_type :
    sub_ty f (unit_annotation n) =
    eqT (maps Xs X) m (term (postc (map_cel Xs X m) X (id_ob X)))).
  { unfold unit_annotation. rewrite subst_eqT, map_instance, m_instance.
    change (maps (map (sub f) (unit_inputs n)) (sub f (unit_object n)) = maps Xs X) in map_instance.
    injection map_instance as ins out.
    change (map (sub f) (unit_inputs n) = Xs) in ins.
    change (sub f (unit_object n) = X) in out.
    change (eqT (maps Xs X) m
      (term (sub_cel f (postc (map_cel (unit_inputs n) (unit_object n) (var 0))
        (unit_object n) (id_ob (unit_object n))))) = eqT (maps Xs X) m (term (postc (map_cel Xs X m) X (id_ob X)))).
    unfold map_cel at 1. rewrite postc_substitution by discriminate.
    change (eqT (maps Xs X) m
      (term (postc (map_cel (map (sub f) (unit_inputs n)) (sub f (unit_object n)) (sub f (var 0)))
        (sub f (unit_object n)) (id_ob (sub f (unit_object n))))) = eqT (maps Xs X) m (term (postc (map_cel Xs X m) X (id_ob X)))).
    now rewrite ins, out, m_instance. }
  rewrite <- instance_type.
  exact (reflexivity_apply_coherence Σ Γ (unit_context n) (unit_annotation n) args
    (unit_annotation_formed Σ n checked) (unit_annotation_coherent Σ n checked) substitution).
Qed.
