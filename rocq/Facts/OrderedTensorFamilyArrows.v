(* Def 14 (§6). A directed map declaration can be written as a family operation
   on the same sources with the free arrow inserted, and two endpoint equations. *)
From Stdlib Require Import Lia Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFormation ArrowIntervalFormation
  ArrowIntervalWeakening ArrowMapShape OrderedTensorBeta OrderedTensorFamilyCells
  OrderedTensorFamilyRows OrderedTensorSources Presupposition ResidualFormation ResultTypeFormation
  SourceSubstitution Substitution TypedRenaming.
Import ListNotations.

Definition directed_family_endpoint left right X (b : bool) m :=
  term (at_end (the_I (length left)) b (Cel (arr_hom left right X []) m)).

Local Lemma directed_endpoint_type left right X b :
  ty_of (arr_end (length left) (arr_hom left right X []) b) = maps (left ++ right) X.
Proof. unfold arr_end. now rewrite arrow_endpoint_map_shape. Qed.

Theorem directed_map_cylinder_typed Σ Γ left right X p q r :
  definitions_ok Σ ->
  Forall (fun S => derivable Σ (j_tm Γ S star)) (left ++ right) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ q (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ r (cell To (length left) (maps (left ++ right) X) p q)) ->
  let cyl := arr left right X [] p q r 0 in
  let T := maps (left ++ right) X in
  derivable Σ (j_tm Γ cyl (maps (left ++ I_ :: right) X)) /\
  derivable Σ (j_tm Γ (arr left right X [] p q r 1)
    (eqT T (directed_family_endpoint left right X false cyl) p)) /\
  derivable Σ (j_tm Γ (arr left right X [] p q r 2)
    (eqT T (directed_family_endpoint left right X true cyl) q)).
Proof.
  intros checked sources target p_type q_type r_type cyl T.
  pose proof (term_context Σ _ _ _ target) as ctx.
  pose proof (Logic.proj1 (free_arrow_typed Σ Γ ctx)) as interval.
  assert (H_type : derivable Σ (j_ty Γ (ty_of (arr_hom left right X [])))).
  { change (derivable Σ (j_ty Γ (maps (left ++ I_ :: right) X))).
    apply Forall_app in sources as [left_types right_types].
    apply maps_formation_iff. repeat split; try assumption.
    apply Forall_app. split; [exact left_types|now constructor]. }
  assert (part_typed : forall i, i < 4 ->
    derivable Σ (j_tm Γ (arr left right X [] p q r i)
      (arr_part left right X [] p q r i cyl
        (arr left right X [] p q r 1) (arr left right X [] p q r 2)))).
  { intros i small.
    eapply derive with (ps :=
      [j_ty Γ (ty_of (arr_hom left right X []));
       j_tm Γ p (ty_of (arr_end (length left) (arr_hom left right X []) false));
       j_tm Γ q (ty_of (arr_end (length left) (arr_hom left right X []) true));
       j_tm Γ r (ty_of (tens (the_I (length left)) (arr_hom left right X []) p q))]).
    - apply r_term. cbn [term_row_holds]. now split.
    - rewrite !directed_endpoint_type, arrow_tensor_map_shape.
      repeat constructor; assumption. }
  pose proof (part_typed 0 ltac:(lia)) as body.
  pose proof (part_typed 1 ltac:(lia)) as start.
  pose proof (part_typed 2 ltac:(lia)) as finish.
  cbn [arr_part] in body, start, finish.
  rewrite directed_endpoint_type in start, finish.
  exact (conj body (conj start finish)).
Qed.

Theorem cylinder_directed_map_typed Σ Γ left right X m p q k0 k1 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ m (maps (left ++ I_ :: right) X)) ->
  let T := maps (left ++ right) X in
  derivable Σ (j_tm Γ p T) -> derivable Σ (j_tm Γ q T) ->
  derivable Σ (j_tm Γ k0 (eqT T (directed_family_endpoint left right X false m) p)) ->
  derivable Σ (j_tm Γ k1 (eqT T (directed_family_endpoint left right X true m) q)) ->
  derivable Σ (j_tm Γ
    (arrow_move (the_I (length left)) (Cel (arr_hom left right X []) m) p k0 q k1)
    (cell To (length left) T p q)).
Proof.
  intros checked cyl T p_type q_type k0_type k1_type.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked cyl)) as formed.
  pose proof (arrow_move_typed Σ Γ left right X [] m p k0 q k1) as move.
  cbn zeta in move.
  rewrite !directed_endpoint_type, arrow_tensor_map_shape in move.
  exact (move checked formed cyl p_type q_type k0_type k1_type).
Qed.

Theorem bundled_family_arrow_operation_formed Σ Γ es left right left_records right_records i N F t v s G total_record :
  definitions_ok Σ ->
  placed FirstOnly [] [] None (Sg First es) -> first_signature_over Σ Γ es ->
  Forall (cov es [] None) (left ++ right) ->
  Forall2 (recorded es) left left_records ->
  Forall2 (recorded es) right right_records ->
  carrier_at es i -> proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  let Δ := sg_ctx es ++ Γ in
  family_ok es [] None N F -> family_sign F = Some (v, s) ->
  Forall (derivable Σ) (families_ok Δ (family_data N F)) ->
  derivable Σ (j_tm Δ N star) ->
  Forall (fun X => derivable Σ (j_tm Δ X star)) (left ++ right) ->
  let sources := left ++ I_ :: right in
  let records := left_records ++ None :: right_records in
  derivable Σ (j_tm Δ t (maps sources N)) ->
  let A := maps [ordered_tensor_source sources] (var i) in
  recorded (field A [bundled_cutoff records] :: es)
    (val_total (wkv 1 (bundled_family_value sources N F t))) total_record ->
  first_signature_over Σ Γ (bundled_family_operation es sources records i N F t total_record).
Proof.
  intros checked ordinary prefix places left_r right_r carrier no_proj el Δ family sign
    family_parts N_type source_types sources records t_type A total_record_ok.
  apply Forall_app in places as [left_places right_places].
  apply Forall_app in source_types as [left_types right_types].
  pose proof (term_context Σ _ _ _ N_type) as ctx.
  eapply bundled_family_operation_formed; try eassumption.
  - unfold sources. apply Forall_app. split; [exact left_places|].
    constructor; [|exact right_places]. apply cov_fixed, fixed_over.
    rewrite app_nil_r. exists I_. apply wk_interval.
  - unfold sources, records. apply Forall2_app; [exact left_r|].
    constructor; [exists I_; apply wk_interval|exact right_r].
  - unfold sources. apply Forall_app. split; [exact left_types|].
    constructor; [exact (Logic.proj1 (free_arrow_typed Σ Δ ctx))|exact right_types].
Qed.

Definition bundled_family_arrow_endpoint left right X (b : bool) d :=
  let sources := left ++ I_ :: right in
  directed_family_endpoint left right X b
    (carrier_postcompose sources (ordered_tensor_source sources) X
      (ordered_tensor_generator sources) d).

Theorem bundled_family_arrow_endpoint_typed Σ Γ left right X b d :
  definitions_ok Σ ->
  Forall (fun S => derivable Σ (j_tm Γ S star)) (left ++ right) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ d (maps [ordered_tensor_source (left ++ I_ :: right)] X)) ->
  derivable Σ (j_tm Γ (bundled_family_arrow_endpoint left right X b d) (maps (left ++ right) X)).
Proof.
  intros checked source_types target d_type.
  pose proof (term_context Σ _ _ _ target) as ctx.
  pose proof (Logic.proj1 (free_arrow_typed Σ Γ ctx)) as interval.
  apply Forall_app in source_types as [left_types right_types].
  set (sources := left ++ I_ :: right).
  assert (source_types : Forall (fun S => derivable Σ (j_tm Γ S star)) sources).
  { unfold sources. apply Forall_app. split; [exact left_types|now constructor]. }
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked d_type)) as d_formed.
  apply maps_formation_iff in d_formed as [_ [_ singleton]].
  pose proof (Forall_inv singleton) as bundle_type.
  pose proof (ordered_tensor_generator_typed Σ Γ sources checked ctx source_types) as generator.
  pose proof (Logic.proj1 (carrier_postcompose_typed_and_beta Σ Γ sources _ _ _ _
    checked source_types bundle_type target generator d_type)) as cylinder.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked cylinder)) as formed.
  pose proof (arrow_at_end_typed Σ Γ left right X [] _ b checked formed cylinder) as [_ endpoint].
  now rewrite directed_endpoint_type in endpoint.
Qed.

Theorem bundled_family_arrow_endpoint_row_formed Σ Γ es left right records i v s G b d e w c inv1 inv2 total_record :
  definitions_ok Σ ->
  placed FirstOnly [] [] None (Sg First es) -> first_signature_over Σ Γ es ->
  let sources := left ++ right in
  Forall (cov es [] None) sources -> Forall2 (recorded es) sources records ->
  carrier_at es i -> proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  let Δ := sg_ctx es ++ Γ in
  Forall (fun X => derivable Σ (j_tm Δ X star)) sources ->
  derivable Σ (j_tm Δ d (maps [ordered_tensor_source (left ++ I_ :: right)] (var i))) ->
  derivable Σ (j_tm Δ e (maps sources (var i))) ->
  let m := bundled_family_arrow_endpoint left right (var i) b d in
  let prefix := bundled_family_cell_field Eq s sources records i m e :: es in
  let annotation := over_cell (wk 1 w) (wk 1 c) [wk 1 inv2; wk 1 inv1] total_record in
  let Ξ := sg_ctx prefix ++ Γ in
  let T := cell_transport prefix in
  derivable Σ (j_tm Ξ (wk 1 w) (pT T)) -> derivable Σ (j_tm Ξ (wk 1 c) (ty_at (pS T) (wk 1 w))) ->
  Forall (derivable Σ) (inverse_ok Ξ prefix annotation) ->
  Forall (fun X => recorded prefix X total_record) (inputs (view (pT T))) ->
  first_signature_over Σ Γ (bundled_family_cell_row Eq s es sources records i m e w c [inv2; inv1] total_record).
Proof.
  intros checked ordinary formed sources places recorded_sources carrier no_proj el Δ source_types
    d_type e_type m prefix annotation Ξ T value_map value_proj inverse record.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked d_type)) as d_formed.
  apply maps_formation_iff in d_formed as [_ [target _]].
  eapply (bundled_family_cell_row_formed Σ Γ Eq es sources records i v s G m e w c [inv2; inv1]);
    try eassumption; [|reflexivity].
  exact (bundled_family_arrow_endpoint_typed Σ Δ left right (var i) b d
    checked source_types target d_type).
Qed.

Lemma bundled_family_arrow_operation_generator_typed Σ Γ es left right records i N F t total_record :
  let sources := left ++ I_ :: right in
  let row := bundled_family_operation es sources records i N F t total_record in
  first_signature_over Σ Γ row ->
  derivable Σ (j_tm (sg_ctx row ++ Γ) (var 4)
    (maps [ordered_tensor_source (map (wk 5) left ++ I_ :: map (wk 5) right)] (var (5+i)))).
Proof.
  intros sources row formed.
  inversion formed as [? _ premises]; subst.
  set (A := maps [ordered_tensor_source sources] (var i)).
  assert (declared_at : nth_error (sg_ctx row ++ Γ) 4 = Some A) by reflexivity.
  pose proof (variable_derivable Σ _ 4 A (Forall_inv premises) declared_at) as generator.
  change (derivable Σ (j_tm (sg_ctx row ++ Γ) (var 4)
    (maps [wk 5 (ordered_tensor_source sources)] (var (5+i))))) in generator.
  rewrite ordered_tensor_source_weakening in generator.
  unfold sources in generator. rewrite map_app in generator. cbn [map] in generator.
  now rewrite wk_interval in generator.
Qed.

Lemma native_family_cell_matches_side mode vis hid bz es w c inv record k g A p q v s G :
  fst (fst (declared es)) = cell k g A p q ->
  el_of es (target_of A) = Some (Fam v s G) ->
  entry_ok mode vis hid bz es (over_cell w c inv record) ->
  g = gap_at s.
Proof. intros declaration family formed. inversion formed; congruence. Qed.
