(* Typed structures and morphisms at the prefix named by a source record. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierSourceFormation ConeSubstitution
  MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax Presupposition
  RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions RuleWidths
  SimultaneousWhiskArguments SourceMap SourceSubstitution SubstitutionJudgment
  WeakeningReflection.
Import ListNotations.

Lemma signature_context_suffix later es :
  skipn (total entry_size later) (sg_ctx (later ++ es)) = sg_ctx es.
Proof.
  induction later as [|e later IH]; [reflexivity|].
  cbn [app total sg_ctx]. rewrite skipn_app, length_map, length_rev, length_seq.
  rewrite (skipn_all2 _) by (rewrite length_map, length_rev, length_seq; lia).
  replace (entry_size e + total entry_size later - entry_size e) with (total entry_size later) by lia.
  exact IH.
Qed.

Lemma recorded_signature_prefix Σ Γ d later es σ τ h :
  operation_entries (later ++ es) ->
  derivable Σ (j_ctx (sg_ctx (later ++ es) ++ Γ)) ->
  derivable Σ (j_args Γ σ (sg_ctx (later ++ es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (later ++ es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d (later ++ es)) σ τ (one_mor d (later ++ es) σ))) ->
  let s := skipn (total entry_size later) σ in
  let t := skipn (total entry_size later) τ in
  let k := skipn (total mor_size later) h in
  operation_entries es /\ derivable Σ (j_ctx (sg_ctx es ++ Γ)) /\
  derivable Σ (j_args Γ s (sg_ctx es)) /\ derivable Σ (j_args Γ t (sg_ctx es)) /\
  derivable Σ (j_args Γ k (mor_ctx (Sg d es) s t (one_mor d es s))).
Proof.
  revert σ τ h. induction later as [|e later IH]; intros σ τ h fragment ctx source target morphism.
  - cbn [app total skipn] in *. now repeat split.
  - cbn [app] in fragment, ctx, source, target, morphism.
    destruct (operation_entry_split _ e fragment) as [tail entry].
    destruct (operation_entry_dimensions _ _ entry) as [size mor].
    assert (shape : sg_ctx (e :: later ++ es) = part_ty (later ++ es) e 0 :: sg_ctx (later ++ es)).
    { cbn [sg_ctx]. now rewrite size. }
    rewrite shape in source, target, ctx.
    destruct σ as [|x σ]; [apply arguments_length in source; discriminate|].
    destruct τ as [|y τ]; [apply arguments_length in target; discriminate|].
    apply arguments_ext_iff in source as [source _].
    apply arguments_ext_iff in target as [target _].
    rewrite identity_at_new_entry, morphism_context_new_entry in morphism by assumption.
    destruct h as [|f h]; [apply arguments_length in morphism; discriminate|].
    apply arguments_ext_iff in morphism as [morphism _].
    cbn [total]. rewrite size, mor. cbn [Nat.add skipn].
    exact (IH σ τ h tail (context_suffix Σ [_] _ ctx) source target morphism).
Qed.

Definition prefix_frames_formed Σ (es : list entry) :=
  forall earlier Γ d σ,
    length earlier <= length es -> operation_entries earlier ->
    derivable Σ (j_ctx (sg_ctx earlier ++ Γ)) ->
    derivable Σ (j_args Γ σ (sg_ctx earlier)) ->
    derivable Σ (j_ctx (morphism_frame (Sg d earlier) σ ++ Γ)).

Local Lemma located_operation_source_carrier es S j :
  operation_entries es -> source_comp_index es S = Some j ->
  exists i, S = var i /\ carrier_at es i.
Proof.
  intros fragment. destruct S as [i| | | | | | | | |]; try discriminate.
  cbn [source_comp_index]. unfold comp_index.
  destruct (locate es i) as [[[[later e] earlier] part]|] eqn:at_i; [|discriminate].
  intro selected.
  destruct e; try discriminate.
  - exists i. split; [reflexivity|]. apply is_carrier_iff. unfold is_carrier. now rewrite at_i.
  - unfold locate in at_i. apply locate_decomposition in at_i as (shape & _).
    cbn [app rev] in shape. subst es.
    pose proof (RecordedSignatureSyntax.operation_entry_shapes _ fragment) as shapes.
    apply Forall_app in shapes as [_ impossible]. inversion impossible. contradiction.
Qed.

Local Lemma ordinary_carrier_action_typed Σ Γ d es σ τ h S j :
  operation_entries es -> source_comp_index es S = Some j ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  let result := object_source_map d es σ τ h S in
  fst result = [sub (at_ σ) S] /\
  derivable Σ (j_tm Γ (snd result) (maps [sub (at_ σ) S] (sub (at_ τ) S))).
Proof.
  intros fragment selected source target morphism result.
  destruct (located_operation_source_carrier es S j fragment selected) as (i & -> & carrier_bound).
  assert (index : i < total entry_size es) by now apply carrier_at_inside.
  assert (widthσ : length σ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (widthτ : length τ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (nthσ : at_ σ i = nth i σ (var 0)) by (unfold at_; apply nth_indep; lia).
  assert (nthτ : at_ τ i = nth i τ (var 0)) by (unfold at_; apply nth_indep; lia).
  destruct carrier_bound as [later earlier].
  change (fst result = [at_ σ (total entry_size later)] /\
    derivable Σ (j_tm Γ (snd result) (maps [at_ σ (total entry_size later)] (at_ τ (total entry_size later))))).
  rewrite nthσ, nthτ.
  exact (carrier_object_source_map_typed Σ Γ d later earlier σ τ h source target morphism).
Qed.

Lemma typed_operation_source_at_record Σ Γ d es σ τ h ones X r :
  definitions_ok Σ -> operation_entries es -> operation_source es X (Some r) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) X star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  prefix_frames_formed Σ es ->
  exists f, source_map self_pull d es σ τ h ones (of_ty X (Some r)) =
    Some ([sub (at_ σ) X], f) /\
  derivable Σ (j_tm Γ f (maps [sub (at_ σ) X] (sub (at_ τ) X))).
Proof.
  intros checked fragment source_record typed source target morphism frames.
  inversion source_record as [|? ? recorded covariant guard]; subst.
  destruct recorded as [r_bound [S shape]].
  set (later := source_later es r). set (earlier := source_earlier es r).
  set (a := total entry_size later). set (b := total mor_size later).
  change (wk a S = X) in shape. subst X.
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  pose proof (term_context Σ _ _ _ typed) as formed.
  pose proof (recorded_signature_prefix Σ Γ d later earlier σ τ h ltac:(now rewrite layout)
    ltac:(now rewrite layout) ltac:(now rewrite layout) ltac:(now rewrite layout)
    ltac:(now rewrite layout)) as cut.
  cbv zeta in cut. fold a b in cut.
  destruct cut as (fragment_cut & formed_cut & source_cut & target_cut & morphism_cut).
  assert (width : a <= total entry_size es).
  { rewrite <- layout, total_entry_size_app. lia. }
  assert (σ_width : length σ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (τ_width : length τ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  set (s := skipn a σ). set (t := skipn a τ). set (k := skipn b h).
  set (P := Sg d earlier).
  fold s t k in source_cut, target_cut, morphism_cut.
  set (result := object_source_map d earlier s t k S).
  assert (action : fst result = [sub (at_ s) S] /\
    derivable Σ (j_tm Γ (snd result) (maps [sub (at_ s) S] (sub (at_ t) S)))).
  { destruct (source_comp_index earlier S) as [j|] eqn:selected.
    - exact (ordinary_carrier_action_typed Σ Γ d earlier s t k S j fragment_cut selected
        source_cut target_cut morphism_cut).
    - assert (short_scope : derivable Σ (j_tm (sg_ctx earlier ++ Γ) S star)).
      { set (front := firstn a (sg_ctx es)).
        assert (front_width : length front = a) by (unfold front; rewrite length_firstn, sg_ctx_length; lia).
        assert (signature_shape : front ++ sg_ctx earlier = sg_ctx es).
        { unfold front.
          assert (drop : skipn a (sg_ctx es) = sg_ctx earlier).
          { rewrite <- layout. apply signature_context_suffix. }
          now rewrite <- drop, firstn_skipn. }
        apply (strengthen_weakened_term Σ front (sg_ctx earlier ++ Γ) S star checked).
        rewrite app_assoc, signature_shape, front_width. exact typed. }
      assert (cov_cut : cov (dummies (total mor_size earlier) ++ earlier) [] None
        (wk (total mor_size earlier) S)).
      { unfold recorded_motive_target, source_at_record in guard. fold earlier a in guard.
        now rewrite unwk_wk in guard. }
      assert (contract : telescope_contracts Σ Γ (eMor P s) (morphism_frame P s) (morphism_point P s)).
      { apply ordinary_morphism_contraction.
        - now apply operation_signature_placement.
        - now apply operation_signature_premises.
        - exact source_cut. }
      assert (frame : derivable Σ (j_ctx (morphism_frame P s ++ Γ))).
      { apply frames; try assumption. unfold earlier, source_earlier. rewrite length_skipn. lia. }
      destruct (operation_signature_scopes Σ Γ d earlier checked fragment_cut formed_cut) as (placed & scope & display).
      pose proof (morphism_frame_arguments Σ Γ d earlier s t k placed scope display source_cut target_cut morphism_cut)
        as arguments.
      exact (object_naturality_source_typed Σ Γ d earlier s t k S checked selected cov_cut short_scope
        source_cut target_cut contract frame arguments). }
  change (exists f, Some (object_source_map d earlier s t k (unwk a (wk a S))) =
    Some ([sub (at_ σ) (wk a S)], f) /\ derivable Σ (j_tm Γ f
    (maps [sub (at_ σ) (wk a S)] (sub (at_ τ) (wk a S))))).
  rewrite unwk_wk, !instantiate_weakened_prefix_source by lia.
  fold s t result. destruct result as [inputs f]. cbn [fst snd] in action.
  destruct action as [-> derivation]. now exists f.
Qed.

Lemma typed_recorded_operation_plugs Σ Γ d es σ τ h ones Xs R :
  definitions_ok Σ -> operation_entries es -> Forall2 (operation_source es) Xs R ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) (map (sub (at_ σ)) Xs) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  prefix_frames_formed Σ es ->
  typed_input_plugs Σ Γ (map (sub (at_ τ)) Xs)
    (map (source_map self_pull d es σ τ h ones) (with_records Xs R)).
Proof.
  intros checked fragment records. induction records as [|X r Xs R record records IH];
    intros declared instantiated source target morphism frames.
  - constructor.
  - apply Forall_cons_iff in declared as [X_typed declared].
    cbn [map] in instantiated.
    apply Forall_cons_iff in instantiated as [Xσ_typed instantiated].
    change (typed_input_plugs Σ Γ (sub (at_ τ) X :: map (sub (at_ τ)) Xs)
      (source_map self_pull d es σ τ h ones (of_ty X r) ::
        map (source_map self_pull d es σ τ h ones) (with_records Xs R))).
    assert (tail : typed_input_plugs Σ Γ (map (sub (at_ τ)) Xs)
      (map (source_map self_pull d es σ τ h ones) (with_records Xs R))).
    { exact (IH declared instantiated source target morphism frames). }
    destruct r as [r|].
    + destruct (typed_operation_source_at_record Σ Γ d es σ τ h ones X r checked fragment record X_typed
        source target morphism frames) as [f [-> typed]].
      apply typed_plugs_insert; [constructor; [exact Xσ_typed|constructor]|exact typed|exact tail].
    + cbn [source_map]. now apply typed_plugs_skip.
Qed.
