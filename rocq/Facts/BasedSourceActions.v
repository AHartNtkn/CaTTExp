(* Object source actions along the actual prefixes of a checked signature. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes CarrierSourceFormation ElMorphismPrefixFormation
  MorphismPrefixFormation MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax
  Presupposition RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions
  RuleWidths SimultaneousWhiskArguments SourceMap SourceSubstitution SubstitutionJudgment WeakeningReflection.
Import ListNotations.

Lemma checked_signature_suffix Σ Γ d later es :
  any_signature (Sg d (later ++ es)) -> Forall (derivable Σ) (sg_ok Γ (Sg d (later ++ es))) ->
  any_signature (Sg d es) /\ Forall (derivable Σ) (sg_ok Γ (Sg d es)).
Proof.
  induction later as [|e later IH]; cbn [app]; intros placed checked; [now split|].
  apply IH; [now apply any_signature_tail in placed|now apply checked_signature_premises_tail in checked].
Qed.

Local Lemma source_lookup_at Σ Γ es args i :
  derivable Σ (j_args Γ args (sg_ctx es)) -> i < total entry_size es ->
  at_ args i = nth i args (var 0).
Proof.
  intros typed inside. pose proof (arguments_length _ _ _ _ typed) as width.
  rewrite sg_ctx_length in width. unfold at_. apply nth_indep. lia.
Qed.

Local Lemma computed_el_object_index later es v s :
  source_comp_index (later ++ el v s :: es) (var (total entry_size later + (fib_size - 1))) =
  Some (total mor_size later + (mor_size (el v s) - 1)).
Proof.
  cbn [source_comp_index]. unfold comp_index, locate.
  rewrite (locate_after_prefix later (el v s) es [] (fib_size - 1)) by (change (7 < 8); lia).
  cbn [fib_size mor_size Nat.sub Nat.eqb]. rewrite app_nil_r.
  f_equal. exact (f_equal (fun n => n + 3) (CarrierSourceFormation.total_reverse mor_size later)).
Qed.

Theorem checked_object_component_source_typed Σ Γ d es σ τ h S j :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  source_comp_index es S = Some j ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  let result := object_source_map d es σ τ h S in
  fst result = [sub (at_ σ) S] /\
  derivable Σ (j_tm Γ (snd result) (maps [sub (at_ σ) S] (sub (at_ τ) S))).
Proof.
  intros checked placement premises selected source target morphism result.
  destruct S as [i| | | | | | | | |]; try discriminate.
  assert (found : exists later e earlier p,
    locate es i = Some (later, e, earlier, p) /\
    (e = carrier \/ exists v s, e = el v s /\ S p = fib_size)).
  {
    cbn [source_comp_index] in selected. unfold comp_index in selected.
    destruct (locate es i) as [[[[later e] earlier] p]|] eqn:layout; try discriminate.
    destruct e as [| |v s| | | | | | | |]; try discriminate.
    - do 4 eexists. split; [reflexivity|now left].
    - destruct (S p =? fib_size) eqn:total_part; [|discriminate].
      apply Nat.eqb_eq in total_part.
      do 4 eexists. split; [reflexivity|right; now do 2 eexists].
  }
  destruct found as (later & e & older & p & located & shape).
  unfold locate in located.
  destruct (locate_decomposition _ _ _ _ _ _ _ located) as (layout & within & position).
  cbn [rev app total Nat.add] in layout, position.
  subst es. set (front := rev later) in *.
  rewrite <- (reversed_entry_width later) in position. fold front in position.
  subst i.
  assert (inside : total entry_size front + p < total entry_size (front ++ e :: older)).
  { rewrite total_entry_size_app. cbn [total]. lia. }
  assert (σ_lookup := source_lookup_at Σ Γ _ σ _ source inside).
  assert (τ_lookup := source_lookup_at Σ Γ _ τ _ target inside).
  change (fst result = [at_ σ (total entry_size front + p)] /\
    derivable Σ (j_tm Γ (snd result) (maps [at_ σ (total entry_size front + p)]
      (at_ τ (total entry_size front + p))))).
  rewrite σ_lookup, τ_lookup.
  destruct shape as [-> | (v & s & -> & total_part)].
  - assert (zero : p = 0) by (cbn [entry_size] in within; lia). subst p.
    unfold result. rewrite Nat.add_0_r.
    exact (carrier_object_source_map_typed Σ Γ d front older σ τ h source target morphism).
  - assert (last : p = fib_size - 1) by (cbn [fib_size] in *; lia). subst p.
    set (i := fib_size - 1) in *.
    set (a := total entry_size front) in *.
    set (b := total mor_size front) in *.
    set (u := skipn a σ). set (t := skipn a τ). set (k := skipn b h).
    assert (args_ctx : derivable Σ (j_ctx (sg_ctx (front ++ el v s :: older) ++ Γ)))
      by exact (Forall_inv premises).
    destruct (typed_signature_prefix Σ Γ d front (el v s :: older) σ τ h
      args_ctx source target morphism) as (_ & src & tgt & mor).
    destruct (checked_signature_suffix Σ Γ d front (el v s :: older) placement premises)
      as [placed_tail premises_tail].
    destruct (any_signature_entries _ placed_tail) as [bz placed].
    destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked placed_tail premises_tail)
      as [scope display].
    pose proof (el_total_source_map_typed Σ Γ AnySignature bz d v s older u t k
      placed scope display src tgt mor) as [_ map_typed].
    split.
    + unfold result, object_source_map. change ([at_ σ (a+i)] = [nth (a+i) σ (var 0)]). now rewrite σ_lookup.
    + change (derivable Σ (j_tm Γ (nth (mor_size (el v s) - 1) k (var 0))
        (maps [nth i u (var 0)] (nth i t (var 0))))) in map_typed.
      unfold result, object_source_map. rewrite computed_el_object_index. cbn [snd].
      unfold u, t, k in map_typed. now rewrite !nth_skipn in map_typed.
Qed.

(* A recorded cut may end within the initial carrier block. Actual (mor)
   premises are inherited by all these suffixes, even when their shape
   differs from the full signature. *)
Definition checked_suffix_frames Σ Γ d es : Prop :=
  forall later earlier s, later ++ earlier = es ->
  derivable Σ (j_args Γ s (sg_ctx earlier)) ->
  derivable Σ (j_ctx (morphism_frame (Sg d earlier) s ++ Γ)).

Lemma checked_recorded_object_source_typed Σ Γ d es σ τ h ones X r :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  operation_source es X (Some r) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) X star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  exists f, source_map self_pull d es σ τ h ones (of_ty X (Some r)) =
    Some ([sub (at_ σ) X], f) /\
  derivable Σ (j_tm Γ f (maps [sub (at_ σ) X] (sub (at_ τ) X))).
Proof.
  intros checked placed premises record typed src tgt mor frames.
  inversion record as [|X' r' lowered covariance guard]; subst.
  destruct lowered as [_ [S lowered]].
  set (later := source_later es r). set (earlier := source_earlier es r).
  set (a := total entry_size later). set (b := total mor_size later).
  change (wk a S = X) in lowered. subst X.
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  assert (width : a <= total entry_size es) by (rewrite <- layout, total_entry_size_app; lia).
  assert (σ_width : length σ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (τ_width : length τ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  set (s := skipn a σ). set (t := skipn a τ). set (k := skipn b h).
  assert (cut : derivable Σ (j_args Γ s (sg_ctx earlier)) /\
    derivable Σ (j_args Γ t (sg_ctx earlier)) /\
    derivable Σ (j_args Γ k (mor_ctx (Sg d earlier) s t (one_mor d earlier s)))).
  {
    exact (Logic.proj2 (typed_signature_prefix Σ Γ d later earlier σ τ h
      ltac:(rewrite layout; exact (Forall_inv premises))
      ltac:(now rewrite layout) ltac:(now rewrite layout) ltac:(now rewrite layout))).
  }
  destruct cut as (source & target & morphism).
  destruct (checked_signature_suffix Σ Γ d later earlier
    ltac:(now rewrite layout) ltac:(now rewrite layout)) as (placed_cut & premises_cut).
  set (result := object_source_map d earlier s t k S).
  assert (action : fst result = [sub (at_ s) S] /\
    derivable Σ (j_tm Γ (snd result) (maps [sub (at_ s) S] (sub (at_ t) S)))).
  {
    destruct (source_comp_index earlier S) as [j|] eqn:selected.
    - exact (checked_object_component_source_typed Σ Γ d earlier s t k S j
        checked placed_cut premises_cut selected source target morphism).
    - assert (lowered_typed : derivable Σ (j_tm (sg_ctx earlier ++ Γ) S star)).
      {
        set (front := firstn a (sg_ctx es)).
        assert (front_width : length front = a) by (unfold front; rewrite length_firstn, sg_ctx_length; lia).
        assert (display : front ++ sg_ctx earlier = sg_ctx es).
        {
          assert (drop : skipn a (sg_ctx es) = sg_ctx earlier).
          { rewrite <- layout. apply signature_context_suffix. }
          unfold front. now rewrite <- drop, firstn_skipn.
        }
        apply (strengthen_weakened_term Σ front (sg_ctx earlier ++ Γ) S star checked).
        rewrite app_assoc, display, front_width. exact typed.
      }
      unfold recorded_motive_target, source_at_record in guard. fold earlier a in guard.
      rewrite unwk_wk in guard.
      pose proof (ordinary_morphism_contraction Σ Γ (Sg d earlier) s placed_cut premises_cut source) as contract.
      destruct (any_signature_entries _ placed_cut) as [bz placement].
      destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked placed_cut premises_cut)
        as [scope display].
      pose proof (morphism_frame_arguments_at_placement Σ Γ d earlier s t k placement scope display source
        target morphism) as args.
      exact (object_naturality_source_typed Σ Γ d earlier s t k S checked selected guard lowered_typed
        source target contract (frames later earlier s layout source) args).
  }
  change (exists f, Some (object_source_map d earlier s t k (unwk a (wk a S))) =
    Some ([sub (at_ σ) (wk a S)], f) /\ derivable Σ (j_tm Γ f
    (maps [sub (at_ σ) (wk a S)] (sub (at_ τ) (wk a S))))).
  rewrite unwk_wk, !instantiate_weakened_prefix_source by lia.
  fold s t result. destruct result as [inputs f]. cbn [fst snd] in action.
  destruct action as [-> typed_action]. now exists f.
Qed.

Theorem checked_recorded_operation_plugs Σ Γ d es σ τ h ones Xs R :
  definitions_ok Σ -> any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall2 (operation_source es) Xs R ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  typed_input_plugs Σ Γ (map (sub (at_ τ)) Xs)
    (map (source_map self_pull d es σ τ h ones) (with_records Xs R)).
Proof.
  intros checked placed premises records. induction records as [|X r Xs R record records IH];
    intros declared source target morphism frames.
  - constructor.
  - apply Forall_cons_iff in declared as [typed declared].
    change (typed_input_plugs Σ Γ (sub (at_ τ) X :: map (sub (at_ τ)) Xs)
      (source_map self_pull d es σ τ h ones (of_ty X r) ::
        map (source_map self_pull d es σ τ h ones) (with_records Xs R))).
    destruct r as [r|].
    + destruct (checked_recorded_object_source_typed Σ Γ d es σ τ h ones X r
        checked placed premises record typed source target morphism frames) as [f [-> action]].
      apply typed_plugs_insert; [|exact action|now apply IH].
      constructor; [exact (substitute_relative_term Σ Γ (sg_ctx es) σ X star checked source typed)|constructor].
    + cbn [source_map]. apply typed_plugs_skip. now apply IH.
Qed.
