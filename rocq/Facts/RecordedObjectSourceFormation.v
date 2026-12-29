(* Morphism actions at explicitly recorded prefixes for ambient sources. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations LiftCarrierFormation
  LiftRenaming OrdinaryMorphismFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping RenamingSound RenamingSyntax
  ResidualFormation RuleWidths SignatureContextSubstitution SignaturePrefixes
  SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming TypingScope.
Import ListNotations.

(* An ambient object can still have a nonempty source record. The kernel then
   uses (mor) over the recorded prefix even though the target stays fixed. *)
Lemma ambient_recorded_object_source Σ Γ d es σ τ h X :
  let P := Sg d es in
  let n := sg_size P in
  let m := sg_mor P in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame P σ)) ->
  let result := object_source_map d es σ τ h (wk n X) in
  fst result = [X] /\
  derivable Σ (j_tm Γ (snd result) (maps [X] X)).
Proof.
  intros P n m checked typed source contract frame args result.
  assert (width_σ : length σ = n).
  { unfold n, sg_size, P. change (length σ = total entry_size es).
    rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (identity_width : length (morphism_point P σ) = n + m).
  { unfold morphism_point. rewrite length_app, one_mor_length, width_σ. unfold m, sg_mor, P. cbn [entries]. lia. }
  assert (args_width : length (h ++ τ) = n + m).
  { unfold n, m. rewrite <- (morphism_frame_width P σ). exact (arguments_length _ _ _ _ args). }
  assert (instantiated : sub (at_ σ) (wk n X) = X).
  { rewrite substitute_weakened_morphism_term. apply sub_tm_identity. intro j. now apply morphism_arguments_lookup_ambient. }
  assert (no_component : source_comp_index es (wk n X) = None).
  { destruct X; try reflexivity.
    apply SourceMap.comp_index_outside. change (n <= n + n0). lia. }
  assert (body : sub (fun x => if x <? n then var (m + x) else var (x + m)) (wk n X) = wk (n + m) X).
  { rewrite substitute_weakened_morphism_term, wk_as_sub. apply SourceSubstitution.sub_agree. intro j.
    assert (outside : (n + j <? n) = false) by (apply Nat.ltb_ge; lia).
    rewrite outside. f_equal. lia. }
  unfold result, object_source_map. cbv beta iota zeta. fold n m.
  rewrite instantiated, no_component. cbv beta iota zeta.
  change (total entry_size es) with n. change (total mor_size es) with m. rewrite body.
  cbn [fst snd]. split; [reflexivity|].
  set (C := maps [wk (n + m) X] (wk (n + m) X)).
  assert (formed : derivable Σ (j_ty (morphism_frame P σ ++ Γ) C)).
  { apply maps_formation_iff. split; [exact frame|].
    pose proof (weaken_typed_term_aligned Σ Γ _ X star checked frame typed) as image.
    rewrite morphism_frame_width in image. unfold n, m, C.
    split; [exact image|constructor; [exact image|constructor]]. }
  assert (natural : displayed_natural P C no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies m ++ es))) [wk (n + m) X]).
      rewrite total_entry_size_app, morphism_dummies_width. change (total entry_size es) with n.
      rewrite (Nat.add_comm m). constructor; [now exists X|constructor].
    - apply cov_fixed, fixed_over.
      change (over_ctx (total entry_size ((dummies m ++ es) ++ [])) (wk (n + m) X)).
      rewrite app_nil_r, total_entry_size_app, morphism_dummies_width. change (total entry_size es) with n.
      rewrite (Nat.add_comm m). now exists X. }
  assert (instantiate : forall s, length s = n + m -> C[^ s] = maps [X] X).
  { intros s width. unfold C.
    change (maps [sub (at_ s) (wk (n+m) X)] (sub (at_ s) (wk (n+m) X)) = maps [X] X).
    rewrite substitute_weakened_morphism_term.
    rewrite sub_tm_identity; [reflexivity|intro j; now apply morphism_arguments_lookup_ambient]. }
  assert (point : derivable Σ (j_tm Γ (id_ob X) (C[^ morphism_point P σ]))).
  { rewrite instantiate by exact identity_width. now apply object_identity_typed. }
  destruct (ordinary_morphism_contraction_rules Σ Γ P σ C (id_ob X) contract formed natural point)
    as [_ action].
  specialize (action (h ++ τ) args). now rewrite instantiate in action by exact args_width.
Qed.

Theorem ambient_source_at_recorded_prefix Σ Γ d es r σ τ h ones X :
  let later := firstn (length es - r) es in
  let earlier := skipn (length es - r) es in
  let P := Sg d earlier in
  let s := skipn (total entry_size later) σ in
  let t := skipn (total entry_size later) τ in
  let k := skipn (total mor_size later) h in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_args Γ s (sg_ctx earlier)) ->
  telescope_contracts Σ Γ (eMor P s) (morphism_frame P s) (morphism_point P s) ->
  derivable Σ (j_ctx (morphism_frame P s ++ Γ)) ->
  derivable Σ (j_args Γ (k ++ t) (morphism_frame P s)) ->
  exists f,
    source_map self_pull d es σ τ h ones (of_ty (wk (total entry_size es) X) (Some r)) =
    Some ([X], f) /\ derivable Σ (j_tm Γ f (maps [X] X)).
Proof.
  intros later earlier P s t k checked typed source contract frame args.
  pose proof (ambient_recorded_object_source Σ Γ d earlier s t k X checked typed source
    contract frame args) as [input term_typed].
  assert (full_width : total entry_size es = total entry_size later + total entry_size earlier).
  { rewrite <- total_entry_size_app. unfold later, earlier. now rewrite firstn_skipn. }
  cbn [source_map]. fold later earlier s t k.
  rewrite full_width, <- wk_add, unwk_wk.
  set (result := object_source_map d earlier s t k (wk (total entry_size earlier) X)) in *.
  change (fst result = [X]) in input.
  change (derivable Σ (j_tm Γ (snd result) (maps [X] X))) in term_typed.
  destruct result as [inputs f]. cbn [fst snd] in input, term_typed. subst inputs.
  now exists f.
Qed.
