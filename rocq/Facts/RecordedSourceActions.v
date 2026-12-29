(* The naturality branch of the kernel's ordinary recorded source action. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import AmbientOperationFormation CompleteSubstitution FiniteSubstitution
  MorphismTelescopeFormation NaturalityAmbient OrdinaryMorphismFormation
  PlacesAmbientSyntax Presupposition ProductProjectionTyping RenamingSound ResidualFormation
  RuleWidths SourceSubstitution Substitution SubstitutionJudgment TypingScope.
Import ListNotations.

Lemma substitute_relative_term Σ Γ T s t A :
  definitions_ok Σ -> derivable Σ (j_args Γ s T) ->
  derivable Σ (j_tm (T ++ Γ) t A) ->
  derivable Σ (j_tm Γ (t[! s]) (A[^ s])).
Proof.
  intros checked args typed.
  destruct (checked_arguments_scope Σ checked Γ s T args) as (base & _ & telescope & width).
  destruct (checked_term_scope Σ checked _ _ _ typed) as (_ & tm_scope & ty_scope).
  rewrite length_app, <- width in tm_scope, ty_scope.
  assert (same : sub (at_ (s ++ ids (length Γ))) t = sub (at_ s) t).
  { apply (sub_tm_agree _ _ _ _ tm_scope).
    intros i bound. unfold at_. destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
    - rewrite app_nth1 by exact inside. now apply nth_indep.
    - rewrite app_nth2 by lia. rewrite (nth_overflow s) by lia.
      transitivity (at_ (ids (length Γ)) (i - length s)).
      + apply nth_indep. unfold ids. rewrite length_map, length_seq. lia.
      + apply at_ids. lia. }
  rewrite <- same, <- (substitution_append_identity_type (length Γ) s A ty_scope).
  apply (substitute_complete_term Σ checked (T ++ Γ) Γ _ t A); [|exact typed].
  now apply (substitution_telescope_iff Σ Γ s T base telescope (term_context Σ _ _ _ typed)).
Qed.

Local Lemma object_source_body n m t :
  sub (fun x => if x <? n then var (m + x) else var (x + m)) t = wk m t.
Proof.
  rewrite wk_as_sub. apply SourceSubstitution.sub_agree. intro i.
  destruct (i <? n); [reflexivity|]. f_equal. lia.
Qed.

Lemma instantiate_shifted_structure_source m τ t h :
  length h = m -> sub (at_ (h ++ τ)) (wk m t) = sub (at_ τ) t.
Proof.
  intros width. rewrite substitute_weakened_morphism_term, <- width.
  apply SourceSubstitution.sub_agree, AmbientOperationFormation.at_right.
Qed.

Lemma morphism_frame_weakened_object Σ Γ d es σ Z :
  definitions_ok Σ -> derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) Z star) ->
  derivable Σ (j_tm (morphism_frame (Sg d es) σ ++ Γ) (wk (total mor_size es) Z) star).
Proof.
  intros checked formed typed.
  set (P := Sg d es). set (n := sg_size P).
  set (H := mor_ctx (wk_sg n P) (wks n σ) (vs 0 n) (wks n (one_mor d es σ))).
  assert (width : length H = total mor_size es).
  { unfold H. rewrite mor_ctx_length. apply RuleWidths.wk_signature_mor_length. }
  change (derivable Σ (j_ctx ((H ++ sg_ctx es) ++ Γ))) in formed.
  change (derivable Σ (j_tm ((H ++ sg_ctx es) ++ Γ) (wk (total mor_size es) Z) star)).
  rewrite <- app_assoc in formed |- *.
  pose proof (weaken_typed_term_aligned Σ (sg_ctx es ++ Γ) H Z star checked formed typed) as image.
  now rewrite width in image.
Qed.

Lemma morphism_frame_map_motive Σ Γ d es σ Xs Z :
  definitions_ok Σ -> derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) Xs ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) Z star) ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) Z) ->
  let P := Sg d es in
  let C := maps (map (wk (sg_size P + sg_mor P)) Xs) (wk (sg_mor P) Z) in
  derivable Σ (j_ty (morphism_frame P σ ++ Γ) C) /\ displayed_natural P C no_families.
Proof.
  intros checked formed inputs typed covariant P C. unfold C.
  split.
  - apply maps_formation_iff. split; [exact formed|]. split.
    + now apply morphism_frame_weakened_object.
    + apply Forall_map. eapply Forall_impl; [|exact inputs].
      intros X typed_X.
      pose proof (weaken_typed_term_aligned Σ Γ (morphism_frame P σ) X star checked formed typed_X) as image.
      now rewrite morphism_frame_width in image.
  - apply displayed_maps; [exact I| |exact covariant].
    cbn [base_type fst]. unfold P. cbn [sg_mor entries].
    rewrite total_entry_size_app, morphism_dummies_width, (Nat.add_comm (total mor_size es)).
    apply Forall_map, Forall_forall. intros X _. now exists X.
Qed.

Theorem object_naturality_source_typed Σ Γ d es σ τ h S :
  definitions_ok Σ ->
  source_comp_index es S = None ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) S) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) S star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ)
    (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame (Sg d es) σ)) ->
  let result := object_source_map d es σ τ h S in
  fst result = [sub (at_ σ) S] /\
  derivable Σ (j_tm Γ (snd result) (maps [sub (at_ σ) S] (sub (at_ τ) S))).
Proof.
  intros checked no_component target_cov typed source target contract formed args result.
  set (P := Sg d es). set (n := total entry_size es). set (m := total mor_size es).
  set (V := sub (at_ σ) S). set (C := maps [wk (n + m) V] (wk m S)).
  assert (V_typed : derivable Σ (j_tm Γ V star)).
  { unfold V. exact (substitute_relative_term Σ Γ (sg_ctx es) σ S star checked source typed). }
  assert (σ_width : length σ = n).
  { unfold n. rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (τ_width : length τ = n).
  { unfold n. rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (actual_width : length (h ++ τ) = n + m).
  { change (length (h ++ τ) = sg_size P + sg_mor P). rewrite <- (morphism_frame_width P σ).
    exact (arguments_length _ _ _ _ args). }
  assert (h_width : length h = m).
  { rewrite length_app, τ_width in actual_width. lia. }
  assert (ones_width : length (one_mor d es σ) = m) by apply one_mor_length.
  destruct (morphism_frame_map_motive Σ Γ d es σ [V] S
    checked formed ltac:(now constructor) typed target_cov) as [motive_typed guard].
  assert (instance : forall k t, length k = m -> length t = n ->
    C[^k ++ t] = maps [V] (sub (at_ t) S)).
  { intros k t width_k width_t. unfold C.
    change (maps [sub (at_ (k ++ t)) (wk (n+m) V)] (sub (at_ (k ++ t)) (wk m S)) =
      maps [V] (sub (at_ t) S)).
    rewrite (instantiate_shifted_structure_source m t S k width_k).
    rewrite instantiate_weakened_telescope_term; [reflexivity|rewrite length_app, width_k, width_t; lia]. }
  assert (point : derivable Σ (j_tm Γ (id_ob V) (C[^ morphism_point P σ]))).
  { unfold morphism_point. change (dir_of P) with d. change (entries P) with es.
    rewrite instance by assumption. now apply object_identity_typed. }
  destruct (ordinary_morphism_contraction_rules Σ Γ P σ C (id_ob V) contract motive_typed guard point)
    as [_ action].
  specialize (action _ args). rewrite instance in action by assumption.
  unfold result, object_source_map. rewrite no_component. cbv beta iota zeta.
  rewrite object_source_body. fold V C P. split; [reflexivity|exact action].
Qed.
