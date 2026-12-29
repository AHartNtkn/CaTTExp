(* Transport of the input and guard of signature contractions. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionNameSupport ContractionRank ContractionSignatureSupport
  ContractionSignatureTelescopeSupport ContractionSupportInduction ContractionTelescopeSupport
  ContractionTypedAgreement ContractionTypedSupport FibrationSubstitution NaturalityPremiseActions PlacesAmbientNaturality PlacesAmbientPlacement Presupposition RuleWidths RenamingContractions RenamingInduction RenamingSound SubstitutionJudgment
  SignatureContractionSubstitution SignaturePlacedContextSubstitution SignatureSourceSubstitution
  SubstitutionInduction SupportedContractionSubstitution SupportedFlatArguments
  SupportedSubstitution SupportedSubstitutionRows SupportedSubstitutionSignature TypedSignaturePremises.

Local Lemma supported_signature_contraction_inputs Σ Γ Δ W f d es m s ps :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_substitution Σ Γ Δ W f ->
  all_entries m [] [] None es ->
  List.incl (tm_names (length Γ) (gen (Sg d es) 0) ++ argument_names (length Γ) s) W ->
  subst_ok Γ s (sg_ctx es) = Some ps ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall (supported_substitution_preserves_at Σ) (sg_ok Γ (Sg d es) ++ ps) ->
  Forall (supported_context_suffix_at Σ) (sg_ok Γ (Sg d es) ++ ps) ->
  scoped_ctx (length Γ) (sg_ctx es) /\
  Forall (derivable Σ) (sg_ok Δ (sub_sg f (Sg d es))) /\
  exists qs, subst_ok Δ (sub_args f s) (sg_ctx (entries (sub_sg f (Sg d es)))) = Some qs /\
    Forall (derivable Σ) qs.
Proof.
  intros checked weaken typed placed used row actual IH suffixes.
  pose proof (ContractionSignatureTelescopeSupport.checked_signature_context Σ Γ d es checked actual)
    as context.
  apply Forall_app in IH as [signature_IH args_IH].
  apply Forall_app in suffixes as [signature_suffixes _].
  split; [exact context|]. split.
  - apply (supported_signature_ok Σ Γ Δ W f d es m checked weaken typed placed);
      [|exact actual|exact signature_IH|exact signature_suffixes].
    intros x member. apply used, in_or_app. now left.
  - rewrite (placed_signature_context_action f d m [] [] None es placed [] es eq_refl).
    exact (supported_flat_arguments Σ Γ Δ W f s (sg_ctx es) ps typed context
      (supported_signature_argument_names Γ W d es m s placed used) row args_IH).
Qed.

Local Lemma checked_contraction_telescope_support Σ Γ E K :
  definitions_ok Σ -> contracts_to Γ E = Some K ->
  Forall (derivable Σ) (premises K) ->
  telescope_dependency_support Γ E K.
Proof.
  intros checked row original.
  assert (signature : checked_signature_display_support Σ).
  { intros G d m es. exact (placed_signature_names_closed Σ G d m es checked). }
  apply (ContractionTypedAgreement.checked_telescope_support_from_signatures Σ
    checked signature Γ E K row original).
  eapply Forall_impl; [|exact original].
  exact (typed_derivation_support_from_other_rows Σ checked
    (other_rows_from_signature_display Σ checked signature)).
Qed.

Lemma supported_lift_contraction_input Σ P s :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_contraction_input Σ (eLift P s).
Proof.
  intros checked weaken Γ Δ W f K typed row used original IH suffixes.
  pose proof (contraction_input_scoped Σ Γ _ _ checked row original) as [scope _].
  destruct P as [d es].
  destruct (subst_ok Γ s (sg_ctx es)) as [ps|] eqn:args.
  2: { destruct d; cbn [contracts_to dir_of entries] in row; now rewrite args in row. }
  assert (premise_list :
    premises K = j_side (s_signature (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps).
  { destruct d; pose proof row as selected; cbn [contracts_to dir_of entries] in selected;
    rewrite args in selected; now injection selected as <-. }
  pose proof (checked_contraction_telescope_support Σ Γ _ _ checked row original)
    as (_ & display & point).
  rewrite premise_list in original, IH, suffixes.
  pose proof (derivable_side_holds Σ _ (Forall_inv original)) as placed.
  change (first_or_last (Sg d es)) in placed.
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placed. now inversion placed. }
  pose proof (Forall_inv_tail original) as actual. apply Forall_app in actual as [actual _].
  assert (names : List.incl (tm_names (length Γ) (gen (Sg d es) 0) ++ argument_names (length Γ) s) W).
  { intros x member. apply used.
    exact (Logic.proj2 (ContractionSignatureTelescopeSupport.signature_telescope_name_support
      (length Γ) (Sg d es) s (eLift (Sg d es) s)
      (fun image => ContractionSignatureTelescopeSupport.lift_telescope_fixed image (Sg d es) s)
      x) member). }
  destruct (supported_signature_contraction_inputs Σ Γ Δ W f d es _ s ps checked weaken typed
    entries_ok names args actual (Forall_inv_tail IH) (Forall_inv_tail suffixes))
    as (context & signature_ok & qs & args_image & typed_args).
  destruct (checked_lift_contraction_image Σ Γ Δ f d es s ps qs K
    placed scope context row args args_image signature_ok typed_args)
    as (K' & image & telescope_image & point_image & core).
  exists K'. repeat split; try assumption.
  - intros x member. now apply used, display.
  - intros x member. now apply used, point.
Qed.

Lemma supported_morphism_contraction_input Σ P s :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_contraction_input Σ (eMor P s).
Proof.
  intros checked weaken Γ Δ W f K typed row used original IH suffixes.
  pose proof (contraction_input_scoped Σ Γ _ _ checked row original) as [scope _].
  destruct P as [d es].
  destruct (subst_ok Γ s (sg_ctx es)) as [ps|] eqn:args.
  2: { cbn [contracts_to entries] in row. now rewrite args in row. }
  assert (premise_list :
    premises K = j_side (s_any (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps).
  { pose proof row as selected; cbn [contracts_to entries] in selected;
    rewrite args in selected; now injection selected as <-. }
  pose proof (checked_contraction_telescope_support Σ Γ _ _ checked row original)
    as (_ & display & point).
  rewrite premise_list in original, IH, suffixes.
  pose proof (derivable_side_holds Σ _ (Forall_inv original)) as placed.
  change (any_signature (Sg d es)) in placed.
  pose proof (Forall_inv_tail original) as actual. apply Forall_app in actual as [actual _].
  assert (names : List.incl (tm_names (length Γ) (gen (Sg d es) 0) ++ argument_names (length Γ) s) W).
  { intros x member. apply used.
    exact (Logic.proj2 (ContractionSignatureTelescopeSupport.signature_telescope_name_support
      (length Γ) (Sg d es) s (eMor (Sg d es) s)
      (fun image => ContractionSignatureTelescopeSupport.morphism_telescope_fixed image (Sg d es) s)
      x) member). }
  destruct (supported_signature_contraction_inputs Σ Γ Δ W f d es _ s ps checked weaken typed
    (Logic.proj1 placed) names args actual (Forall_inv_tail IH) (Forall_inv_tail suffixes))
    as (context & signature_ok & qs & args_image & typed_args).
  destruct (checked_morphism_contraction_image Σ Γ Δ f d es s ps qs K
    placed scope context row args args_image signature_ok typed_args)
    as (K' & image & telescope_image & point_image & core).
  exists K'. repeat split; try assumption.
  - intros x member. now apply used, display.
  - intros x member. now apply used, point.
Qed.

Local Lemma morphism_motive_condition Γ M P s K C :
  motive_tel M = eMor P s -> contracts_to Γ (motive_tel M) = Some K ->
  motive_condition Γ K M C = j_natural (telescope K ++ Γ) P C (motive_data M).
Proof.
  destruct M as [E|Q args sources d F G]; cbn [motive_tel motive_data motive_condition].
  - intros -> row. now rewrite (contraction_condition_at _ _ _ _ row).
  - now intros [= -> ->] _.
Qed.

Local Lemma displayed_premise_support Γ T M P C W J :
  length T = tel_size (motive_tel M) ->
  displayed_natural P C (motive_data M) ->
  List.incl (motive_names (length Γ) M) W ->
  In J (natural_data_ok (T ++ Γ) (motive_data M)) ->
  List.incl (local_typing_names (T ++ Γ) J) (framed_support (length T) W).
Proof.
  intros width valid supported member i used.
  apply framed_support_member.
  destruct (Nat.lt_ge_cases i (length T)) as [protected|ambient]; [now left|].
  pose proof (local_typing_name_bound _ _ _ used) as bound. rewrite length_app in bound.
  set (x := i - length T).
  assert (same : i = length T + x) by (unfold x; lia).
  assert (within : x < length Γ) by lia.
  right. exists x. split; [exact same|].
  apply supported.
  apply (Logic.proj2 (ContractionTelescopeSupport.motive_names_split Γ T M P C x width valid within)).
  apply in_or_app. right. unfold ContractionTelescopeSupport.motive_premise_names.
  apply in_flat_map. exists J. split; [exact member|].
  destruct (ContractionTelescopeSupport.natural_data_premise_context _ _ _ member) as (t & A & ->).
  unfold ContractionSignatureSupport.premise_names. rewrite length_app, Nat.add_sub.
  apply (Logic.proj2 (ContractionSignatureSupport.project_support_member _ _ _)).
  now rewrite <- same.
Qed.

Local Lemma supported_morphism_naturality_guard Σ M P s :
  definitions_ok Σ -> typed_term_weakening Σ -> motive_tel M = eMor P s ->
  supported_contraction_guard Σ M.
Proof.
  intros checked weaken shape Γ Δ W f K K' C typed row image telescope_image annotation frame _
    source_motive target_motive _ transport.
  assert (shape' : motive_tel (sub_motive f M) = eMor (sub_sg f P) (sub_args f s)).
  { now rewrite RenamingSyntax.motive_tel_substitution, shape. }
  rewrite (morphism_motive_condition _ _ _ _ _ _ shape row) in transport.
  rewrite (morphism_motive_condition _ _ _ _ _ _ shape' image).
  destruct transport as (valid & _ & IH).
  pose proof (contraction_telescope_length _ _ _ row) as width.
  assert (order : sg_mor P + sg_size P = tel_size (motive_tel M)).
  { rewrite shape. cbn [tel_size]. apply Nat.add_comm. }
  rewrite telescope_image in target_motive.
  destruct covariance_and_star_terms_ambient as [covariance star_terms].
  pose proof (displayed_natural_ambient_substitution star_terms covariance f P C (motive_data M) valid)
    as natural_image.
  rewrite order, <- width in natural_image.
  rewrite telescope_image, motive_data_substitution, <- width.
  eapply derive; [apply r_natural; exact natural_image|].
  eapply supported_local_premises.
  - apply supported_substitution_prefix; [exact checked|exact weaken|exact typed|exact frame| |].
    + exact (type_context Σ _ _ source_motive).
    + exact (type_context Σ _ _ target_motive).
  - apply natural_data_ok_local.
  - exact (Logic.proj2 (supported_natural_data_premises_ordinary Σ (telescope K ++ Γ) (motive_data M)) IH).
  - intros J member. exact (displayed_premise_support Γ (telescope K) M P C W J width valid annotation member).
  - exact (natural_data_ok_substitution _ _ _ P C _ valid).
Qed.

(* [j_natural] is handled by the morphism row with its computed frame.
   The exported consequences below concern types and terms. *)
Local Theorem derivable_supported_substitution_aligned Σ :
  definitions_ok Σ ->
  forall J, derivable Σ J ->
  supported_substitution_preserves_at Σ J /\ supported_context_suffix_at Σ J.
Proof.
  intros checked.
  assert (weaken : typed_term_weakening Σ).
  { intros Δ F t A. exact (weaken_typed_term_aligned Σ Δ F t A checked). }
  apply derivable_supported_substitution_from_signature_rows; [exact checked|exact weaken|].
  intros Γ t A ps signature_row row premises IH suffixes.
  destruct t as [i|T B s|h s|E C p s|E C p|b g B x y t s s' l r|P i|P s i
                |Xs Ys B bs p q r i|left B C Ws t i]; try contradiction.
  - destruct E as [E|P args sources d F G].
    2: {
      eapply supported_con_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      - apply supported_morphism_contraction_input; assumption.
      - eapply supported_morphism_naturality_guard; [exact checked|exact weaken|reflexivity].
    }
    destruct E as [left g B q|P args|P args|Xs Ys B bs x y z|left B Z Ws t]; try contradiction.
    + eapply supported_con_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * now apply supported_lift_contraction_input.
      * apply supported_nonmorphism_contraction_guard. discriminate.
    + eapply supported_con_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * now apply supported_morphism_contraction_input.
      * eapply supported_morphism_naturality_guard; [exact checked|exact weaken|reflexivity].
  - destruct E as [E|P args sources d F G].
    2: {
      eapply supported_conb_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      - apply supported_morphism_contraction_input; assumption.
      - eapply supported_morphism_naturality_guard; [exact checked|exact weaken|reflexivity].
    }
    destruct E as [left g B q|P args|P args|Xs Ys B bs x y z|left B Z Ws t]; try contradiction.
    + eapply supported_conb_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * now apply supported_lift_contraction_input.
      * apply supported_nonmorphism_contraction_guard. discriminate.
    + eapply supported_conb_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * now apply supported_morphism_contraction_input.
      * eapply supported_morphism_naturality_guard; [exact checked|exact weaken|reflexivity].
  - exact (supported_generator_aligned Σ Γ P i A ps checked weaken row premises IH suffixes).
  - exact (supported_lift_aligned Σ Γ P s i A ps checked weaken row premises IH suffixes).
Qed.

Theorem supported_type_and_term_substitution Σ :
  definitions_ok Σ ->
  (forall Γ A, derivable Σ (j_ty Γ A) ->
    supported_substitution_preserves_at Σ (j_ty Γ A)) /\
  (forall Γ t A, derivable Σ (j_tm Γ t A) ->
    supported_substitution_preserves_at Σ (j_tm Γ t A)).
Proof.
  intros checked. split.
  - intros Γ A typed. exact (Logic.proj1
      (derivable_supported_substitution_aligned Σ checked _ typed)).
  - intros Γ t A typed. exact (Logic.proj1
      (derivable_supported_substitution_aligned Σ checked _ typed)).
Qed.
