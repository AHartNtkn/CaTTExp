(* Support-restricted substitution of displayed signatures and their premises. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionNameSupport ContractionRank
  ContractionSignatureRecovery ContractionSignatureResults ContractionSignatureSupport ContractionTypedSupport
  GeneratorRenaming LiftRenaming NamedTermSubstitution PlacesAmbientPlacement Presupposition RenamingInduction RuleWidths ScopeTraversal
  SignatureInversePremises SignaturePlacedContextSubstitution SignaturePremiseRenaming SignatureSourceSubstitution SourceSubstitution
  SubstitutionInduction SubstitutionJudgment SupportedSubstitution SupportedSubstitutionRows TypingScope.

Local Lemma ambient_context_names_suffix n F T :
  List.incl (ambient_context_names n T) (ambient_context_names n (F ++ T)).
Proof.
  induction F as [|A F IH]; [exact (fun _ found => found)|].
  intros x used. cbn [app ambient_context_names]. apply in_or_app. now right; apply IH.
Qed.

Local Lemma generator_signature_names n P i :
  List.incl (tm_names n (gen P 0)) (tm_names n (gen P i)).
Proof.
  intros x used.
  pose proof (tm_name_bound _ _ _ used) as bound.
  destruct (in_dec Nat.eq_dec x (tm_names n (gen P i))) as [present|absent]; [exact present|].
  exfalso. apply (Logic.proj2 (tm_name_detection n (gen P 0) x bound)); [|exact used].
  pose proof (Logic.proj1 (tm_name_detection n (gen P i) x bound) absent) as fixed.
  change (gen (sub_sg (omit_name x) P) i = gen P i) in fixed.
  injection fixed as signature.
  change (gen (sub_sg (omit_name x) P) 0 = gen P 0). now rewrite signature.
Qed.

Lemma supported_signature_argument_names (Γ : list ty) W d es m s :
  all_entries m [] [] None es ->
  List.incl (tm_names (length Γ) (gen (Sg d es) 0) ++ argument_names (length Γ) s) W ->
  List.incl (ambient_context_names (length Γ) (sg_ctx es) ++ argument_names (length Γ) s) W.
Proof.
  intros placed used x name. apply used.
  apply in_app_or in name as [display|argument]; apply in_or_app; [left|now right].
  exact (signature_context_names_in_generator _ d m es placed x display).
Qed.

Local Lemma signature_premise_suffix Γ es J :
  In J (entry_premises Γ es) ->
  exists F T t A, sg_ctx es = F ++ T /\ J = j_tm (T ++ Γ) t A.
Proof.
  induction es as [|e es IH]; [contradiction|].
  cbn [entry_premises]. rewrite app_assoc. intros used.
  apply in_app_or in used as [head|tail].
  - destruct (entry_auxiliary_context _ _ _ _ head) as (t & A & same).
    eexists _, (sg_ctx es), t, A. split; [reflexivity|exact same].
  - destruct (IH tail) as (F & T & t & A & display & same).
    eexists (_ ++ F), T, t, A. split; [|exact same].
    cbn [sg_ctx]. now rewrite display, app_assoc.
Qed.

Local Definition supported_signature_premise Σ Γ Δ f J : Prop :=
  exists T t A, J = j_tm (T ++ Γ) t A /\
    derivable Σ (j_tm (sub_ctx f T ++ Δ) (sub (up_sub (length T) f) t)
      (sub_ty (up_sub (length T) f) A)).

Local Lemma supported_signature_premises Σ Γ Δ f T ps qs :
  Forall (local_premise_in (T ++ Γ)) ps ->
  Forall (supported_signature_premise Σ Γ Δ f) ps ->
  map (substitute_local_judgment (sub_ctx f T ++ Δ) (up_sub (length T) f)) ps = map Some qs ->
  Forall (derivable Σ) qs.
Proof.
  intros locals typed. revert qs.
  induction typed as [|J ps typed images IH]; intros [|K qs] mapped;
    try discriminate; [constructor|].
  destruct typed as (F & t & A & -> & image).
  pose proof (Forall_inv locals) as same. cbn [local_premise_in] in same.
  apply app_inv_tail in same. subst F.
  injection mapped as <- mapped. constructor; [exact image|].
  exact (IH (Forall_inv_tail locals) _ mapped).
Qed.

Theorem supported_signature_ok Σ Γ Δ W f d es m :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_substitution Σ Γ Δ W f ->
  all_entries m [] [] None es ->
  List.incl (tm_names (length Γ) (gen (Sg d es) 0)) W ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall (supported_substitution_preserves_at Σ) (sg_ok Γ (Sg d es)) ->
  Forall (supported_context_suffix_at Σ) (sg_ok Γ (Sg d es)) ->
  Forall (derivable Σ) (sg_ok Δ (sub_sg f (Sg d es))).
Proof.
  intros checked weaken typed placed used premises transport suffixes.
  pose proof (placed_signature_context_action f d m [] [] None es placed) as contexts.
  pose proof (signature_entry_action_from_checked_entries f d m [] [] None es placed) as entry_action.
  assert (display : List.incl (ambient_context_names (length Γ) (sg_ctx es)) W).
  { intros x name. apply used, (signature_context_names_in_generator _ d m); assumption. }
  constructor.
  - rewrite (contexts [] es eq_refl).
    exact (Forall_inv suffixes [] Γ Δ (sg_ctx es) W f (or_introl eq_refl) typed display).
  - apply (transport_signature_entry_premises Σ (supported_signature_premise Σ Γ Δ f) Γ Δ f d es);
      [apply supported_signature_premises|exact contexts|exact entry_action|].
    pose proof (Forall_inv_tail premises) as actual.
    pose proof (Forall_inv_tail transport) as local_transport.
    pose proof (Forall_inv_tail suffixes) as local_suffixes.
    rewrite Forall_forall in actual, local_transport, local_suffixes |- *.
    intros J member.
    destruct (signature_premise_suffix Γ es J member) as (F & T & t & A & whole & ->).
    exists T, t, A. split; [reflexivity|].
    assert (frame : List.incl (ambient_context_names (length Γ) T) W).
    { intros x found. apply display. rewrite whole. now apply ambient_context_names_suffix. }
    apply (local_transport _ member (sub_ctx f T ++ Δ) (framed_support (length T) W) (up_sub (length T) f)).
    + apply (supported_substitution_prefix Σ Γ Δ W f T checked weaken typed frame).
      * exact (term_context Σ _ _ _ (actual _ member)).
      * exact (local_suffixes _ member [] Γ Δ T W f (or_introl eq_refl) typed frame).
    + intros i found. apply framed_support_member.
      destruct (Nat.lt_ge_cases i (length T)) as [bound|outside]; [now left|].
      set (x := i - length T). right. exists x. split; [unfold x; lia|].
      assert (projected : In x (ContractionSignatureSupport.premise_names Γ (j_tm (T ++ Γ) t A))).
      { unfold ContractionSignatureSupport.premise_names. rewrite length_app, Nat.add_sub.
        apply ContractionSignatureSupport.project_support_member.
        replace (length T + x) with i by (unfold x; lia). exact found. }
      assert (bound : x < length Γ) by
        (pose proof (local_typing_name_bound (T ++ Γ) (j_tm (T ++ Γ) t A) i found);
         rewrite length_app in *; unfold x; lia).
      apply used, (Logic.proj2 (ContractionSignatureSupport.signature_name_coverage Γ d m es x placed bound)).
      apply in_or_app. right. apply in_flat_map. now exists (j_tm (T ++ Γ) t A).
Qed.

Theorem supported_generator_aligned (slices : aligned_slice_ambient_transport) Σ Γ P i A ps :
  definitions_ok Σ -> typed_term_weakening Σ ->
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  Forall (supported_context_suffix_at Σ) ps ->
  supported_substitution_preserves_at Σ (j_tm Γ (gen P i) A).
Proof.
  destruct P as [d es]. intros checked weaken row premises transport suffixes Δ W f typed support.
  set (P := Sg d es) in *.
  cbn [rule_tm] in row. destruct (i <? sg_size P) eqn:bound; [|discriminate].
  injection row as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as placed.
  set (m := match d with First => FirstOnly | Last => LastOnly end).
  assert (entries_ok : all_entries m [] [] None es) by now inversion placed.
  pose proof (placed_signature_context_action f d m [] [] None es entries_ok) as contexts.
  change (derivable Σ (j_tm Δ (gen (sub_sg f P) i) (sub_ty f (generator_result_type P i)))).
  rewrite generator_result_substitution; [|now apply Nat.ltb_lt|exact (contexts [] es eq_refl)].
  eapply derive.
  - apply r_tm. unfold generator_result_type. cbn [rule_tm].
    rewrite !substituted_signature_entry_size, bound. reflexivity.
  - constructor.
    + eapply derive; [apply r_side; now apply first_or_last_ambient_substitution|constructor].
    + apply (supported_signature_ok Σ Γ Δ W f d es m checked weaken typed entries_ok).
      * intros x name. apply support, in_or_app. right. now apply generator_signature_names.
      * exact (Forall_inv_tail premises).
      * exact (Forall_inv_tail transport).
      * exact (Forall_inv_tail suffixes).
Qed.

Theorem supported_lift_aligned (slices : aligned_slice_ambient_transport) Σ Γ P s i A ps :
  definitions_ok Σ -> typed_term_weakening Σ ->
  rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  Forall (supported_context_suffix_at Σ) ps ->
  supported_substitution_preserves_at Σ (j_tm Γ (lft P s i) A).
Proof.
  destruct P as [d es]. intros checked weaken row premises transport suffixes Δ W f typed support.
  set (P := Sg d es) in *.
  assert (original : derivable Σ (j_tm Γ (lft P s i) A)).
  { eapply derive; [apply r_tm; exact row|exact premises]. }
  pose proof (checked_term_scope Σ checked Γ (lft P s i) A original) as [_ [[scope _] _]].
  rewrite LiftRenaming.lift_row in row.
  destruct (i <? sg_mor P) eqn:bound; [|discriminate].
  injection row as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as placed.
  set (m := match d with First => FirstOnly | Last => LastOnly end).
  assert (entries_ok : all_entries m [] [] None es) by now inversion placed.
  apply Forall_cons_iff in premises as [_ premises].
  change (Forall (derivable Σ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx es)])) in premises.
  apply Forall_app in premises as [formed args].
  apply Forall_cons_iff in transport as [_ transport].
  change (Forall (supported_substitution_preserves_at Σ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx es)])) in transport.
  apply Forall_app in transport as [signature_transport args_transport].
  apply Forall_cons_iff in suffixes as [_ suffixes].
  change (Forall (supported_context_suffix_at Σ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx es)])) in suffixes.
  apply Forall_app in suffixes as [signature_suffixes _].
  pose proof (checked_context_scope Σ checked _ (Forall_inv formed)) as context.
  change (scoped_ctx 0 (sg_ctx es ++ Γ)) in context.
  apply scoped_ctx_app in context as [context _]. rewrite Nat.add_0_r in context.
  pose proof (arguments_length Σ Γ s (sg_ctx es) (Forall_inv args)) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size P) in width.
  pose proof (placed_signature_context_action f d m [] [] None es entries_ok) as contexts.
  pose proof (placed_signature_cut_atoms_substitution f d m [] [] None es entries_ok) as atoms.
  assert (used : List.incl (tm_names (length Γ) (gen P 0) ++ argument_names (length Γ) s) W).
  { intros x inside. apply support, in_or_app. right. now apply ContractionSignatureResults.lift_names. }
  change (derivable Σ (j_tm Δ (lft (sub_sg f P) (sub_args f s) i) (sub_ty f (lift_result_type P s i)))).
  pose proof (lift_result_substitution (length Γ) f d es s i placed scope context atoms width
    (Logic.proj1 (Nat.ltb_lt _ _) bound)) as result_image.
  fold P in result_image. rewrite result_image.
  eapply derive.
  - apply r_tm. rewrite LiftRenaming.lift_row.
    rewrite substituted_signature_mor_size, bound. reflexivity.
  - constructor.
    + eapply derive; [apply r_side; now apply first_or_last_ambient_substitution|constructor].
    + apply Forall_app. split.
      * apply (supported_signature_ok Σ Γ Δ W f d es m checked weaken typed entries_ok);
          [intros x name; apply used, in_or_app; now left|exact formed|exact signature_transport|exact signature_suffixes].
      * constructor; [|constructor].
        change (derivable Σ (j_args Δ (sub_args f s) (sg_ctx (entries (sub_sg f (Sg d es)))))).
        rewrite (contexts [] es eq_refl).
        apply (Forall_inv args_transport Δ W f typed).
        exact (supported_signature_argument_names Γ W d es m s entries_ok used).
Qed.
