(* The ambient names read by a typed signature are the union of the names
   of its actual displayed context and its extra typing premises. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionNameSupport
  ContractionRank ContractionSignatureRecovery ContractionSignatureResults ContractionTypedSupport
  NamedTermSubstitution PlacesAmbientSyntax RenamingSyntax RuleWidths ScopeTraversal
  SignatureInversePremises SignaturePremiseRenaming SourceSubstitution TypingScope.
Import ListNotations.

Local Definition project_support k W :=
  flat_map (fun i => if i <? k then [] else [i-k]) W.

Local Lemma project_support_member k W x :
  In x (project_support k W) <-> In (k+x) W.
Proof.
  unfold project_support. rewrite in_flat_map. split.
  - intros (i & present & projected).
    destruct (i <? k) eqn:bound; [contradiction|].
    destruct projected as [<-|[]]. apply Nat.ltb_ge in bound.
    now replace (k + (i-k)) with i by lia.
  - intro present. exists (k+x). split; [exact present|].
    rewrite (Logic.proj2 (Nat.ltb_ge (k+x) k) ltac:(lia)).
    replace (k+x-k) with x by lia. now left.
Qed.

Local Lemma project_dependency_closed Γ D W :
  scoped_ctx 0 Γ ->
  dependency_closed (original_dependencies (D ++ Γ)) W ->
  dependency_closed (original_dependencies Γ) (project_support (length D) W).
Proof.
  intros scoped closed x used y dep.
  apply project_support_member in used. apply project_support_member.
  apply (closed _ used).
  unfold original_dependencies.
  rewrite length_app, ContractionTypedSupport.type_at_suffix, skipn_app, Nat.sub_diag.
  rewrite skipn_all. cbn [app skipn].
  apply ContractionTypedSupport.weakened_type_names; [now apply tyat_scoped|].
  now apply in_map.
Qed.

Local Lemma unweaken_type_support Γ A B :
  scoped_ctx 0 Γ -> scoped_ty (length Γ) B ->
  typed_type_support (A :: Γ) (wk_ty 1 B) -> typed_type_support Γ B.
Proof.
  intros scope scoped support.
  pose proof (ambient_type_support Γ [A] (wk_ty 1 B) scope support) as lifted.
  eapply ContractionTypedSupport.dependency_closed_equiv; [|exact lifted].
  intro x. rewrite ambient_type_name_membership.
  cbn [length]. rewrite ContractionTypedSupport.weakened_type_names by exact scoped.
  rewrite in_map_iff. split.
  - intros (y & same & present). now replace x with y by lia.
  - intro present. now exists x.
Qed.

Local Lemma suffix_context_support A Γ :
  scoped_ctx 0 Γ ->
  typed_context_support (A :: Γ) -> typed_context_support Γ.
Proof.
  intros scope supports x within.
  apply (unweaken_type_support Γ A); [exact scope|now apply tyat_scoped|].
  pose proof (supports (1+x) ltac:(cbn [length]; lia)) as found.
  rewrite ContractionTypedSupport.type_at_suffix in found. exact found.
Qed.

Local Lemma ambient_display_names_closed Γ D :
  scoped_ctx 0 (D ++ Γ) -> typed_context_support (D ++ Γ) ->
  dependency_closed (original_dependencies Γ) (ambient_context_names (length Γ) D).
Proof.
  induction D as [|A D IH]; [now intros _ _ x []|].
  intros formation supports.
  change (scoped_ty (length (D ++ Γ)+0) A /\ scoped_ctx 0 (D ++ Γ)) in formation.
  rewrite Nat.add_0_r in formation. destruct formation as [annotation suffix].
  cbn [ambient_context_names].
  apply ContractionTypedSupport.dependency_closed_union.
  - apply ambient_type_support.
    + exact (Logic.proj2 (Logic.proj1 (scoped_ctx_app 0 D Γ) suffix)).
    + apply (unweaken_type_support _ A A); try assumption.
      exact (supports 0 ltac:(cbn [app length]; lia)).
  - apply IH; [exact suffix|now apply (suffix_context_support A)].
Qed.

Local Definition premise_names (Γ : list ty) J :=
  match J with
  | j_tm Ω t A => project_support (length Ω - length Γ) (endpoint_support Ω A t)
  | _ => []
  end.

Local Lemma extra_premise_context Γ es J :
  In J (entry_premises Γ es) -> exists D t A, J = j_tm (D ++ Γ) t A.
Proof.
  induction es as [|e es IH]; [contradiction|].
  cbn [entry_premises]. rewrite app_assoc. intros member.
  apply in_app_or in member as [auxiliary|tail].
  - destruct (entry_auxiliary_context _ _ _ _ auxiliary) as (t & A & image).
    now exists (sg_ctx es), t, A.
  - exact (IH tail).
Qed.

Local Lemma premise_names_closed Γ ps :
  scoped_ctx 0 Γ ->
  (forall J, In J ps -> exists D t A, J = j_tm (D ++ Γ) t A) ->
  Forall derivation_support ps ->
  dependency_closed (original_dependencies Γ) (flat_map (premise_names Γ) ps).
Proof.
  intros scope contexts support.
  induction support as [|J ps here tail IH]; [now intros x []|].
  cbn [flat_map]. apply ContractionTypedSupport.dependency_closed_union.
  - destruct (contexts J (or_introl eq_refl)) as (D & t & A & ->).
    unfold premise_names. rewrite length_app, Nat.add_sub.
    now apply project_dependency_closed.
  - apply IH. intros K occurs. apply contexts. now right.
Qed.

Local Lemma premise_name_detection Γ D t A x :
  x < length Γ ->
  (~ In x (premise_names Γ (j_tm (D ++ Γ) t A)) <->
   fixed_ambient_fields (length Γ) (omit_name x) (j_tm (D ++ Γ) t A)).
Proof.
  intros within. unfold premise_names, fixed_ambient_fields, fixed_typing_fields.
  rewrite length_app, Nat.add_sub.
  rewrite project_support_member.
  unfold endpoint_support. rewrite length_app, in_app_iff.
  rewrite (SourceSubstitution.sub_agree _ _ _ (ContractionTypedSupport.omission_under_binder (length D) x)).
  rewrite (sub_ty_ext _ _ _ (ContractionTypedSupport.omission_under_binder (length D) x)).
  assert (bound : length D + x < length D + length Γ) by lia.
  rewrite <- (tm_name_detection _ t _ bound), <- (ty_name_detection _ A _ bound).
  tauto.
Qed.

Local Lemma fields_fixed_by_signature f m (d : dir) Γ es {bz} :
  all_entries m [] [] bz es ->
  substitute_entries f es = es ->
  Forall (fixed_ambient_fields (length Γ) f) (entry_premises Γ es).
Proof.
  induction es as [|e es IH]; [now constructor|].
  intros all fixed.
  inversion all as [|? ? ? ? ? ? tail placed]; subst.
  rewrite substitute_entries_cons in fixed.
  injection fixed as latest earlier.
  change (sub_entry (up_sub (total entry_size es) f) e = e) in latest.
  change (substitute_entries f es = es) in earlier.
  cbn [entry_premises]. rewrite app_assoc.
  apply Forall_app. split; [|exact (IH tail earlier)].
  pose proof (signature_entry_action_from_checked_entries f d m [] [] bz (e :: es)
    all [] e es eq_refl Γ Γ) as images.
  cbn beta zeta in images.
  assert (signature : sub_sg f (Sg d es) = Sg d es) by exact (f_equal (Sg d) earlier).
  rewrite signature, latest in images.
  apply Forall_forall. intros J member.
  pose proof (ContractionSignatureRecovery.map_equality_at _ _ _ images J member) as image.
  destruct (entry_auxiliary_context _ _ _ _ member) as (t & A & ->).
  cbn [substitute_local_judgment] in image. injection image as fixed_t fixed_A.
  unfold fixed_ambient_fields, fixed_typing_fields.
  rewrite length_app, Nat.add_sub, sg_ctx_length. now split.
Qed.

Local Lemma signature_name_coverage Γ d m es x {bz} :
  all_entries m [] [] bz es -> x < length Γ ->
  (In x (tm_names (length Γ) (gen (Sg d es) 0)) <->
   In x (ambient_context_names (length Γ) (sg_ctx es) ++
     flat_map (premise_names Γ) (entry_premises Γ es))).
Proof.
  intros placed bound.
  set (term := gen (Sg d es) 0).
  set (auxiliary := flat_map (premise_names Γ) (entry_premises Γ es)).
  set (display := ambient_context_names (length Γ) (sg_ctx es)).
  assert (fixed : ~ In x (tm_names (length Γ) term) <-> ~ In x (display ++ auxiliary)).
  { rewrite (tm_name_detection _ _ _ bound), in_app_iff.
    split.
    - intro stable.
      pose proof (f_equal (fun t => match t with gen P _ => entries P | _ => [] end) stable) as fixed_entries.
      change (substitute_entries (omit_name x) es = es) in fixed_entries.
      intros [in_display|in_extra].
      + apply (Logic.proj2 (tm_name_detection _ _ _ bound) stable).
        exact (signature_context_names_in_generator _ d m es placed _ in_display).
      + unfold auxiliary in in_extra.
        apply in_flat_map in in_extra as (J & premise & present).
        pose proof (fields_fixed_by_signature (omit_name x) m d Γ es placed fixed_entries) as extras.
        rewrite Forall_forall in extras.
        destruct (extra_premise_context _ _ _ premise) as (D & t & A & ->).
        exact (Logic.proj2 (premise_name_detection Γ D t A x bound) (extras _ premise) present).
    - intro absent.
      assert (ctx : sub_ctx (omit_name x) (sg_ctx es) = sg_ctx es).
      { apply (Logic.proj1 (ambient_context_name_detection (length Γ) _ x bound)).
        intro occurs. apply absent. now left. }
      assert (extras : Forall (fixed_ambient_fields (length Γ) (omit_name x)) (entry_premises Γ es)).
      { apply Forall_forall. intros J premise.
        destruct (extra_premise_context _ _ _ premise) as (D & t & A & ->).
        apply (Logic.proj1 (premise_name_detection Γ D t A x bound)).
        intro occurs. apply absent. right. unfold auxiliary. apply in_flat_map.
        now exists (j_tm (D ++ Γ) t A). }
      pose proof (signature_fields_fixed (omit_name x) m Γ es placed ctx extras) as same.
      change (gen (Sg d (substitute_entries (omit_name x) es)) 0 = gen (Sg d es) 0).
      now rewrite same. }
  destruct (in_dec Nat.eq_dec x (tm_names (length Γ) term)),
    (in_dec Nat.eq_dec x (display ++ auxiliary)); tauto.
Qed.

Theorem placed_signature_names_closed Σ Γ d m es {bz} :
  definitions_ok Σ -> all_entries m [] [] bz es ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  Forall derivation_support (sg_ok Γ (Sg d es)) ->
  dependency_closed (original_dependencies Γ) (tm_names (length Γ) (gen (Sg d es) 0)).
Proof.
  intros registry placed premises supports.
  pose proof (checked_context_scope Σ registry _ (Forall_inv premises)) as computed.
  change (scoped_ctx 0 (sg_ctx es ++ Γ)) in computed.
  pose proof (Logic.proj2 (Logic.proj1 (scoped_ctx_app 0 (sg_ctx es) Γ) computed)) as ambient.
  assert (closed : dependency_closed (original_dependencies Γ)
    (ambient_context_names (length Γ) (sg_ctx es) ++
      flat_map (premise_names Γ) (entry_premises Γ es))).
  { apply ContractionTypedSupport.dependency_closed_union.
    - exact (ambient_display_names_closed Γ (sg_ctx es) computed (Forall_inv supports)).
    - apply premise_names_closed; [exact ambient|apply extra_premise_context|exact (Forall_inv_tail supports)]. }
  intros x used y dep.
  pose proof (ContractionTypedSupport.tm_name_bound _ _ _ used) as x_bound.
  assert (y_bound : y < length Γ) by (now apply (ContractionTypedSupport.ty_name_bound _ (tyat Γ x))).
  apply (Logic.proj2 (signature_name_coverage Γ d m es y placed y_bound)).
  exact (closed x (Logic.proj1 (signature_name_coverage Γ d m es x placed x_bound) used) y dep).
Qed.
