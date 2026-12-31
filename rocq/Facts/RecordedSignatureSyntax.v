(* Structural source conditions for ordinary operation signatures. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import AmbientOperationFormation ConeSubstitution MorphismTelescopeFormation
  NaturalityAmbient OrdinaryMorphismFormation PlacesAmbientFrame PlacesAmbientPlacement PlacesAmbientSyntax RuleScope
  RelativePlaceLookup RelativePlacementTransport RuleWidths ScopeTraversal SignaturePlacedContextSubstitution SignatureScope SourceMap
  SourceSubstitution Substitution TypingScope.
Import ListNotations.

Definition source_later (es : list entry) r := firstn (length es - r) es.
Definition source_earlier (es : list entry) r := skipn (length es - r) es.
Definition source_at_record es r X := unwk (total entry_size (source_later es r)) X.

Definition recorded_motive_target es r X : Prop :=
  let earlier := source_earlier es r in let m := total mor_size earlier in
  cov (dummies m ++ earlier) [] None (wk m (source_at_record es r X)).

Inductive operation_source es : tm -> option nat -> Prop :=
| omitted_operation_source X : operation_source es (wk (total entry_size es) X) None
| recorded_operation_source X r :
    recorded es X (Some r) -> cov es [] None X -> recorded_motive_target es r X ->
    operation_source es X (Some r).

Lemma operation_source_recorded es X r :
  operation_source es X r -> recorded es X r.
Proof. destruct 1; [now exists X|assumption]. Qed.

Lemma operation_source_covariant es X r :
  operation_source es X r -> cov es [] None X.
Proof.
  destruct 1; [|assumption]. apply cov_fixed, fixed_over.
  rewrite app_nil_r. now exists X.
Qed.

Lemma recorded_carrier_operation_source later newer earlier :
  let prefix := newer ++ carrier :: earlier in
  let es := later ++ prefix in
  let X := wk (total entry_size later) (var (total entry_size newer)) in
  operation_source es X (Some (length prefix)).
Proof.
  intros prefix es X.
  assert (later_eq : source_later es (length prefix) = later).
  { unfold source_later, es. rewrite length_app.
    replace (length later + length prefix - length prefix) with (length later) by lia.
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r. }
  assert (earlier_eq : source_earlier es (length prefix) = prefix).
  { unfold source_earlier, es. rewrite length_app.
    replace (length later + length prefix - length prefix) with (length later) by lia.
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  apply recorded_operation_source.
  - split; [unfold es; rewrite length_app; lia|].
    change (over_ctx (total entry_size (source_later es (length prefix))) X).
    rewrite later_eq. now exists (var (total entry_size newer)).
  - change (cov es [] None (var (total entry_size later + total entry_size newer))).
    apply cov_carrier, RelativePlaceLookup.carrier_is_place.
    unfold es, prefix. rewrite app_assoc, <- total_entry_size_app. constructor.
  - unfold recorded_motive_target, source_at_record.
    rewrite later_eq, earlier_eq. unfold X. rewrite unwk_wk.
    apply cov_carrier, RelativePlaceLookup.carrier_is_place.
    exact (AmbientOperationFormation.carrier_after_dummies _ _ _ (carrier_at_prefix newer earlier)).
Qed.

Lemma recorded_fixed_operation_source es r X :
  r <= length es -> operation_source es (wk (total entry_size es) X) (Some r).
Proof.
  intros bound. set (a := total entry_size (source_later es r)).
  set (earlier := source_earlier es r).
  assert (split : total entry_size es = a + total entry_size earlier).
  { symmetry. apply total_split. }
  apply recorded_operation_source.
  - split; [exact bound|]. change (over_ctx a (wk (total entry_size es) X)).
    exists (wk (total entry_size earlier) X). now rewrite wk_add, <- split.
  - apply cov_fixed, fixed_over. rewrite app_nil_r. now exists X.
  - unfold recorded_motive_target, source_at_record. fold earlier a.
    rewrite split, <- (wk_add a), unwk_wk.
    apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width.
    rewrite wk_add. now exists X.
Qed.

Local Lemma recorded_motive_substitution f es X r :
  recorded es X (Some r) -> recorded_motive_target es r X ->
  recorded_motive_target (substitute_entries f es) r (sub (up_sub (total entry_size es) f) X).
Proof.
  intros [_ [S <-]] guard.
  set (later := source_later es r). set (earlier := source_earlier es r).
  set (a := total entry_size later). set (m := total mor_size earlier).
  unfold recorded_motive_target, source_at_record in guard |- *. fold later earlier a m in guard |- *.
  rewrite unwk_wk in guard.
  assert (same_later : total entry_size (source_later (substitute_entries f es) r) = a).
  { unfold source_later. rewrite substitute_entries_length.
    apply (firstn_substituted_signature_measure f First (length es - r) es entry_size).
    intros. apply entry_size_tr. }
  assert (same_earlier : source_earlier (substitute_entries f es) r = substitute_entries f earlier).
  { unfold source_earlier, earlier. rewrite substitute_entries_length.
    apply (skipn_substituted_signature f First). }
  rewrite same_later, same_earlier.
  assert (same_mor : total mor_size (substitute_entries f earlier) = m)
    by exact (substituted_signature_mor_size f (Sg First earlier)).
  assert (size : total entry_size es = a + total entry_size earlier).
  { symmetry. apply total_split. }
  rewrite same_mor, size, sub_wk_across, !unwk_wk.
  pose proof (Logic.proj1 covariance_and_star_terms_ambient f _ _ guard) as image.
  change (cov (entries (sub_sg f (Sg First (dummies m ++ earlier)))) [] None
    (sub (up_sub (total entry_size (dummies m ++ earlier)) f) (wk m S))) in image.
  rewrite NaturalityAmbient.dummies_substitution, total_entry_size_app, morphism_dummies_width in image.
  rewrite sub_wk_across in image. exact image.
Qed.

Lemma operation_source_substitution f es X r :
  operation_source es X r ->
  operation_source (substitute_entries f es) (sub (up_sub (total entry_size es) f) X) r.
Proof.
  destruct 1 as [X|X r recorded covariant guard].
  - rewrite sub_wk_ambient, <- (substitute_entries_size f es). constructor.
  - constructor.
    + now apply recorded_substituted_entries.
    + now apply (Logic.proj1 covariance_and_star_terms_ambient).
    + now apply recorded_motive_substitution.
Qed.

Record operation_target es Z : Prop := operation_covariant_target {
  operation_target_covariant : cov es [] None Z;
  operation_target_not_total : not_total es Z
}.

Lemma operation_carrier_target es i :
  carrier_at es i -> operation_target es (var i).
Proof.
  intro carrier. constructor; [now apply cov_carrier, RelativePlaceLookup.carrier_is_place|].
  cbn [not_total]. intros _. exact carrier.
Qed.

Lemma operation_ambient_target es Z :
  operation_target es (wk (total entry_size es) Z).
Proof.
  constructor.
  - apply cov_fixed, fixed_over. rewrite app_nil_r. now exists Z.
  - destruct Z; try exact I.
    change (not_total es (var (total entry_size es + n))).
    intro place. exfalso. apply place, comp_index_outside. lia.
Qed.

Definition recorded_operation_entry Xs R i : entry := field (maps Xs (var i)) R.

Inductive operation_entries : list entry -> Prop :=
| operation_empty : operation_entries []
| operation_carrier es : operation_entries es -> operation_entries (carrier :: es)
| operation_field_at es A R :
    operation_entries es -> of_maps A -> operation_target es (snd (base_type A)) ->
    Forall2 (operation_source es) (fst (base_type A)) R ->
    operation_entries (field A R :: es).

Lemma operation_map es Xs R Z :
  operation_entries es -> operation_target es Z -> Forall2 (operation_source es) Xs R ->
  operation_entries (field (maps Xs Z) R :: es).
Proof. intros. apply operation_field_at; [assumption|exact I|assumption|assumption]. Qed.

Lemma operation_field es Xs R i :
  operation_entries es -> carrier_at es i -> Forall2 (operation_source es) Xs R ->
  operation_entries (recorded_operation_entry Xs R i :: es).
Proof. intros. apply operation_map; [assumption|now apply operation_carrier_target|assumption]. Qed.

Definition operation_entry es e : Prop :=
  or (e = carrier) (exists A R, e = field A R /\
    of_maps A /\ operation_target es (snd (base_type A)) /\
    Forall2 (operation_source es) (fst (base_type A)) R).

Lemma operation_entry_dimensions es e :
  operation_entry es e -> entry_size e = 1 /\ mor_size e = 1.
Proof. intros [-> | (A & R & -> & _)]; now split. Qed.

Lemma operation_entry_signature es e :
  operation_entries es -> operation_entry es e -> operation_entries (e :: es).
Proof. intros tail [-> | (A & R & -> & based & target & sources)]; now constructor. Qed.

Lemma operation_entry_split es e :
  operation_entries (e :: es) -> operation_entries es /\ operation_entry es e.
Proof.
  intro valid. inversion valid as [|es' tail|es' A R tail based target inputs]; subst.
  - split; [exact tail|now left].
  - split; [exact tail|]. right. exists A, R. exact (conj eq_refl (conj based (conj target inputs))).
Qed.

Local Lemma operation_entry_shapes es :
  operation_entries es ->
  Forall (fun e => match e with carrier | field _ _ => True | _ => False end) es.
Proof. induction 1; now constructor. Qed.

Lemma operation_target_frame_covariant es Z :
  operation_target es Z ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) Z).
Proof.
  intros [placed _]. now apply covariance_after_morphism_dummies.
Qed.

Local Lemma operation_no_base es j :
  operation_entries es -> proj_of es j = None /\ el_of es j = None.
Proof.
  intros fragment. unfold proj_of, el_of, locate.
  destruct (locate_ [] es j) as [[[[after e] before] part]|] eqn:found; [|now split].
  destruct after as [|a after]; [destruct e; now split|].
  destruct (locate_decomposition _ _ _ _ _ _ _ found) as (eq & _).
  cbn [app rev] in eq. subst es.
  pose proof (operation_entry_shapes _ fragment) as shapes.
  apply Forall_app in shapes as [shapes _]. apply Forall_app in shapes as [_ leading].
  inversion leading as [|? ? shape _]; subst. destruct a; try contradiction; destruct e; now split.
Qed.

Lemma operation_inputs_recorded es Xs R :
  Forall2 (operation_source es) Xs R -> Forall2 (recorded es) Xs R.
Proof. induction 1; constructor; auto using operation_source_recorded. Qed.

Local Lemma operation_inputs_covariant es Xs R :
  Forall2 (operation_source es) Xs R -> Forall (cov es [] None) Xs.
Proof.
  induction 1 as [|X r Xs R source _ IH]; [constructor|].
  constructor; [exact (operation_source_covariant es X r source)|exact IH].
Qed.

Local Lemma operation_entry_properties Γ es :
  operation_entries es ->
  Forall full_entry es /\ closed es /\
  entry_premises Γ es = [] /\
  all_entries AnySignature [] [] None es.
Proof.
  induction 1 as [|es tail [full [closed_tail [premises placed]]]
    |es A R tail [full [closed_tail [premises placed]]] based target sources].
  - repeat split; constructor.
  - split; [now constructor|]. split; [exact I|].
    split; [exact premises|]. constructor; [exact placed|now constructor].
  - split; [now constructor|]. split.
    + exact (operation_no_base es _ tail).
    + split; [exact premises|].
      constructor; [exact placed|].
      apply ok_field.
      * exact closed_tail.
      * exact based.
      * exact (operation_inputs_recorded es _ R sources).
      * apply between_any.
        -- reflexivity.
        -- rewrite app_nil_r. exact (operation_inputs_covariant es _ R sources).
        -- rewrite app_nil_r. now apply operation_target_covariant.
        -- now apply operation_target_not_total.
      * intros has_el. exfalso. apply has_el. exact (Logic.proj2 (operation_no_base es _ tail)).
Qed.

Lemma operation_signature_placement d es :
  operation_entries es -> any_signature (Sg d es).
Proof.
  intro fragment. destruct (operation_entry_properties [] es fragment) as (full & _ & _ & placed).
  split; [now left|]. destruct es; [exact I|now inversion full].
Qed.

Lemma operation_signature_premises Σ Γ d es :
  operation_entries es -> derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)).
Proof.
  intros fragment formed.
  destruct (operation_entry_properties Γ es fragment) as (_ & _ & premises & _).
  change (Forall (derivable Σ) (j_ctx (sg_ctx es ++ Γ) :: entry_premises Γ es)).
  rewrite premises. now constructor.
Qed.

Lemma operation_signature_scopes Σ Γ d es :
  definitions_ok Σ -> operation_entries es -> derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  all_entries AnySignature [] [] None es /\
  scoped_sg (length Γ) (Sg d es) /\ scoped_ctx (length Γ) (sg_ctx es).
Proof.
  intros checked fragment formed.
  pose proof (operation_signature_premises Σ Γ d es fragment formed) as display.
  repeat split.
  - exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (operation_entry_properties Γ es fragment)))).
  - apply any_signature_scoped; [now apply operation_signature_placement|].
    eapply Forall_impl; [|exact display].
    now apply RuleScope.derivable_full_scope, checked_registry_term_results.
  - pose proof (checked_context_scope Σ checked _ formed) as scoped.
    apply scoped_ctx_app in scoped as [prefix _]. now rewrite Nat.add_0_r in prefix.
Qed.

Lemma operation_target_substitution f es Z :
  operation_target es Z ->
  operation_target (substitute_entries f es) (sub (up_sub (total entry_size es) f) Z).
Proof.
  intros [placed pure]. constructor.
  - now apply (Logic.proj1 covariance_and_star_terms_ambient).
  - now apply not_total_ambient_substitution.
Qed.

Lemma operation_entry_substitution f es e :
  operation_entry es e -> operation_entry (substitute_entries f es)
    (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros [->| (A & R & -> & based & target & inputs)]; [now left|].
  set (g := up_sub (total entry_size es) f).
  right. exists (sub_ty g A), R. split; [reflexivity|].
  split; [now apply of_maps_substitution|].
  rewrite base_type_substitution by exact based. cbn [fst snd].
  split; [now apply operation_target_substitution|].
  unfold sub_args. induction inputs; constructor; auto using operation_source_substitution.
Qed.

Lemma operation_entries_substitution f es :
  operation_entries es -> operation_entries (substitute_entries f es).
Proof.
  intros fragment. induction es as [|e es IH]; [constructor|].
  destruct (operation_entry_split es e fragment) as [tail entry].
  rewrite substitute_entries_cons.
  apply operation_entry_signature; [now apply IH|now apply operation_entry_substitution].
Qed.

Lemma operation_entries_weaken d k es :
  operation_entries es -> operation_entries (entries (wk_sg k (Sg d es))).
Proof.
  intros fragment. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
  now apply operation_entries_substitution.
Qed.

Lemma weakened_operation_signature_context d k es :
  operation_entries es ->
  sg_ctx (entries (wk_sg k (Sg d es))) = sub_ctx (shift_variables k) (sg_ctx es).
Proof.
  intro fragment. rewrite ConeSubstitution.wk_sg_as_sub.
  destruct (operation_entry_properties [] es fragment) as (_ & _ & _ & placed).
  exact (placed_signature_context_action (shift_variables k) d AnySignature [] [] None es placed [] es eq_refl).
Qed.
