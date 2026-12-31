(* Signatures consisting of carriers and operations with ambient inputs. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import AmbientOperationFormation ConeSubstitution
  JudgmentPresentations MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping ResidualFormation
  RenamingInduction RenamingSound RuleScope RuleWidths StructureSourceSubstitution SignaturePlacedContextSubstitution
  RelativePlaceLookup ScopeTraversal SignatureScope SourceMap SourceSubstitution Substitution SubstitutionJudgment
  TermFormation TypedRenaming TypingScope LiftComponentSubstitution
  RecordedSignatureFormation RecordedSignatureSyntax.
Import ListNotations.

Definition ambient_operation_entry es Xs i : entry :=
  field (maps (map (wk (total entry_size es)) Xs) (var i)) (repeat None (length Xs)).

Inductive ambient_entries : list entry -> Prop :=
| ambient_empty : ambient_entries []
| ambient_carrier es : ambient_entries es -> ambient_entries (carrier :: es)
| ambient_operation es Xs i :
    ambient_entries es -> carrier_at es i -> ambient_entries (ambient_operation_entry es Xs i :: es).

Lemma ambient_entry_widths es :
  ambient_entries es ->
  total entry_size es = length es /\ total mor_size es = length es.
Proof.
  induction 1 as [|rest tail [s m]|rest Xs i tail [s m] bound]; [now split| |].
  all: cbn [ambient_operation_entry total entry_size mor_size length]; split; lia.
Qed.

Local Lemma ambient_entry_shapes es :
  ambient_entries es ->
  Forall (fun e => match e with carrier | field _ _ => True | _ => False end) es.
Proof. induction 1; now constructor. Qed.

Local Lemma ambient_no_base es j :
  ambient_entries es -> proj_of es j = None /\ el_of es j = None.
Proof.
  intros fragment. unfold proj_of, el_of, locate.
  destruct (locate_ [] es j) as [[[[after e] before] part]|] eqn:found; [|now split].
  destruct after as [|a after]; [destruct e; now split|].
  destruct (locate_decomposition _ _ _ _ _ _ _ found) as (eq & _).
  cbn [app rev] in eq. subst es.
  pose proof (ambient_entry_shapes _ fragment) as shapes.
  apply Forall_app in shapes as [shapes _]. apply Forall_app in shapes as [_ leading].
  inversion leading as [|? ? shape _]; subst. destruct a; try contradiction; destruct e; now split.
Qed.

Local Lemma ambient_entries_properties Γ es :
  ambient_entries es ->
  Forall full_entry es /\ closed es /\
  entry_premises Γ es = [] /\
  all_entries AnySignature [] [] None es.
Proof.
  induction 1 as [|es tail [full [closed_tail [premises placed]]]
    |es Xs i tail [full [closed_tail [premises placed]]] target].
  - repeat split; constructor.
  - split; [now constructor|]. split; [exact I|].
    split; [exact premises|]. constructor; [exact placed|now constructor].
  - split; [now constructor|]. split.
    + exact (ambient_no_base es _ tail).
    + split; [exact premises|].
      constructor; [exact placed|].
      unfold ambient_operation_entry. apply ok_field.
      * exact closed_tail.
      * exact I.
      * change (Forall2 (recorded es) (map (wk (total entry_size es)) Xs) (repeat None (length Xs))).
        induction Xs as [|X Xs IH]; constructor; [now exists X|exact IH].
      * apply between_any.
        -- reflexivity.
        -- apply Forall_map, Forall_forall. intros X _. apply cov_fixed, fixed_over.
           rewrite !app_nil_r. now exists X.
        -- apply cov_carrier. rewrite app_nil_r. exact (RelativePlaceLookup.carrier_is_place es i target).
        -- intros _. exact target.
      * intros has_el. exfalso. apply has_el. exact (Logic.proj2 (ambient_no_base es _ tail)).
Qed.

Lemma ambient_signature_placement d es :
  ambient_entries es -> any_signature (Sg d es).
Proof.
  intro fragment. destruct (ambient_entries_properties [] es fragment) as (full & _ & _ & placed).
  split; [now left|]. destruct es; [exact I|now inversion full].
Qed.

Lemma ambient_signature_premises Σ Γ d es :
  ambient_entries es -> derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)).
Proof.
  intros fragment formed.
  destruct (ambient_entries_properties Γ es fragment) as (_ & _ & premises & _).
  change (Forall (derivable Σ) (j_ctx (sg_ctx es ++ Γ) :: entry_premises Γ es)).
  rewrite premises. now constructor.
Qed.

Lemma ambient_signature_scopes Σ Γ d es :
  definitions_ok Σ -> ambient_entries es -> derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  all_entries AnySignature [] [] None es /\
  scoped_sg (length Γ) (Sg d es) /\ scoped_ctx (length Γ) (sg_ctx es).
Proof.
  intros checked fragment formed.
  pose proof (ambient_signature_premises Σ Γ d es fragment formed) as display.
  repeat split.
  - exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (ambient_entries_properties Γ es fragment)))).
  - apply any_signature_scoped; [now apply ambient_signature_placement|].
    eapply Forall_impl; [|exact display].
    now apply RuleScope.derivable_full_scope, checked_registry_term_results.
  - pose proof (checked_context_scope Σ checked _ formed) as scoped.
    apply scoped_ctx_app in scoped as [prefix _]. now rewrite Nat.add_0_r in prefix.
Qed.

Local Lemma ambient_operation_sub_entry f es Xs i :
  i < total entry_size es ->
  sub_entry (up_sub (total entry_size es) f) (ambient_operation_entry es Xs i) =
  ambient_operation_entry (substitute_entries f es) (sub_args f Xs) i.
Proof.
  intro index. unfold ambient_operation_entry.
  rewrite substitute_entries_size.
  change (field (maps (sub_args (up_sub (total entry_size es) f) (map (wk (total entry_size es)) Xs))
    (up_sub (total entry_size es) f i)) (repeat None (length Xs)) =
    field (maps (map (wk (total entry_size es)) (sub_args f Xs)) (var i))
      (repeat None (length (sub_args f Xs)))).
  rewrite up_sub_keeps by exact index. rewrite subst_wk_args.
  unfold sub_args. now rewrite length_map.
Qed.

Lemma ambient_entries_substitution f es :
  ambient_entries es -> ambient_entries (substitute_entries f es).
Proof.
  induction 1 as [|es tail IH|es Xs i tail IH bound].
  - constructor.
  - rewrite substitute_entries_cons. now constructor.
  - rewrite substitute_entries_cons, ambient_operation_sub_entry by now apply carrier_at_inside.
    constructor; [exact IH|now apply carrier_at_substituted_entries].
Qed.

Lemma ambient_entries_weaken d k es :
  ambient_entries es -> ambient_entries (entries (wk_sg k (Sg d es))).
Proof.
  intros fragment. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
  now apply ambient_entries_substitution.
Qed.

Lemma weakened_ambient_signature_context d k es :
  ambient_entries es ->
  sg_ctx (entries (wk_sg k (Sg d es))) = sub_ctx (shift_variables k) (sg_ctx es).
Proof.
  intro fragment. rewrite ConeSubstitution.wk_sg_as_sub.
  destruct (ambient_entries_properties [] es fragment) as (_ & _ & _ & placed).
  exact (placed_signature_context_action (shift_variables k) d AnySignature [] [] None es placed [] es eq_refl).
Qed.

Lemma ambient_operation_entry_atom es Xs i :
  Atom (part_ty es (ambient_operation_entry es Xs i) 0)
       (part_sources es (ambient_operation_entry es Xs i) 0) = ambient_operation_atom es Xs i.
Proof.
  unfold ambient_operation_entry, ambient_operation_atom.
  change (Atom (maps (map (wk (total entry_size es)) Xs) (var i))
    (with_records (map (wk (total entry_size es)) Xs) (repeat None (length Xs))) =
    Atom (maps (map (wk (total entry_size es)) Xs) (var i))
    (map (fun X => of_ty (wk (total entry_size es) X) None) Xs)).
  f_equal. unfold with_records. induction Xs as [|X Xs IH]; [reflexivity|].
  cbn [map combine length repeat]. now rewrite IH.
Qed.

Lemma ambient_operation_instantiated es Xs i σ :
  length σ = total entry_size es ->
  (part_ty es (ambient_operation_entry es Xs i) 0)[^ σ] = maps Xs (at_ σ i).
Proof.
  intro width. change (maps (map (sub (at_ σ)) (map (wk (total entry_size es)) Xs)) (at_ σ i) =
    maps Xs (at_ σ i)).
  now rewrite (AmbientOperationFormation.ambient_map_inputs (total entry_size es) Xs σ width).
Qed.

Definition ambient_entry es e : Prop :=
  or (e = carrier) (exists Xs i, e = ambient_operation_entry es Xs i /\ carrier_at es i).

Lemma ambient_entries_are_operation_entries es :
  ambient_entries es -> operation_entries es.
Proof.
  induction 1 as [|es tail IH|es Xs i tail IH bound]; [constructor|now constructor|].
  change (operation_entries
    (recorded_operation_entry (map (wk (total entry_size es)) Xs) (repeat None (length Xs)) i :: es)).
  apply operation_field; try assumption.
  induction Xs as [|X Xs IH_Xs]; constructor; [constructor|exact IH_Xs].
Qed.

Definition formed_morphism_contexts := RecordedSignatureFormation.formed_morphism_contexts.

Lemma ambient_frame_formed_from_weakened_contexts Σ Γ d es σ :
  definitions_ok Σ -> ambient_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  formed_morphism_contexts Σ (entries (wk_sg (total entry_size es) (Sg d es))) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)).
Proof.
  intros checked fragment formed source context.
  exact (operation_frame_formed_from_weakened_contexts Σ Γ d es σ checked
    (ambient_entries_are_operation_entries es fragment) formed source context).
Qed.

Lemma ambient_entry_substitution f es e :
  ambient_entry es e -> ambient_entry (substitute_entries f es)
    (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros [-> | (Xs & i & -> & target)]; [now left|].
  right. exists (sub_args f Xs), i. split; [|now apply carrier_at_substituted_entries].
  apply ambient_operation_sub_entry. now apply carrier_at_inside.
Qed.

Theorem ambient_morphism_context_and_identity Σ :
  definitions_ok Σ ->
  forall es, ambient_entries es ->
  formed_morphism_contexts Σ es /\
  forall Γ d σ,
    derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
    derivable Σ (j_args Γ σ (sg_ctx es)) ->
    derivable Σ (j_args Γ (one_mor d es σ) (mor_ctx (Sg d es) σ σ (one_mor d es σ))).
Proof.
  intros checked es fragment.
  exact (operation_morphism_context_and_identity Σ checked es
    (ambient_entries_are_operation_entries es fragment)).
Qed.

Theorem ambient_morphism_contraction_formation Σ Γ d es σ :
  definitions_ok Σ -> ambient_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) /\
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) /\
  derivable Σ (j_args Γ (morphism_point P σ) (morphism_frame P σ)).
Proof.
  intros checked fragment.
  exact (operation_morphism_contraction_formation Σ Γ d es σ checked
    (ambient_entries_are_operation_entries es fragment)).
Qed.

Theorem ambient_mor_rule_formation Σ Γ d es σ T δ :
  definitions_ok Σ -> ambient_entries es ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked fragment.
  exact (operation_mor_rule_formation Σ Γ d es σ T δ checked
    (ambient_entries_are_operation_entries es fragment)).
Qed.
