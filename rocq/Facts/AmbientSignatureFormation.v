(* Signatures consisting of carriers and operations with ambient inputs. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import AmbientOperationFormation ConeSubstitution
  JudgmentPresentations MorphismTelescopeFormation OrdinaryMorphismFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping ResidualFormation
  RenamingInduction RenamingSound RuleScope RuleWidths StructureSourceSubstitution SignaturePlacedContextSubstitution
  ScopeTraversal SignatureScope SourceMap SourceSubstitution Substitution SubstitutionJudgment
  TermFormation TypedRenaming TypingScope LiftComponentSubstitution.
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
        -- apply cov_carrier. rewrite app_nil_r. exact (AmbientOperationFormation.carrier_is_place es i target).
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

Local Lemma ambient_entry_dimensions es e :
  ambient_entry es e -> entry_size e = 1 /\ mor_size e = 1.
Proof. intros [-> | (Xs & i & -> & _)]; now split. Qed.

Local Lemma ambient_entry_signature es e :
  ambient_entries es -> ambient_entry es e -> ambient_entries (e :: es).
Proof. intros tail [-> | (Xs & i & -> & bound)]; now constructor. Qed.

Definition formed_morphism_contexts Σ es :=
  forall Γ d σ τ,
    derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
    derivable Σ (j_args Γ σ (sg_ctx es)) ->
    derivable Σ (j_args Γ τ (sg_ctx es)) ->
    derivable Σ (j_ctx (mor_ctx (Sg d es) σ τ (one_mor d es σ) ++ Γ)).

Lemma ambient_frame_formed_from_weakened_contexts Σ Γ d es σ :
  definitions_ok Σ -> ambient_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  formed_morphism_contexts Σ (entries (wk_sg (total entry_size es) (Sg d es))) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)).
Proof.
  intros checked fragment formed source context.
  destruct (ambient_signature_scopes Σ Γ d es checked fragment formed) as (placed & scope & display).
  pose proof (arguments_length _ _ _ _ source) as width. rewrite sg_ctx_length in width.
  set (k := total entry_size es). set (P := Sg d es).
  set (W := wk_sg k P).
  change (formed_morphism_contexts Σ (entries W)) in context.
  assert (displayW : sg_ctx (entries W) = sub_ctx (shift_variables k) (sg_ctx es)).
  { now apply weakened_ambient_signature_context. }
  assert (well_formed : derivable Σ (j_ctx (sg_ctx (entries W) ++ sg_ctx es ++ Γ))).
  { rewrite displayW. pose proof (weaken_relative_context Σ Γ (sg_ctx es) (sg_ctx es) checked formed formed) as image.
    now rewrite sg_ctx_length in image. }
  assert (sourceW : derivable Σ (j_args (sg_ctx es ++ Γ) (map (wk k) σ) (sg_ctx (entries W)))).
  { rewrite displayW. pose proof (weaken_relative_arguments Σ Γ (sg_ctx es) σ (sg_ctx es) checked formed source) as image.
    now rewrite sg_ctx_length in image. }
  assert (targetW : derivable Σ (j_args (sg_ctx es ++ Γ) (vs 0 k) (sg_ctx (entries W)))).
  { rewrite displayW. pose proof (variables_of_weakened_telescope Σ Γ (sg_ctx es) [] formed) as variables.
    change (derivable Σ (j_args (sg_ctx es ++ Γ) (vs 0 (length (sg_ctx es)))
      (sub_ctx (shift_variables (length (sg_ctx es))) (sg_ctx es)))) in variables.
    now rewrite sg_ctx_length in variables. }
  specialize (context _ d _ _ well_formed sourceW targetW).
  change (Sg d (entries W)) with W in context.
  unfold W, P in context. rewrite (weakened_morphism_identity (length Γ) d es k σ placed scope display width) in context.
  unfold morphism_frame. rewrite <- app_assoc.
  exact context.
Qed.

Local Lemma ambient_new_component Σ Γ d es e σ τ h x y :
  definitions_ok Σ -> ambient_entries es -> ambient_entry es e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  let ones := one_mor d es σ in
  derivable Σ (j_ty Γ (comp_ty d es e 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 (x :: σ) ones)
    (comp_ty d es e 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked fragment entry formed source target components frame ones.
  destruct (ambient_entry_dimensions es e entry) as [width _].
  assert (split_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite width. }
  rewrite split_ctx in formed, source, target.
  apply arguments_ext_iff in source as [source x_at].
  apply arguments_ext_iff in target as [target y_at].
  pose proof (context_suffix Σ [part_ty es e 0] _ formed) as prefix_ctx.
  destruct entry as [-> | (Xs & i & -> & carrier_bound)].
  - cbn [part_ty sub_ty tr_ty comp_ty one_comp nth] in x_at, y_at |- *.
    split; [|now apply object_identity_typed].
    apply maps_formation_iff. split; [exact (term_context Σ Γ x star x_at)|].
    split; [exact y_at|now constructor].
  - destruct (ambient_signature_scopes Σ Γ d es checked fragment prefix_ctx) as (placed & scope & display).
    pose proof (morphism_frame_arguments Σ Γ d es σ τ h placed scope display source target components) as args.
    assert (contract : telescope_contracts Σ Γ (eMor (Sg d es) σ)
      (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ)).
    { apply ordinary_morphism_contraction; [now apply ambient_signature_placement| |exact source].
      now apply ambient_signature_premises. }
    assert (σ_width : length σ = total entry_size es).
    { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
    assert (τ_width : length τ = total entry_size es).
    { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
    assert (inputs : Forall (fun X => derivable Σ (j_tm Γ X star)) Xs).
    { pose proof (TypedRenaming.context_head _ _ _ formed) as head.
      pose proof (substitute_relative_type Σ Γ (sg_ctx es) σ _ checked source head) as instance.
      rewrite ambient_operation_instantiated in instance by exact σ_width.
      now apply maps_formation_iff in instance as (_ & _ & typed). }
    rewrite ambient_operation_instantiated in x_at, y_at by assumption.
    set (e := ambient_operation_entry es Xs i).
    change (derivable Σ (j_ty Γ (comp_at self_pull d es
      (Atom (part_ty es e 0) (part_sources es e 0)) σ τ h ones x y)) /\
      derivable Σ (j_tm Γ (one_at self_pull d es
        (Atom (part_ty es e 0) (part_sources es e 0)) σ ones x)
        (comp_at self_pull d es (Atom (part_ty es e 0) (part_sources es e 0))
          σ σ ones ones x x))).
    unfold e. rewrite !ambient_operation_entry_atom.
    exact (ambient_operation_component_formation Σ Γ d es Xs i σ τ h x y checked carrier_bound
      contract frame source target args inputs x_at y_at).
Qed.

Lemma ambient_entry_substitution f es e :
  ambient_entry es e -> ambient_entry (substitute_entries f es)
    (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros [-> | (Xs & i & -> & target)]; [now left|].
  right. exists (sub_args f Xs), i. split; [|now apply carrier_at_substituted_entries].
  apply ambient_operation_sub_entry. now apply carrier_at_inside.
Qed.

Local Lemma ambient_generic_component Σ Γ d es e σ τ x y o :
  definitions_ok Σ -> ambient_entries es -> ambient_entry es e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  let P := Sg d es in let k := sg_mor P in
  let W := wk_sg k P in
  let F := mor_ctx P σ τ (one_mor d es σ) in
  derivable Σ (j_ctx (F ++ Γ)) ->
  formed_morphism_contexts Σ (entries (wk_sg (sg_size W) W)) ->
  derivable Σ (j_ty (F ++ Γ)
    (mor_ty d (entries (wk_sg k (Sg d (e :: es)))) k
      (map (wk k) (x :: σ)) (map (wk k) (y :: τ)) (vs 0 k)
      (map (wk k) (o :: one_mor d es σ)))).
Proof.
  intros checked fragment entry formed source target P k W F context contexts_weak.
  destruct (ambient_entry_dimensions es e entry) as [entry_width mor_width].
  pose proof (ambient_entry_signature es e fragment entry) as full_fragment.
  assert (split_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite entry_width. }
  assert (prefix_ctx : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
  { rewrite split_ctx in formed. exact (context_suffix Σ [_] _ formed). }
  destruct (ambient_signature_scopes Σ Γ d es checked fragment prefix_ctx) as (placed & scope & display).
  assert (source_prefix : derivable Σ (j_args Γ σ (sg_ctx es))).
  { rewrite split_ctx in source. now apply arguments_ext_iff in source as [prefix _]. }
  assert (target_prefix : derivable Σ (j_args Γ τ (sg_ctx es))).
  { rewrite split_ctx in target. now apply arguments_ext_iff in target as [prefix _]. }
  pose proof (arguments_length _ _ _ _ source_prefix) as widthσ. rewrite sg_ctx_length in widthσ.
  pose proof (arguments_length _ _ _ _ target_prefix) as widthτ. rewrite sg_ctx_length in widthτ.
  assert (widthF : length F = k) by apply mor_ctx_length.
  set (U := wk_sg k (Sg d (e :: es))).
  set (e' := sub_entry (up_sub (total entry_size es) (shift_variables k)) e).
  assert (weak_shape : entries U = e' :: entries W).
  { unfold U, W, P. rewrite !ConeSubstitution.wk_sg_as_sub, !substitute_entries_direction.
    apply substitute_entries_cons. }
  assert (entryW : ambient_entry (entries W) e').
  { unfold W, P. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
    now apply ambient_entry_substitution. }
  assert (fragW : ambient_entries (entries W)) by now apply ambient_entries_weaken.
  assert (displayW : sg_ctx (entries W) = sub_ctx (shift_variables k) (sg_ctx es)) by
    exact (weakened_ambient_signature_context d k es fragment).
  assert (displayU : sg_ctx (entries U) = sub_ctx (shift_variables k) (sg_ctx (e :: es))) by
    exact (weakened_ambient_signature_context d k (e :: es) full_fragment).
  assert (formedW : derivable Σ (j_ctx (sg_ctx (entries W) ++ F ++ Γ))).
  { rewrite displayW.
    pose proof (weaken_relative_context Σ Γ F _ checked context prefix_ctx) as image.
    now rewrite widthF in image. }
  assert (formedU : derivable Σ (j_ctx (sg_ctx (entries U) ++ F ++ Γ))).
  { rewrite displayU.
    pose proof (weaken_relative_context Σ Γ F _ checked context formed) as image.
    now rewrite widthF in image. }
  assert (sourceW : derivable Σ (j_args (F ++ Γ) (map (wk k) σ) (sg_ctx (entries W)))).
  { rewrite displayW.
    pose proof (weaken_relative_arguments Σ Γ F _ _ checked context source_prefix) as image.
    now rewrite widthF in image. }
  assert (sourceU : derivable Σ (j_args (F ++ Γ) (map (wk k) (x :: σ)) (sg_ctx (entries U)))).
  { rewrite displayU.
    pose proof (weaken_relative_arguments Σ Γ F _ _ checked context source) as image.
    now rewrite widthF in image. }
  assert (targetU : derivable Σ (j_args (F ++ Γ) (map (wk k) (y :: τ)) (sg_ctx (entries U)))).
  { rewrite displayU.
    pose proof (weaken_relative_arguments Σ Γ F _ _ checked context target) as image.
    now rewrite widthF in image. }
  assert (hW : derivable Σ (j_args (F ++ Γ) (vs 0 k)
    (mor_ctx W (map (wk k) σ) (map (wk k) τ) (one_mor d (entries W) (map (wk k) σ))))).
  { pose proof (variables_of_weakened_telescope Σ Γ F [] context) as image.
    change (derivable Σ (j_args (F ++ Γ) (vs 0 (length F))
      (sub_ctx (shift_variables (length F)) F))) in image.
    rewrite widthF in image. unfold F, W, P in *.
    now rewrite (weakened_morphism_context (length Γ) d es k σ τ placed scope display widthσ widthτ) in image. }
  assert (frameW : derivable Σ (j_ctx (morphism_frame W (map (wk k) σ) ++ F ++ Γ))).
  { change (derivable Σ (j_ctx (morphism_frame (Sg d (entries W)) (map (wk k) σ) ++ F ++ Γ))).
    apply ambient_frame_formed_from_weakened_contexts; try assumption.
  }
  rewrite weak_shape in formedU, sourceU, targetU |- *.
  change (derivable Σ (j_args (F ++ Γ) (vs 0 k)
    (mor_ctx (Sg d (entries W)) (map (wk k) σ) (map (wk k) τ) (one_mor d (entries W) (map (wk k) σ))))) in hW.
  assert (kW : total mor_size (entries W) = k).
  { exact (RuleWidths.wk_signature_mor_length k P). }
  assert (new_width : mor_size e' = 1) by (unfold e'; now rewrite sub_entry_mor_size).
  cbn [map]. rewrite <- kW at 1.
  rewrite mor_type_at_new_entry by exact new_width.
  assert (ones_image := weakened_morphism_identity (length Γ) d es k σ placed scope display widthσ).
  change (one_mor d (entries W) (map (wk k) σ) = map (wk k) (one_mor d es σ)) in ones_image.
  rewrite <- ones_image.
  exact (Logic.proj1 (ambient_new_component Σ (F ++ Γ) d (entries W) e'
    (map (wk k) σ) (map (wk k) τ) (vs 0 k) (wk k x) (wk k y)
    checked fragW entryW formedU sourceU targetU hW frameW)).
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
  intros checked.
  assert (main : forall n es, length es = n -> ambient_entries es ->
    formed_morphism_contexts Σ es /\
    forall Γ d σ, derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
    derivable Σ (j_args Γ σ (sg_ctx es)) ->
    derivable Σ (j_args Γ (one_mor d es σ) (mor_ctx (Sg d es) σ σ (one_mor d es σ)))).
  { induction n using lt_wf_ind. intros [|e es] width fragment.
    - split.
      + intros Γ d σ τ formed _ _. exact formed.
      + intros Γ d σ formed _. now apply arguments_empty_iff.
    - assert (tail : ambient_entries es).
      { inversion fragment; assumption. }
      assert (entry : ambient_entry es e).
      { inversion fragment; subst; [now left|right; eauto]. }
      destruct (ambient_entry_dimensions es e entry) as [entries_one morphisms_one].
      assert (cut_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
      { cbn [sg_ctx]. now rewrite entries_one. }
      assert (smaller : forall es', length es' = length es -> ambient_entries es' ->
        formed_morphism_contexts Σ es' /\
        forall Γ d σ, derivable Σ (j_ctx (sg_ctx es' ++ Γ)) ->
          derivable Σ (j_args Γ σ (sg_ctx es')) ->
          derivable Σ (j_args Γ (one_mor d es' σ) (mor_ctx (Sg d es') σ σ (one_mor d es' σ)))).
      { intros es' size frag. apply (H (length es)); [cbn [length] in width; lia|exact size|exact frag]. }
      destruct (smaller es eq_refl tail) as [prefix_context prefix_identity].
      assert (weakened_context : forall d k, formed_morphism_contexts Σ (entries (wk_sg k (Sg d es)))).
      { intros d k.
        assert (len : length (entries (wk_sg k (Sg d es))) = length es).
        { rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction. apply substitute_entries_length. }
        exact (Logic.proj1 (smaller _ len (ambient_entries_weaken d k es tail))). }
      split.
      + intros Γ d σ τ formed source target.
        destruct σ as [|x σ].
        { pose proof (arguments_length _ _ _ _ source) as invalid. now rewrite cut_ctx in invalid. }
        destruct τ as [|y τ].
        { pose proof (arguments_length _ _ _ _ target) as invalid. now rewrite cut_ctx in invalid. }
        assert (formed_prefix : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
        { rewrite cut_ctx in formed. exact (context_suffix Σ [_] _ formed). }
        assert (source_tail : derivable Σ (j_args Γ σ (sg_ctx es))).
        { rewrite cut_ctx in source. now apply arguments_ext_iff in source as [source _]. }
        assert (target_tail : derivable Σ (j_args Γ τ (sg_ctx es))).
        { rewrite cut_ctx in target. now apply arguments_ext_iff in target as [target _]. }
        set (P := Sg d es). set (k := sg_mor P).
        set (W := wk_sg k P). set (o := one_comp d es e 0 (x :: σ) (one_mor d es σ)).
        pose proof (prefix_context Γ d σ τ formed_prefix source_tail target_tail) as context.
        assert (generic : formed_morphism_contexts Σ (entries (wk_sg (sg_size W) W))).
        { assert (len : length (entries (wk_sg (sg_size W) W)) = length es).
          { unfold W, P. rewrite !ConeSubstitution.wk_sg_as_sub, !substitute_entries_direction,
              !substitute_entries_length. reflexivity. }
          assert (weakened : ambient_entries (entries (wk_sg (sg_size W) W))).
          { change (ambient_entries (entries (wk_sg (sg_size W) (Sg d (entries W))))).
            apply ambient_entries_weaken. now apply ambient_entries_weaken. }
          exact (Logic.proj1 (smaller _ len weakened)). }
        pose proof (ambient_generic_component Σ Γ d es e σ τ x y o checked tail entry formed source target
          context generic) as head.
        rewrite identity_at_new_entry by assumption.
        fold o. rewrite morphism_context_new_entry by assumption.
        eapply derive; [apply r_ext|]. now constructor.
      + intros Γ d σ formed source.
        destruct σ as [|x σ].
        { pose proof (arguments_length _ _ _ _ source) as invalid. now rewrite cut_ctx in invalid. }
        assert (formed_prefix : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
        { rewrite cut_ctx in formed. exact (context_suffix Σ [_] _ formed). }
        assert (source_tail : derivable Σ (j_args Γ σ (sg_ctx es))).
        { rewrite cut_ctx in source. now apply arguments_ext_iff in source as [source _]. }
        pose proof (prefix_identity Γ d σ formed_prefix source_tail) as identity.
        pose proof (ambient_frame_formed_from_weakened_contexts Σ Γ d es σ checked tail formed_prefix
          source_tail (weakened_context d (total entry_size es))) as frame.
        destruct (ambient_new_component Σ Γ d es e σ σ (one_mor d es σ) x x checked tail entry
          formed source source identity frame) as [_ component].
        destruct (ambient_signature_scopes Σ Γ d _ checked fragment formed) as (placed & scope & display).
        pose proof (arguments_length _ _ _ _ source) as widthσ. rewrite sg_ctx_length in widthσ.
        rewrite !identity_at_new_entry by assumption. rewrite morphism_context_new_entry by assumption.
        apply arguments_ext_iff. split; [exact identity|].
        rewrite <- (identity_at_new_entry d es e σ x entries_one morphisms_one).
        rewrite (instantiate_indexed_morphism_type (length Γ) d (e :: es)) by
          (try eassumption; try apply one_mor_length;
           change (total mor_size es < mor_size e + total mor_size es); lia).
        rewrite identity_at_new_entry by assumption.
        now rewrite mor_type_at_new_entry by assumption. }
  intros es fragment. now apply (main (length es)).
Qed.

Theorem ambient_morphism_contraction_formation Σ Γ d es σ :
  definitions_ok Σ -> ambient_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg d es in
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) /\
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) /\
  derivable Σ (j_args Γ (morphism_point P σ) (morphism_frame P σ)).
Proof.
  intros checked fragment formed source P.
  split.
  - apply ordinary_morphism_contraction; [now apply ambient_signature_placement| |exact source].
    now apply ambient_signature_premises.
  - split.
    + apply ambient_frame_formed_from_weakened_contexts; try assumption.
      exact (Logic.proj1 (ambient_morphism_context_and_identity Σ checked _
        (ambient_entries_weaken d (total entry_size es) es fragment))).
    + destruct (ambient_signature_scopes Σ Γ d es checked fragment formed) as (placed & scope & display).
      unfold morphism_point. apply morphism_frame_arguments; try assumption.
      now apply (Logic.proj2 (ambient_morphism_context_and_identity Σ checked es fragment)).
Qed.

Theorem ambient_mor_rule_formation Σ Γ d es σ T δ :
  definitions_ok Σ -> ambient_entries es ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked fragment contract.
  apply JudgmentPresentations.telescope_contracts_iff in contract as (K & row & -> & -> & premises).
  assert (premise_shape : exists ps, subst_ok Γ σ (sg_ctx es) = Some ps /\
    K = Contraction (j_side (s_any (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps)
      (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ)
      (fun C => j_natural (morphism_frame (Sg d es) σ ++ Γ) (Sg d es) C no_families)).
  { cbn [contracts_to entries] in row.
    destruct (subst_ok Γ σ (sg_ctx es)) as [ps|] eqn:computed; [|discriminate].
    exists ps. split; [reflexivity|]. now injection row as <-. }
  destruct premise_shape as (ps & flat & ->).
  change (Forall (derivable Σ) (j_side (s_any (Sg d es)) :: sg_ok Γ (Sg d es) ++ ps)) in premises.
  apply Forall_cons_iff in premises as [_ rest]. apply Forall_app in rest as [display checked_args].
  assert (typed : derivable Σ (j_args Γ σ (sg_ctx es))) by (apply arguments_premises_iff; now exists ps).
  exact (Logic.proj2 (ambient_morphism_contraction_formation Σ Γ d es σ checked fragment (Forall_inv display) typed)).
Qed.
