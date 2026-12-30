(* Ordinary component typing for a value-bearing source once its plugs are typed. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes FamilyValueSourceActions
  MorphismSourceWeakening MorphismTelescopeFormation OrdinaryFieldFormation
  OrdinaryMorphismFormation RecordedOperationFormation RecordedSignatureSyntax RecordedSourceActions
  RuleWidths SignatureProjectionTyping SimultaneousWhiskArguments SourceSubstitution
  StructureSourceScope SubstitutionJudgment TermFormation.
Import ListNotations.

(* The boundary of a family-valued atom's generic motive. *)

Lemma recorded_value_source_domain d es σ τ h ones w r :
  recorded es (val_total w) (Some r) -> length σ = total entry_size es ->
  exists f, source_map self_pull d es σ τ h ones (of_value w (Some r)) =
    Some ([sub (at_ σ) (val_total w)], f).
Proof.
  intros recorded width.
  destruct w as [X t N F|N F|Z P].
  - rewrite value_object_source_map by exact I. now apply object_source_domain_at_record.
  - rewrite value_object_source_map by exact I. now apply object_source_domain_at_record.
  - destruct recorded as [_ [lowered image]].
    set (a := total entry_size (source_later es r)).
    assert (bound : a <= length σ).
    { rewrite width. unfold a, source_later. pose proof (total_split entry_size (length es-r) es). lia. }
    assert (source : sub (at_ (skipn a σ)) (unwk a (gen P 0)) = sub (at_ σ) (gen P 0)).
    {
      change (wk a lowered = gen P 0) in image. rewrite <- image, unwk_wk.
      now rewrite instantiate_weakened_prefix_source.
    }
    cbn [source_map]. eexists. f_equal. f_equal. exact (f_equal (fun t => [t]) source).
Qed.

Lemma family_value_motive_base_as_object d es A w r σ ones :
  of_maps A -> length σ = total entry_size es ->
  recorded es (val_total w) r ->
  (r <> None -> Forall (fun F => length (data F) = fib_size) (value_families w)) ->
  let C := gen_C self_pull d es (family_value_atom A w r) σ ones in
  let B := gen_C self_pull d es (family_object_atom A w r) σ ones in
  of_maps C /\ base_type C = base_type B.
Proof.
  intros based width record widths C B.
  pose proof (ordinary_field_motive_base d es (family_value_atom A w r) σ ones based) as [formed left].
  pose proof (ordinary_field_motive_base d es (family_object_atom A w r) σ ones based) as [_ right].
  split; [exact formed|]. unfold C, B. rewrite left, right.
  cbv beta iota zeta. cbn [atom_ty].
  set (n := total entry_size es). set (m := total mor_size es). set (k := n+m).
  set (W := entries (wk_sg k (Sg d es))).
  set (w' := tr_value (nat -> nat) (fun f i => var (f i)) up_ren (wk_in n k) w).
  set (σ' := map (wk k) σ). set (τ' := vs m n). set (h' := vs 0 m).
  set (one' := map (wk k) ones).
  cbn [wk_atom sources map family_value_atom family_object_atom].
  fold n m k W w' σ' τ' h' one'.
  destruct r as [r|]; [|reflexivity].
  assert (same : val_total w' = ren (wk_in n k) (val_total w))
    by (unfold w'; apply value_total_renaming, widths; discriminate).
  assert (recordW : recorded W (val_total w') (Some r)).
  { rewrite same. exact (recorded_object_weakening d es r k (val_total w) record). }
  assert (widthW : length σ' = total entry_size W).
  { unfold σ', W. now rewrite length_map, width, weakened_signature_size. }
  destruct (recorded_value_source_domain d W σ' τ' h' one' w' r recordW widthW) as [f image].
  set (X := ren (wk_in n k) (val_total w)).
  assert (object_record : recorded W X (Some r)) by exact
    (recorded_object_weakening d es r k (val_total w) record).
  destruct (object_source_domain_at_record W σ' τ' h' one' X r d object_record widthW)
    as [g observed].
  set (Xs := fst (base_type (wk_ty m A))).
  set (Z := snd (base_type (wk_ty m A))).
  set (domain := fun p => (flat_ins Xs [p], Z)).
  change (domain (source_map self_pull d W σ' τ' h' one' (of_value w' (Some r))) =
    domain (source_map self_pull d W σ' τ' h' one' (of_ty X (Some r)))).
  transitivity (domain (Some ([sub (at_ σ') (val_total w')], f))).
  - exact (f_equal domain image).
  - transitivity (domain (Some ([sub (at_ σ') X], g))).
    + destruct Xs as [|V Xs]; [reflexivity|].
      exact (f_equal (fun U => (sub (at_ σ') U :: flat_ins Xs [], Z)) same).
    + exact (eq_sym (f_equal domain observed)).
Qed.

Theorem family_value_motive_natural d es A w r σ ones :
  of_maps A -> length σ = total entry_size es ->
  recorded es (val_total w) r ->
  (r <> None -> Forall (fun F => length (data F) = fib_size) (value_families w)) ->
  displayed_natural (Sg d es) (gen_C self_pull d es (family_object_atom A w r) σ ones) no_families ->
  displayed_natural (Sg d es) (gen_C self_pull d es (family_value_atom A w r) σ ones) no_families.
Proof.
  intros based width record widths natural.
  destruct (family_value_motive_base_as_object d es A w r σ ones based width record widths)
    as [formed same].
  inversion natural; subst. apply displayed_maps; [exact formed| |]; now rewrite same.
Qed.

Lemma family_value_motive_covariance_at_frame Σ Γ d es A w r σ :
  definitions_ok Σ -> of_maps A -> fst (base_type A) = [val_total w] ->
  recorded es (val_total w) r -> scoped_recorded_source (length Γ) es (of_value w r) ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) A) ->
  displayed_natural (Sg d es)
    (gen_C self_pull d es (family_value_atom A w r) σ (one_mor d es σ)) no_families.
Proof.
  intros checked based inputs record scoped target source frame declared.
  assert (width : length σ = total entry_size es).
  { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (widths : r <> None -> Forall (fun F => length (data F) = fib_size) (value_families w)).
  {
    intro present. destruct r as [r|]; [|contradiction].
    destruct scoped as (_ & _ & evidence).
    destruct w; [exact evidence|exact evidence|constructor].
  }
  assert (records : Forall2 (recorded es) [val_total w] [r]) by now constructor.
  pose proof (displayed_map_objects_typed Σ (sg_ctx es ++ Γ) A based declared) as objects.
  rewrite inputs in objects.
  assert (total : derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star)).
  { exact (Forall_inv (Forall_inv_tail objects)). }
  assert (source_object : Forall (fun X => derivable Σ (j_tm Γ X star))
    (map (sub (at_ σ)) [val_total w])).
  {
    constructor; [|constructor].
    exact (substitute_relative_term Σ Γ _ σ (val_total w) star checked source total).
  }
  pose proof (Logic.proj2 (operation_generic_motive Σ Γ d es [val_total w] [r] (snd (base_type A))
    σ (one_mor d es σ) checked records target (Forall_inv objects) width source_object frame)) as guard.
  apply family_value_motive_natural; try assumption.
  apply ordinary_field_motive_natural; [exact based|].
  change (displayed_natural (Sg d es) (gen_C self_pull d es
    (Atom (maps (fst (base_type A)) (snd (base_type A))) [of_ty (val_total w) r])
    σ (one_mor d es σ)) no_families).
  now rewrite inputs.
Qed.

Theorem family_value_component_from_typed_actions Σ Γ d es A w r σ τ h x y :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  of_maps A -> fst (base_type A) = [val_total w] ->
  recorded es (val_total w) r -> scoped_recorded_source (length Γ) es (of_value w r) ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) (snd (base_type A))) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) A) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_tm Γ x (sub_ty (at_ σ) A)) ->
  derivable Σ (j_tm Γ y (sub_ty (at_ τ) A)) ->
  let a := family_value_atom A w r in
  let P := Sg d es in let ones := one_mor d es σ in let Δ := morphism_frame P σ ++ Γ in
  let n := sg_size P in let m := sg_mor P in let k := n + m in
  let W := entries (wk_sg k P) in let a' := wk_atom n k a in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  typed_input_plugs Σ Δ (inputs (view (wk_ty m A)))
    (map (source_map self_pull d W (map (wk k) σ) (vs m n) (vs 0 m) (map (wk k) ones)) (sources a')) ->
  typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ σ) A)))
    [source_map self_pull d es σ σ ones ones (of_value w r)] ->
  typed_input_plugs Σ Γ (inputs (view (sub_ty (at_ τ) A)))
    [source_map self_pull d es σ τ h ones (of_value w r)] ->
  derivable Σ (j_ty Γ (comp_at self_pull d es a σ τ h ones x y)) /\
  derivable Σ (j_tm Γ (one_at self_pull d es a σ ones x)
    (comp_at self_pull d es a σ σ ones ones x x)).
Proof.
  intros checked any premises based inputs record scope target declared source destination left right
    a P ones Δ n m k W a' frame morphism generic identity_action actual_action.
  pose proof (family_value_motive_covariance_at_frame Σ Γ d es A w r σ
    checked based inputs record scope target source frame declared) as natural.
  assert (motive : derivable Σ (j_ty Δ (gen_C self_pull d es a σ ones))).
  {
    apply ordinary_field_motive_formed; [exact checked|exact based|exact frame|exact declared|].
    cbv zeta. rewrite ordinary_field_generic_target. exact generic.
  }
  pose proof (ordinary_morphism_contraction Σ Γ P σ any premises source) as contract.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any premises)
    as [scoped_sig scoped_ctx].
  pose proof (morphism_frame_arguments_at_placement Σ Γ d es σ τ h placed scoped_sig scoped_ctx
    source destination morphism) as args.
  assert (scoped : Forall (scoped_recorded_source (length Γ) es) (sources a))
    by (constructor; [exact scope|constructor]).
  pose proof (substitute_relative_type Σ Γ _ _ _ checked source declared) as left_formed.
  pose proof (substitute_relative_type Σ Γ _ _ _ checked destination declared) as right_formed.
  exact (ordinary_multimap_field_component_formation Σ Γ d es a σ τ h x y checked based scoped
    contract source destination args motive natural left_formed left right_formed right identity_action actual_action).
Qed.
