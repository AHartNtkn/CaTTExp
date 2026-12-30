(* The ordered tensor presenting a list of fixed sources. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SourceSubstitution Substitution RelativePlacementTransport ContractionReflexivityTyping JudgmentPresentations
  Presupposition RenamingSound ResidualFormation SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition ordered_tensor_signature sources :=
  Sg First [field (maps (map (wk 1) sources) (var 0)) (map (fun _ => None) sources); carrier].
Definition ordered_tensor_source sources := gen (ordered_tensor_signature sources) 0.

Lemma ordered_tensor_signature_placed sources :
  first_or_last (ordered_tensor_signature sources).
Proof.
  apply ordinary_signature, placed_sg.
  - constructor; [repeat constructor|]. apply ok_field.
    + exact I.
    + exact I.
    + induction sources as [|X rest IH]; constructor; [now exists X|exact IH].
    + apply (between_first FirstOnly [] [] None [carrier] (map (wk 1) sources) 0 eq_refl).
      * induction sources as [|X rest IH]; constructor; [apply cov_fixed, fixed_over; now exists X|exact IH].
      * exact (carrier_at_prefix [] []).
    + intros impossible. exact (False_rect _ (impossible eq_refl)).
  - repeat constructor.
  - now split.
Qed.

Theorem ordered_tensor_signature_formed Σ Γ sources :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) sources ->
  first_signature_over Σ Γ (entries (ordered_tensor_signature sources)).
Proof.
  intros checked context typed. constructor.
  - apply (ordered_tensor_signature_placed sources).
  - change (Forall (derivable Σ) [j_ctx (maps (map (wk 1) sources) (var 0) :: star :: Γ)]).
    assert (formed : derivable Σ (j_ctx (star :: Γ))).
    { apply reflexivity_context_extend. eapply derive; [apply r_star|].
      now constructor; [|constructor]. }
    constructor; [|constructor]. apply reflexivity_context_extend, maps_formation_iff.
    split; [exact formed|]. split.
    + exact (variable_derivable Σ (star :: Γ) 0 star formed eq_refl).
    + induction typed as [|X rest term _ IH]; constructor.
      * exact (weaken_typed_term_aligned Σ Γ [star] X star checked formed term).
      * exact IH.
Qed.

Definition bundle_multimap sources target m :=
  lft (ordered_tensor_signature sources) [m; target] 0.

Theorem bundle_multimap_typed Σ Γ sources target m :
  definitions_ok Σ ->
  Forall (fun x => derivable Σ (j_tm Γ x star)) sources ->
  derivable Σ (j_tm Γ target star) ->
  derivable Σ (j_tm Γ m (maps sources target)) ->
  derivable Σ (j_tm Γ (bundle_multimap sources target m)
    (maps [ordered_tensor_source sources] target)).
Proof.
  intros checked sources_typed target_typed map_typed.
  pose proof (term_context Σ Γ target star target_typed) as context.
  pose proof (ordered_tensor_signature_formed Σ Γ sources checked context sources_typed) as signature.
  apply signature_over_iff in signature. eapply derive; [apply r_tm; reflexivity|].
  change (Forall (derivable Σ) ((j_side (s_signature (ordered_tensor_signature sources)) ::
    sg_ok Γ (ordered_tensor_signature sources)) ++
    [j_args Γ [m; target] [maps (map (wk 1) sources) (var 0); star]])).
  apply Forall_app. split; [exact signature|].
  constructor; [|constructor]. apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [now apply arguments_empty_iff|exact target_typed].
  - assert (drop : (maps (map (wk 1) sources) (var 0))[^[target]] = maps sources target).
    { change (maps (map (sub (at_ [target])) (map (wk 1) sources)) target = maps sources target).
      f_equal. rewrite map_map. transitivity (map (fun x => x) sources); [|apply map_id].
      apply map_ext. intro X. apply drop_object_weaken. }
    now rewrite drop.
Qed.


Theorem ordered_tensor_source_covariant vis sources :
  Forall (cov vis [] None) sources -> cov vis [] None (ordered_tensor_source sources).
Proof.
  intro source_places. unfold ordered_tensor_source.
  apply cov_form with (m := FirstOnly) (b := None).
  - exact (carrier_at_prefix [field (maps (map (wk 1) sources) (var 0))
      (map (fun _ => None) sources)] []).
  - cbn [ordered_tensor_signature sg_size entries total entry_size]. lia.
  - reflexivity.
  - now left.
  - apply placed_sg.
    + constructor; [repeat constructor|]. apply ok_field; [exact I|exact I| | |].
      * induction sources as [|X rest IH]; constructor; [now exists X|].
        apply IH. now inversion source_places.
      * apply between_first; [reflexivity| |exact (carrier_at_prefix [] [])].
        induction source_places as [|X rest place _ IH]; constructor.
        -- exact (covariance_after_prefix [carrier] vis X place).
        -- exact IH.
      * intros impossible. exact (False_rect _ (impossible eq_refl)).
    + repeat constructor.
    + now split.
Qed.

Definition bundle_over_sort_field sources target record :=
  field (maps [ordered_tensor_source sources] target) [record].

Theorem bundle_over_sort_field_placed es sources target record :
  closed es ->
  Forall (cov es [] None) sources ->
  cov es [] None target -> not_total es target ->
  recorded es (ordered_tensor_source sources) record ->
  entry_ok AnySignature [] [] None es (bundle_over_sort_field sources target record).
Proof.
  intros prefix source_places target_place target_allowed remembered.
  apply ok_field; [exact prefix|exact I| | |].
  - now constructor; [|constructor].
  - apply between_any; [reflexivity| |now rewrite app_nil_r|exact target_allowed].
    change (Forall (cov (es ++ []) [] None) [ordered_tensor_source sources]).
    rewrite app_nil_r. constructor; [now apply ordered_tensor_source_covariant|constructor].
  - intros _. now split.
Qed.

Lemma ordered_tensor_signature_substitution f sources :
  sub_sg f (ordered_tensor_signature sources) =
  ordered_tensor_signature (map (sub f) sources).
Proof.
  unfold ordered_tensor_signature.
  change (Sg First [field (maps
    (map (sub (up_sub 1 f)) (map (wk 1) sources)) (var 0)) (map (fun _ => None) sources); carrier] =
    Sg First [field (maps (map (wk 1) (map (sub f) sources)) (var 0))
      (map (fun _ => None) (map (sub f) sources)); carrier]).
  rewrite !map_map.
  assert (sources_eq : map (fun s => sub (up_sub 1 f) (wk 1 s)) sources =
    map (fun s => wk 1 (sub f s)) sources).
  { apply map_ext. apply sub_wk_ambient. }
  now rewrite sources_eq.
Qed.

Lemma ordered_tensor_source_weakening k sources :
  wk k (ordered_tensor_source sources) = ordered_tensor_source (map (wk k) sources).
Proof.
  unfold ordered_tensor_source. rewrite wk_as_sub.
  change (gen (sub_sg (fun n => var (k+n)) (ordered_tensor_signature sources)) 0 = gen (ordered_tensor_signature (map (wk k) sources)) 0).
  rewrite ordered_tensor_signature_substitution. f_equal.
  assert (same : map (sub (fun n => var (k+n))) sources = map (wk k) sources).
  { apply map_ext. intro s. symmetry. apply wk_as_sub. }
  now rewrite same.
Qed.

Definition cutoff_height (cutoff : option nat) : nat :=
  match cutoff with None => 0 | Some r => r end.

Fixpoint bundled_cutoff (records : list (option nat)) : option nat :=
  match records with
  | [] => None
  | None :: rest => bundled_cutoff rest
  | Some r :: rest => Some (Nat.max r (cutoff_height (bundled_cutoff rest)))
  end.

Local Lemma firstn_width_mono es i j :
  i <= j -> total entry_size (firstn i es) <= total entry_size (firstn j es).
Proof.
  revert i j. induction es as [|e rest IH]; intros [|i] [|j] bound; cbn; try lia.
  specialize (IH i j ltac:(lia)). lia.
Qed.

Local Lemma move_cutoff n m t :
  n <= m -> over_ctx m t -> over_ctx n t.
Proof.
  intros le [u <-]. exists (wk (m - n) u). rewrite wk_add.
  now replace (n + (m - n)) with m by lia.
Qed.

Local Lemma recorded_later es t r R :
  recorded es t r ->
  cutoff_height r <= R -> R <= length es ->
  recorded es t (Some R).
Proof.
  intros recorded_t order bound. split; [exact bound|].
  destruct r as [r|]; cbn in recorded_t, order.
  - destruct recorded_t as [_ placement].
    apply move_cutoff with (m := total entry_size (firstn (length es - r) es)); [apply firstn_width_mono; lia|exact placement].
  - eapply move_cutoff; [|exact recorded_t].
    pose proof (firstn_width_mono es (length es - R) (length es) ltac:(lia)) as le.
    now rewrite firstn_all in le.
Qed.

Local Lemma tensor_over_ctx k sources :
  Forall (over_ctx k) sources -> over_ctx k (ordered_tensor_source sources).
Proof.
  intro all. assert (exists originals, map (wk k) originals = sources) as [originals <-].
  { induction all as [|s rest [u <-] _ [v <-]]; [now exists []|now exists (u :: v)]. }
  exists (ordered_tensor_source originals). apply ordered_tensor_source_weakening.
Qed.

Local Lemma bundle_height_bounds es sources records :
  Forall2 (recorded es) sources records ->
  cutoff_height (bundled_cutoff records) <= length es /\
  Forall (fun r => cutoff_height r <= cutoff_height (bundled_cutoff records)) records.
Proof.
  intro all. induction all as [|s r sources records one _ [within earlier]].
  - split; [apply Nat.le_0_l|constructor].
  - destruct r as [r|]; cbn in *.
    + destruct one as [r_within _]. split; [now apply Nat.max_lub|].
      constructor; [apply Nat.le_max_l|].
      eapply Forall_impl; [|exact earlier]. intros q q_earlier.
      eapply Nat.le_trans; [exact q_earlier|apply Nat.le_max_r].
    + split; [exact within|]. constructor; [apply Nat.le_0_l|exact earlier].
Qed.

Theorem ordered_tensor_source_recorded es sources records :
  Forall2 (recorded es) sources records ->
  recorded es (ordered_tensor_source sources) (bundled_cutoff records).
Proof.
  intro all. destruct (bundle_height_bounds es sources records all) as [within earlier].
  destruct (bundled_cutoff records) as [R|] eqn:aggregate.
  - clear aggregate. split; [exact within|]. apply tensor_over_ctx.
    induction all as [|s r sources records one _ IH]; [constructor|].
    inversion earlier as [|? ? first rest]; subst.
    constructor; [|now apply IH].
    exact (Logic.proj2 (recorded_later es s r R one first within)).
  - apply tensor_over_ctx.
    clear within earlier. induction all as [|s [r|] sources records one _ IH];
      cbn in aggregate; try discriminate; constructor; auto.
Qed.

Theorem bundle_over_sort_recorded_field_placed es sources records target :
  closed es ->
  Forall (cov es [] None) sources ->
  Forall2 (recorded es) sources records ->
  cov es [] None target -> not_total es target ->
  entry_ok AnySignature [] [] None es
    (bundle_over_sort_field sources target (bundled_cutoff records)).
Proof.
  intros prefix places records_ok target_place target_allowed.
  apply bundle_over_sort_field_placed; try assumption.
  now apply ordered_tensor_source_recorded.
Qed.
