(* Raw survivor names and compact coordinates give equivalent SC judgments. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules Scope.
From CaTTExp.Facts Require Import CoherenceDomain CoherenceValueRenaming
  ContractionChecks ContractionRank ContractionCompactContext ContractionCompactPresentation
  ContractionCompactSC ContractionPastingOrder ContractionValueExistence
  FiniteSubstitution Presupposition RenamingSyntax StructuralStatementProofs
  Substitution TypedValueUniqueness TypingScope.
Import ListNotations.

Local Lemma piece_domain D xs ys :
  List.incl xs ys ->
  (forall G ins out, piece D xs G ins out -> piece D ys G ins out) /\
  (forall Gs ins out, pieces D xs Gs ins out -> pieces D ys Gs ins out).
Proof.
  intros incl. apply piece_pieces_ind; intros; econstructor; eauto.
Qed.

Local Lemma map_domain D xs ys ins out z :
  List.incl xs ys -> is_map D xs ins out z -> is_map D ys ins out z.
Proof.
  intros incl (G & -> & shape & degree). exists G. repeat split; try assumption.
  now apply (Logic.proj1 (piece_domain D xs ys incl)).
Qed.

Local Lemma cell_domain D xs ys g ins out n a b z :
  List.incl xs ys -> is_cell D xs g ins out n a b z -> is_cell D ys g ins out n a b z.
Proof.
  intros incl (inputs & output & top & boundary). split.
  - eapply Forall_impl; [exact incl|exact inputs].
  - split; [now apply incl|]. split; [|exact boundary].
    eapply Forall_impl; [|exact top]. intros G (shape & degree & gap).
    split; [now apply (Logic.proj1 (piece_domain D xs ys incl))|now split].
Qed.

Theorem the_cell_domain D xs ys A top :
  Permutation xs ys -> the_cell D xs A top -> the_cell D ys A top.
Proof.
  assert (both :
    (forall D xs t z, value_of D xs t z -> forall ys, Permutation xs ys -> value_of D ys t z) /\
    (forall D xs A z, the_cell D xs A z -> forall ys, Permutation xs ys -> the_cell D ys A z)).
  { apply value_the_cell_ind.
    - intros E ns X inside obj ms perm. apply value_ob; [eapply Permutation_in; eassumption|exact obj].
    - intros E ns c ins out declared inputs output base directed ms perm.
      eapply value_var; try eassumption.
      + eapply Permutation_in; eassumption.
      + eapply Forall_impl; [|exact inputs]. intros; eapply Permutation_in; eassumption.
      + eapply Permutation_in; eassumption.
    - intros E ns Θ B s st z v contracted witness _ args IH ms perm.
      eapply value_coh; try eassumption. intros x present. now apply IH.
    - intros E ns ins out z [ok unique] ms perm. apply Coherence.one_map. split.
      + eapply map_domain; [|exact ok]. intros x inside. exact (Permutation_in x perm inside).
      + intros w valid. apply unique. eapply map_domain; [|exact valid].
        intros x inside. exact (Permutation_in x (Permutation_sym perm) inside).
    - intros E ns g B l r ins out a b z base left IH_l right IH_r [ok unique] ms perm.
      eapply Coherence.one_cell; [exact base|now apply IH_l|now apply IH_r|]. split.
      + eapply cell_domain; [|exact ok]. intros x inside. exact (Permutation_in x perm inside).
      + intros w valid. apply unique. eapply cell_domain; [|exact valid].
        intros x inside. exact (Permutation_in x (Permutation_sym perm) inside).
    - intros E ns g B l r a b left IH_l right IH_r equal ms perm.
      eapply Coherence.one_eq; [now apply IH_l|now apply IH_r|exact equal]. }
  intros perm witness. now apply (Logic.proj2 both D xs A top).
Qed.

Local Lemma SC_domain D xs ys A :
  Permutation xs ys -> SC D xs A -> SC D ys A.
Proof.
  intros perm [z witness]. exists z. now apply (the_cell_domain D xs ys A z).
Qed.

Local Lemma complete_name_order names n :
  NoDup names -> List.incl names (seq 0 n) ->
  exists full, Permutation full (seq 0 n) /\ exists tail, full = names ++ tail.
Proof.
  intros distinct within.
  set (tail := filter (fun x => if in_dec Nat.eq_dec x names then false else true) (seq 0 n)).
  exists (names ++ tail). split; [|now exists tail].
  apply NoDup_Permutation.
  - apply NoDup_app; [exact distinct|apply NoDup_filter, seq_NoDup|].
    intros x used present. apply filter_In in present as [_ selected].
    destruct (in_dec Nat.eq_dec x names); congruence.
  - apply seq_NoDup.
  - intros x. unfold tail. rewrite in_app_iff, filter_In. split.
    + intros [present|(present & _)]; [now apply within|exact present].
    + intros present. destruct (in_dec Nat.eq_dec x names); auto.
Qed.

Local Lemma full_order_inverse full n :
  Permutation full (seq 0 n) ->
  exists undo : nat -> nat,
    (forall i, undo (compact_survivor_renaming full i) = i) /\
    (forall i, compact_survivor_renaming full (undo i) = i).
Proof.
  intros perm.
  pose proof (Permutation_length perm) as size. rewrite length_seq in size.
  assert (distinct : NoDup full) by (eapply Permutation_NoDup; [apply Permutation_sym; exact perm|apply seq_NoDup]).
  exists (fun x => match surviving_name_index x full with Some i => i | None => x end).
  split.
  - intros i. destruct (Nat.lt_ge_cases i n) as [inside|outside].
    + assert (bound : i < length full) by lia.
      destruct (nth_error full i) as [x|] eqn:found; [|now apply nth_error_Some in bound].
      rewrite (compact_survivor_renaming_at _ _ _ found).
      now rewrite (ContractionCompactPresentation.surviving_name_index_at _ _ _ distinct found).
    + unfold compact_survivor_renaming. rewrite nth_overflow by lia.
      destruct (surviving_name_index i full) as [j|] eqn:found; [|reflexivity].
      apply ContractionSurvivorSupport.surviving_name_index_lookup, nth_error_In in found.
      apply (Permutation_in i perm), in_seq in found. lia.
  - intros i. destruct (surviving_name_index i full) as [j|] eqn:found.
    + apply compact_survivor_renaming_at. now apply ContractionSurvivorSupport.surviving_name_index_lookup.
    + unfold compact_survivor_renaming. apply nth_overflow.
      destruct (Nat.lt_ge_cases i n) as [inside|outside]; [|lia].
      assert (present : In i full) by (apply (Permutation_in i (Permutation_sym perm)), in_seq; lia).
      destruct (ContractionSurvivorSupport.surviving_name_index_exists full i present) as [j impossible].
      congruence.
Qed.

Local Lemma complete_from_annotations Σ t :
  formed_coherence_terms Σ t -> value_args_complete t.
Proof.
  revert t. fix go 2. intros t formed.
  destruct formed as [x|Θ A s _ _ width args]; constructor; try assumption.
  clear width. induction args; constructor; [now apply go|exact IHargs].
Qed.

Local Lemma complete_renaming ρ t :
  value_args_complete t -> value_args_complete (ren ρ t).
Proof.
  revert t. fix go 2. intros t complete.
  destruct complete as [x|Θ A s width args]; [constructor|].
  change (value_args_complete (coh Θ A (map (ren ρ) s))).
  constructor; [now rewrite length_map|].
  clear width. induction args; cbn [map]; constructor; [now apply go|exact IHargs].
Qed.

Local Lemma typed_free_cell_complete Σ Γ A :
  derivable Σ (j_ty Γ A) -> operation_free_ty A -> cell_value_args_complete A.
Proof.
  intros typed free. destruct A as [|ins out|k g A l r]; try exact I.
  inversion free as [| |? ? ? ? ? _ left right]; subst.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed) as [typed_l typed_r].
  split; eapply complete_from_annotations;
    rewrite <- (sub_tm_identity _ var (fun _ => eq_refl));
    eapply TypedValueUniqueness.typed_operation_free_annotations_under_substitution;
    try eassumption; intros; constructor.
Qed.

Lemma SC_rename_equiv D E names ids ρ undo A :
  (forall x, undo (ρ x) = x) ->
  (forall x, ρ (undo x) = x) ->
  (forall x, In x names -> E (ρ x) = ren_ty ρ (D x)) ->
  Permutation (map ρ names) ids ->
  cell_value_args_complete A ->
  (SC D names A <-> SC E ids (ren_ty ρ A)).
Proof.
  intros inverse restore lookup domains complete. split.
  - intros [z witness]. apply (SC_domain E (map ρ names) ids _ domains).
    eexists. exact (the_cell_rename ρ undo D E names A z inverse lookup complete witness).
  - intros raw.
    destruct (SC_domain E ids (map ρ names) _ (Permutation_sym domains) raw) as [z witness].
    assert (back : forall x, In x (map ρ names) -> D (undo x) = ren_ty undo (E x)).
    { intros x inside. apply in_map_iff in inside as (i & <- & inside).
      rewrite lookup by exact inside. rewrite inverse.
      now rewrite (ren_ty_ren ρ undo (fun i => i)), ren_ty_id. }
    assert (complete_raw : cell_value_args_complete (ren_ty ρ A)).
    { destruct A; try exact I. destruct complete as [left right]. split; now apply complete_renaming. }
    pose proof (the_cell_rename undo ρ E D (map ρ names) (ren_ty ρ A) z restore back complete_raw witness) as compact.
    rewrite (ren_ty_ren ρ undo (fun i => i)), ren_ty_id in compact by exact inverse.
    rewrite map_map, (map_ext (fun x => undo (ρ x)) (fun x => x) inverse), map_id in compact.
    eexists. exact compact.
Qed.

Theorem formed_contracted_SC_coordinates Σ D st A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_ty D A) ->
  Forall operation_free_ty D -> operation_free_ty A ->
  exists Γ B ρ undo,
    pasting (tyat Γ) (seq 0 (length Γ)) /\
    derivable Σ (j_ty Γ B) /\ operation_free_ty B /\
    sub_ty (kappa st) A = ren_ty ρ B /\
    (forall i, undo (ρ i) = i) /\
    (forall x, ρ (undo x) = x) /\
    (forall i, In i (seq 0 (length Γ)) -> now D st (ρ i) = ren_ty ρ (tyat Γ i)) /\
    Permutation (map ρ (seq 0 (length Γ))) (rest st) /\
    (SC (now D st) (rest st) (sub_ty (kappa st) A) <->
      SC (tyat Γ) (seq 0 (length Γ)) B).
Proof.
  intros checked contracted typed free_D free_A.
  pose proof (type_context Σ D A typed) as formed.
  destruct (Logic.proj2 contracted) as (T & tree & used).
  destruct (contraction_pasting_compact_order D st T tree used) as [reorder order].
  set (names := rev (tree_declarations T)) in *.
  assert (distinct : NoDup names).
  { apply (Permutation_NoDup reorder). exact (contracts_rest_nodup D st (Logic.proj1 contracted)). }
  assert (within : List.incl names (seq 0 (length D))).
  { intros x inside. apply in_seq. split; [lia|].
    apply (contracts_rest_in_range D st (Logic.proj1 contracted)), (Permutation_in _ (Permutation_sym reorder)), inside. }
  destruct (complete_name_order names (length D) distinct within) as (full & perm & tail & ->).
  set (ρ := compact_survivor_renaming (names ++ tail)).
  set (Γ := compact_context D st names).
  set (B := sub_ty (compact_name names) (sub_ty (kappa st) A)).
  destruct (full_order_inverse _ _ perm) as (undo & inverse & restore).
  fold ρ in inverse, restore.
  assert (agrees : forall i, i < length names -> ρ i = compact_survivor_renaming names i).
  { intros i inside. unfold ρ, compact_survivor_renaming. now rewrite app_nth1. }
  destruct (typed_compact_contracted_type Σ D st T A checked (Logic.proj1 contracted) tree used typed)
    as [typed_B raw].
  fold names Γ B in typed_B, raw.
  assert (free_B : operation_free_ty B).
  { apply ContractionValueExistence.operation_free_type_substitution.
    - intros x. unfold compact_name. destruct (surviving_name_index x names); constructor.
    - apply ContractionValueExistence.operation_free_type_substitution; [|exact free_A].
      intros x. exact (operation_free_contraction_image D st (var x) free_D contracted (free_var x)). }
  assert (ren_on : forall C, scoped_ty (length Γ) C ->
    ren_ty (compact_survivor_renaming names) C = ren_ty ρ C).
  { intros C scope. rewrite !ren_ty_as_sub. eapply sub_ty_agree; [exact scope|].
    intros i inside. unfold Γ in inside. rewrite compact_context_length in inside. now rewrite agrees. }
  rewrite ren_on in raw by exact (Logic.proj2 (checked_type_scope Σ checked Γ B typed_B)).
  assert (domain : Permutation (map ρ (seq 0 (length Γ))) (rest st)).
  { unfold Γ. rewrite compact_context_length.
    rewrite (map_ext_in ρ (compact_survivor_renaming names)).
    - rewrite compact_survivor_renaming_enumerates. now symmetry.
    - intros i inside. apply in_seq in inside as [_ inside]. now apply agrees. }
  assert (lookup : forall i, In i (seq 0 (length Γ)) -> now D st (ρ i) = ren_ty ρ (tyat Γ i)).
  { intros i inside. apply in_seq in inside as [_ inside].
    rewrite <- ren_on.
    - unfold Γ in inside. rewrite compact_context_length in inside. rewrite agrees by exact inside.
      exact (Logic.proj1 (formed_contraction_compact_presentation Σ D st names
        checked formed contracted reorder order) i inside).
    - apply tyat_scoped. exact (checked_context_scope Σ checked Γ (type_context Σ Γ B typed_B)). }
  exists Γ, B, ρ, undo.
  split; [exact (formed_contraction_compact_pasting Σ D st names checked formed contracted reorder order)|].
  split; [exact typed_B|]. split; [exact free_B|]. split; [exact raw|].
  split; [exact inverse|]. split; [exact restore|]. split; [exact lookup|]. split; [exact domain|].
  rewrite raw. symmetry.
  exact (SC_rename_equiv _ _ _ _ ρ undo B inverse restore lookup domain
    (typed_free_cell_complete Σ Γ B typed_B free_B)).
Qed.

Theorem formed_contracted_SC_compact Σ D st A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_ty D A) ->
  Forall operation_free_ty D -> operation_free_ty A ->
  exists Γ B ρ,
    pasting (tyat Γ) (seq 0 (length Γ)) /\
    derivable Σ (j_ty Γ B) /\ operation_free_ty B /\
    sub_ty (kappa st) A = ren_ty ρ B /\
    (SC (now D st) (rest st) (sub_ty (kappa st) A) <->
      SC (tyat Γ) (seq 0 (length Γ)) B).
Proof.
  intros checked contracted typed free_D free_A.
  destruct (formed_contracted_SC_coordinates Σ D st A checked contracted typed free_D free_A)
    as (Γ & B & ρ & undo & pasted & typed_B & free_B & raw & _ & _ & _ & _ & same).
  now exists Γ, B, ρ.
Qed.
