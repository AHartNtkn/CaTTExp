(* Certified values at the names surviving a typed contraction. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules.
From CaTTExp.Facts Require Import AssignedCoherenceArguments AssignedValueRenaming
  CoherenceDomain CoherenceValueRenaming CompleteSubstitution ContractionCompactContext
  ContractionCompactPresentation ContractionCompactSC ContractionPastingOrder ContractionValueAlignment
  ContractionValueExistence FiniteSubstitution KernelPieces OperationFreeTyping
  Presupposition ResultTypeFormation RenamingSyntax SimultaneousWhiskValueImages StructuralStatementProofs
  Substitution SubstitutionJudgment TypedArgumentCertificates TypedAssignedValues
  TypedOperationFreeValues TermFormation TypedValueUniqueness TypingScope ValueImageSubstitution.
Import ListNotations.

Local Lemma value_domain D xs ys t z :
  List.incl xs ys -> value_of D xs t z -> value_of D ys t z.
Proof.
  intros included value. induction value as
    [D xs X inside type|D xs c Xs Y inside inputs output base directed|
     D xs Θ A s st z v contracted witness args IH].
  - constructor; auto.
  - eapply value_var with (Y := Y); [now apply included| |now apply included|exact base|exact directed].
    eapply Forall_impl; [|exact inputs]. exact included.
  - eapply value_coh; eauto.
Qed.

Local Lemma formed_args_complete Σ t :
  formed_coherence_terms Σ t -> value_args_complete t.
Proof.
  revert t. fix go 2. intros t formed.
  destruct formed as [x|Θ A s _ _ width args]; constructor; try assumption.
  clear width. induction args; constructor; [now apply go|exact IHargs].
Qed.

Local Lemma typed_cell_value_ends_free Σ Γ t k g A l r :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (cell k g A l r)) -> operation_free t ->
  operation_free l /\ operation_free r.
Proof.
  intros diagram typed free. destruct free as [x|Θ B s ctx annotation args].
  - destruct (typed_variable_lookup _ _ _ _ typed) as [bound lookup].
    assert (inside : In x (seq 0 (length Γ))) by (apply in_seq; lia).
    destruct k.
    + destruct (pasting_directed_endpoints _ _ _ _ _ _ _ diagram inside lookup) as (? & ? & -> & -> & _).
      split; constructor.
    + destruct (pasting_lookup_classification _ _ diagram _ inside) as [object|(_ & _ & _ & directed)].
      * congruence.
      * rewrite lookup in directed. destruct directed as [impossible _]. discriminate.
  - destruct (TypedAssignedValues.coherence_annotation _ _ _ _ _ _ typed) as (same & _ & _ & substitution).
    assert (images : forall i, operation_free (at_ s i)).
    { intro i. unfold at_. destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
      - eapply Forall_forall; [exact args|now apply nth_In].
      - rewrite nth_overflow by exact outside. constructor. }
    assert (free_type : operation_free_ty (sub_ty (at_ s) B)).
    { now apply ContractionValueExistence.operation_free_type_substitution. }
    rewrite <- same in free_type. now inversion free_type.
Qed.

Local Lemma typed_value_rename Σ Γ E ys ρ t A z :
  definitions_ok Σ -> pasting (tyat Γ) (seq 0 (length Γ)) ->
  Permutation (map ρ (seq 0 (length Γ))) ys ->
  (forall x, In x (seq 0 (length Γ)) -> E (ρ x) = ren_ty ρ (tyat Γ x)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  typed_value_at (tyat Γ) (seq 0 (length Γ)) A z ->
  typed_value_at E ys (ren_ty ρ A) (map (rename_generator ρ) z).
Proof.
  intros checked diagram names lookup typed free fits.
  set (D := tyat Γ) in *.
  set (xs := seq 0 (length Γ)) in *.
  assert (within : List.incl (map ρ xs) ys) by (intros x found; exact (Permutation_in x names found)).
  assert (formed : forall u U, derivable Σ (j_tm Γ u U) -> operation_free u ->
    formed_coherence_terms Σ (ren ρ u)).
  { intros u U typed_u free_u. rewrite ren_tm_as_sub.
    eapply TypedValueUniqueness.typed_operation_free_annotations_under_substitution;
      [exact typed_u|exact free_u|intros; constructor]. }
  assert (rename_end : forall u U a, derivable Σ (j_tm Γ u U) -> operation_free u ->
    value_of D xs u a -> value_of E ys (ren ρ u) (map (rename_generator ρ) a)).
  { intros u U a typed_u free_u value. apply (value_domain E (map ρ xs) ys); [exact within|].
    eapply (Logic.proj1 (CoherenceValueRenaming.rename_values ρ)); [exact value| |exact lookup].
    eapply formed_args_complete.
    rewrite <- (sub_tm_identity u var (fun x => eq_refl)).
    eapply TypedValueUniqueness.typed_operation_free_annotations_under_substitution;
      [exact typed_u|exact free_u|intros; constructor]. }
  destruct A as [|inputs output|k g A l r]; [exact I| |].
  - destruct fits as (ins & out & -> & -> & top).
    exists (map ρ ins), (ρ out). split; [now rewrite CoherenceValueRenaming.rename_var_list|].
    split; [reflexivity|].
    destruct (CoherenceValueRenaming.rename_is_map _ _ _ _ lookup _ _ _ top)
      as (G & chain & piece & degree).
    exists G. repeat split; try assumption.
    eapply (Logic.proj1 (AssignedValueRenaming.piece_domain_inclusion E _ _ within)); exact piece.
  - destruct (typed_cell_value_ends_free Σ Γ t k g A l r diagram typed free) as [free_l free_r].
    pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)) as typed_type.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed_type) as [typed_l typed_r].
    destruct k.
    + destruct fits as (ins & out & a & b & base & left & right & top).
      exists (map ρ ins), (ρ out), (map (rename_generator ρ) a), (map (rename_generator ρ) b).
      split.
      { rewrite CoherenceValueRenaming.rename_view. cbn [base_of]. rewrite base.
        cbn [option_map]. now rewrite CoherenceValueRenaming.rename_var_list. }
      split; [eapply rename_end; eassumption|]. split; [eapply rename_end; eassumption|].
      rewrite CoherenceValueRenaming.rename_levels.
      destruct (CoherenceValueRenaming.rename_is_cell _ _ _ _ lookup _ _ _ _ _ _ _ top)
        as (inputs & output & pieces & boundary).
      split; [eapply Forall_impl; [exact within|exact inputs]|].
      split; [now apply within|]. split; [|exact boundary].
      eapply Forall_impl; [|exact pieces]. intros G (built & grade & gap).
      split; [|now split].
      eapply (Logic.proj1 (AssignedValueRenaming.piece_domain_inclusion E _ _ within)); exact built.
    + destruct (typed_operation_free_pasting_has_value Σ Γ l A diagram typed_l free_l) as (a & left).
      destruct (Logic.proj1 fits a left) as (b & right & same).
      pose proof (rename_end l A a typed_l free_l left) as left_image.
      pose proof (rename_end r A b typed_r free_r right) as right_image.
      pose proof (Permutation_map (rename_generator ρ) same) as equal_images.
      pose proof (Logic.proj1 (TypedValueUniqueness.formed_kernel_values_unique Σ checked)) as unique.
      split; intros chain raw.
      * exists (map (rename_generator ρ) b). split; [exact right_image|].
        eapply Permutation_trans; [eapply unique; [exact raw|eapply formed; eassumption|exact left_image]|exact equal_images].
      * exists (map (rename_generator ρ) a). split; [exact left_image|].
        eapply Permutation_trans; [eapply unique; [exact raw|eapply formed; eassumption|exact right_image]|now symmetry].
Qed.

Theorem typed_contracted_operation_free_assigned_value Σ D st t A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_tm D t A) ->
  operation_free (sub (kappa st) t) ->
  exists z, assigned_value_of (now D st) (rest st) (sub (kappa st) t) z /\
    typed_value_at (now D st) (rest st) (sub_ty (kappa st) A) z.
Proof.
  intros checked contracted typed free.
  pose proof (term_context Σ D t A typed) as formed.
  destruct (Logic.proj2 contracted) as (T & tree & used).
  destruct (contraction_pasting_compact_order D st T tree used) as [reorder order].
  set (names := rev (tree_declarations T)) in *.
  set (Γ := compact_context D st names).
  set (ρ := compact_survivor_renaming names).
  set (u := sub (compact_name names) (sub (kappa st) t)).
  set (B := sub_ty (compact_name names) (sub_ty (kappa st) A)).
  pose proof (typed_contracted_term_in_presentation Σ D st T t A checked
    (Logic.proj1 contracted) tree used typed) as typed_image.
  fold names Γ u B in typed_image.
  destruct (checked_term_scope Σ checked D t A typed) as [_ [term_scope _]].
  assert (compact_free : operation_free u).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact free].
    intros i. unfold compact_name. destruct (surviving_name_index i names); constructor. }
  pose proof (formed_contraction_compact_pasting Σ D st names checked formed contracted reorder order) as pasted.
  fold Γ in pasted.
  destruct (typed_operation_free_assigned_value Σ Γ u B checked pasted typed_image compact_free)
    as (z & certificate & fits).
  destruct (formed_contraction_compact_presentation Σ D st names checked formed contracted reorder order)
    as [labels endpoints].
  assert (domains : Permutation (map ρ (seq 0 (length Γ))) (rest st)).
  { unfold Γ, ρ. rewrite compact_context_length, compact_survivor_renaming_enumerates.
    now apply Permutation_sym. }
  assert (lookup : forall i, In i (seq 0 (length Γ)) -> now D st (ρ i) = ren_ty ρ (tyat Γ i)).
  { unfold Γ, ρ. rewrite compact_context_length. intros i inside. apply in_seq in inside as [_ bound].
    exact (labels i bound). }
  pose proof (endpoints t term_scope) as term_image. fold u ρ in term_image.
  pose proof (Logic.proj2 (typed_compact_contracted_type Σ D st T A checked
    (Logic.proj1 contracted) tree used (Logic.proj2 (term_presupposition Σ D t A checked typed))))
    as type_image. fold names B ρ in type_image.
  rewrite term_image, type_image. exists (map (rename_generator ρ) z). split.
  - exact (assigned_value_rename _ _ _ _ _ domains lookup _ _ certificate).
  - exact (typed_value_rename Σ Γ _ _ ρ u B z checked pasted domains lookup typed_image compact_free fits).
Qed.


Corollary typed_operation_free_contraction_assigned_value Σ D st t A :
  definitions_ok Σ -> Forall operation_free_ty D -> ct D st ->
  derivable Σ (j_tm D t A) -> operation_free t ->
  exists z, assigned_value_of (now D st) (rest st) (sub (kappa st) t) z /\
    typed_value_at (now D st) (rest st) (sub_ty (kappa st) A) z.
Proof.
  intros checked free_context contracted typed free.
  eapply typed_contracted_operation_free_assigned_value;
    [exact checked|exact contracted|exact typed|].
  exact (operation_free_contraction_image D st t free_context contracted free).
Qed.
