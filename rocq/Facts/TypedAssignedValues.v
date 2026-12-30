(* Certified raw kernel values for typed operation-free terms in a pasting. *)
From Stdlib Require Import Lists.List Lia Wellfounded.Inverse_Image.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules.
From CaTTExp.Facts Require Import AssignedCoherenceResults AssignedValueRenaming
  CoherenceEvalRank CoherenceRankRenaming CompleteSubstitution ContractedArgumentShape ContractionCompactContext
  ContractionCompactPresentation ContractionCompactSC ContractionPastingOrder
  ContractionValueAlignment ContractionValueExistence DirectedVariableValues
  FiniteSubstitution JudgmentPresentations OperationFreeTyping PlanarMapSubstitution PlanarMapValues PlanarCellImage CellImageBoundary MapPreservingImageAssignment KernelPieces
  Presupposition RenamingInduction StructuralStatementProofs Substitution SubstitutionInduction SubstitutionJudgment TypingScope
  TypedArgumentCertificates TypedObjectEqualities TypedPlanarMapValues TypedValueUniqueness
  ValueImageSubstitution.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Definition has_assigned_value Σ t :=
  forall Γ A, pasting (tyat Γ) (seq 0 (length Γ)) ->
    derivable Σ (j_tm Γ t A) -> operation_free t ->
    exists z, assigned_value_of (tyat Γ) (seq 0 (length Γ)) t z /\
      typed_value_at (tyat Γ) (seq 0 (length Γ)) A z.

Local Definition lower_term t u :=
  coherence_rank_lt (coherence_query_rank (eval_term t)) (coherence_query_rank (eval_term u)).

Local Lemma lower_term_wf : well_founded lower_term.
Proof. unfold lower_term. apply wf_inverse_image, CoherenceEvalRank.coherence_rank_wf. Qed.

Local Lemma lower_argument Θ A s i :
  i < length s -> lower_term (at_ s i) (coh Θ A s).
Proof.
  intros bound. unfold at_, lower_term.
  rewrite (nth_indep _ (var (i - length s)) (var 0)) by exact bound.
  apply coherence_query_call_decreases, eval_calls_argument.
Qed.

Local Lemma coherence_annotation Σ Γ Θ B s A :
  derivable Σ (j_tm Γ (coh Θ B s) A) ->
  A = sub_ty (at_ s) B /\ derivable Σ (j_ty Θ B) /\ coherent Θ B /\
  derivable Σ (j_sub Γ s Θ).
Proof.
  intros typed.
  apply term_derivation_iff in typed as (ps & row & premises).
  cbn [rule_tm] in row. injection row as <- <-.
  split; [reflexivity|].
  split; [exact (Forall_inv premises)|].
  split.
  - exact (derivable_side_holds Σ _ (Forall_inv (Forall_inv_tail premises))).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))).
Qed.

Local Lemma certify_contracted_endpoint Σ Θ st q t A z :
  definitions_ok Σ -> ct Θ st -> Forall operation_free_ty Θ ->
  derivable Σ (j_tm Θ t A) -> operation_free t ->
  lower_term (sub (kappa st) t) q ->
  (forall u, lower_term u q -> has_assigned_value Σ u) ->
  value_of (now Θ st) (rest st) (sub (kappa st) t) z ->
  exists w, assigned_value_of (now Θ st) (rest st) (sub (kappa st) t) w /\ Permutation w z.
Proof.
  intros checked contracted free_context typed free smaller IH known.
  pose proof (term_context Σ Θ t A typed) as formed.
  destruct (Logic.proj2 contracted) as (T & tree & used).
  destruct (contraction_pasting_compact_order Θ st T tree used) as [reorder order].
  set (names := rev (tree_declarations T)) in *.
  set (Γ := compact_context Θ st names).
  set (rho := compact_survivor_renaming names).
  set (u := sub (compact_name names) (sub (kappa st) t)).
  pose proof (contraction_pasting_substitution_from_ambient_transport Σ Θ st T
    checked formed (Logic.proj1 contracted) tree used) as typed_sub.
  fold names Γ in typed_sub.
  pose proof (substitute_complete_term Σ checked Θ Γ _ t A typed_sub typed) as typed_image.
  destruct (checked_term_scope Σ checked Θ t A typed) as [_ [scope _]].
  assert (compact_image : sub (at_ (compact_arguments Θ st names)) t = u).
  { unfold u.
    rewrite (sub_tm_comp t _ _ (fun x => sub (compact_name names) (kappa st x))) by reflexivity.
    eapply sub_tm_agree; [exact scope|].
    intros x within. now apply ContractionCompactTyping.compact_arguments_at. }
  change (derivable Σ (j_tm Γ (sub (at_ (compact_arguments Θ st names)) t)
    (A[^ compact_arguments Θ st names]))) in typed_image.
  rewrite compact_image in typed_image.
  pose proof (operation_free_contraction_image Θ st t free_context contracted free) as raw_free.
  assert (compact_free : operation_free u).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact raw_free].
    intros x. unfold compact_name. destruct (surviving_name_index x names); constructor. }
  destruct (formed_contraction_compact_presentation Σ Θ st names checked formed contracted reorder order)
    as [labels endpoints].
  pose proof (endpoints t scope) as recovered. fold rho u in recovered.
  assert (lower : lower_term u q).
  { unfold lower_term. rewrite <- (coherence_term_rank_renaming rho u), <- recovered. exact smaller. }
  pose proof (formed_contraction_compact_pasting Σ Θ st names checked formed contracted reorder order) as pasted.
  fold Γ in pasted.
  destruct (IH u lower Γ _ pasted typed_image compact_free) as (v & certified & _).
  assert (domains : Permutation (map rho (seq 0 (length Γ))) (rest st)).
  { unfold Γ, rho. rewrite compact_context_length, compact_survivor_renaming_enumerates.
    now apply Permutation_sym. }
  assert (agrees : forall i, In i (seq 0 (length Γ)) -> now Θ st (rho i) = ren_ty rho (tyat Γ i)).
  { unfold Γ, rho. rewrite compact_context_length. intros i inside. apply in_seq in inside as [_ bound].
    exact (labels i bound). }
  pose proof (assigned_value_rename _ _ _ _ _ domains agrees _ _ certified) as renamed.
  rewrite <- recovered in renamed.
  eexists. split; [exact renamed|].
  eapply typed_contracted_operation_free_value_unique; [exact checked|exact contracted|exact typed|exact raw_free| |exact known].
  exact (assigned_value_is_value _ _ _ _ renamed).
Qed.

Local Lemma assigned_variable_at Σ x : has_assigned_value Σ (var x).
Proof.
  intros Γ A pasted typed _.
  destruct (typed_variable_lookup Σ Γ x A typed) as [bound lookup].
  assert (inside : In x (seq 0 (length Γ))) by (apply in_seq; lia).
  destruct A as [|inputs output|[|] g B l r].
  - exists [GE x]. split; [now constructor; apply value_ob|exact I].
  - destruct pasted as (T & tree & used).
    destruct (typed_operation_free_planar_map_has_named_value Σ Γ T (var x) _ _
      tree used typed (free_var x)) as (ins & out & -> & -> & h & val).
    exists (planar_map_chain (tyat Γ) T ins out h). split; [now constructor|].
    exists ins, out. split; [reflexivity|]. split; [reflexivity|].
    eapply planar_map_chain_sound; eassumption.
  - destruct (typed_directed_pasting_variable_value Σ Γ x g B l r pasted typed)
      as (ins & out & a & b & z & base & left & right & val & top).
    exists z. split; [now constructor|]. now exists ins, out, a, b.
  - destruct (pasting_lookup_classification (tyat Γ) _ pasted x inside)
      as [object|(_ & _ & _ & directed)].
    + congruence.
    + rewrite lookup in directed. destruct directed as [impossible _]. discriminate.
Qed.

Local Lemma lower_term_transitive t u v : lower_term t u -> lower_term u v -> lower_term t v.
Proof. unfold lower_term, coherence_rank_lt. intuition lia. Qed.

Local Lemma lower_coherence_endpoints Θ st k g B l r s :
  ct Θ st ->
  lower_term (sub (kappa st) l) (coh Θ (cell k g B l r) s) /\
  lower_term (sub (kappa st) r) (coh Θ (cell k g B l r) s).
Proof.
  intro contracted.
  pose proof (coherence_query_call_decreases _ _
    (eval_calls_contracted_type Θ (cell k g B l r) s st (Logic.proj1 (Logic.proj1 contracted)))) as type_lower.
  change (coherence_rank_lt (coherence_query_rank (eval_type
    (cell k g (sub_ty (kappa st) B) (sub (kappa st) l) (sub (kappa st) r))))
    (coherence_query_rank (eval_term (coh Θ (cell k g B l r) s)))) in type_lower.
  unfold lower_term, coherence_rank_lt in *. split.
  - pose proof (coherence_query_call_decreases _ _
      (one_calls_left k g (sub_ty (kappa st) B) (sub (kappa st) l) (sub (kappa st) r))).
    unfold coherence_rank_lt in H. intuition lia.
  - pose proof (coherence_query_call_decreases _ _
      (one_calls_right k g (sub_ty (kappa st) B) (sub (kappa st) l) (sub (kappa st) r))).
    unfold coherence_rank_lt in H. intuition lia.
Qed.

Local Theorem typed_operation_free_assigned_values Σ :
  definitions_ok Σ -> forall t, has_assigned_value Σ t.
Proof.
  intros checked. apply (well_founded_induction lower_term_wf).
  intros t IH Γ A diagram typed free.
  destruct free as [x|Θ B s free_context free_type free_args].
  - exact (assigned_variable_at Σ x Γ A diagram typed (free_var x)).
  - destruct (coherence_annotation Σ Γ Θ B s A typed) as (-> & annotation & side & substitution).
    destruct side as (nonstar & _ & _ & st & contracted & z & witness).
    pose proof (type_context Σ Θ B annotation) as formed.
    pose proof (substitution_length Σ Γ s Θ substitution) as width.
    pose proof (Logic.proj1 (Logic.proj1 contracted)) as run.
    assert (arguments : forall i, i < length Θ -> exists w,
      assigned_value_of (tyat Γ) (seq 0 (length Γ)) (at_ s i) w /\
      typed_value_at (tyat Γ) (seq 0 (length Γ)) (sub_ty (at_ s) (tyat Θ i)) w).
    { intros i bound. destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
      apply IH; [apply lower_argument; now rewrite width|exact diagram| |].
      - unfold tyat. destruct (nth_error Θ i) as [D|] eqn:found.
        + exact (images i D found).
        + now apply nth_error_Some in bound.
      - exact (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s i substitution free_args bound). }
    destruct (typed_coherence_argument_assignment Σ Γ Θ s st checked formed free_context
      substitution free_args diagram contracted arguments) as (v & args & assignment & boundaries).
    pose proof (TypedArgumentCertificates.argument_equalities Γ Θ s arguments) as identifies.
    pose proof (fun t => typed_contraction_factors_endpoint_values Σ Γ Θ s st t
      checked free_context diagram substitution free_args identifies run) as aligned.
    pose proof (TypedPlanarMapValues.typed_arguments_solve_object_equalities Σ Γ Θ s diagram substitution free_args) as solves.
    set (E := tyat Γ) in *.
    set (ys := seq 0 (length Γ)) in *.
    set (rho := coherence_object_images s) in *.
    destruct B as [|inputs output|k g B l r].
    + contradiction.
    + change (the_cell (now Θ st) (rest st)
        (maps (map (sub (kappa st)) inputs) (sub (kappa st) output)) z) in witness.
      inversion witness as [D xs ins out w one| |]; subst.
      assert (source_base : base_of (view (sub_ty (kappa st) (maps inputs output))) =
        Some (map var ins, var out)).
      { change (Some (map (sub (kappa st)) inputs, sub (kappa st) output) = Some (map var ins, var out)). now rewrite <- H1, <- H2. }
      destruct (contracted_type_base Σ Γ Θ s st (maps inputs output) ins out
        formed free_context annotation free_type substitution free_args run solves source_base)
        as (_ & _ & base).
      change (Some (map (sub (at_ s)) inputs, sub (at_ s) output) =
        Some (map var (map rho ins), var (rho out))) in base.
      injection base as left right.
      exists (flat_map (image v) z). split.
      * exact (assigned_coherence_from_arguments Θ (maps inputs output) s st E ys rho v z
          width contracted witness (map_preserving_generators _ _ _ _ _ _ assignment) args).
      * exists (map rho ins), (rho out). split; [exact left|]. split; [exact right|].
        eapply map_image_preserves; [|exact (Logic.proj1 one)].
        exact (map_preserving_maps _ _ _ _ _ _ assignment).
    + pose proof (OperationFreeTyping.cell_type_base_formed Σ Θ k g B l r annotation) as base_typed.
      destruct (typed_cell_endpoints Σ Θ k g B l r annotation) as [left_typed right_typed].
      inversion free_type as [| |? ? ? ? ? base_free left_free right_free]; subst.
      destruct (lower_coherence_endpoints Θ st k g B l r s contracted) as [lower_l lower_r].
      change (the_cell (now Θ st) (rest st)
        (cell k g (sub_ty (kappa st) B) (sub (kappa st) l) (sub (kappa st) r)) z) in witness.
      destruct k.
      * inversion witness as [|D xs g' B' l' r' ins out a b w base raw_left raw_right one|]; subst.
        destruct (contracted_type_base Σ Γ Θ s st B ins out
          formed free_context base_typed base_free substitution free_args run solves base)
          as (in_types & out_type & actual_base).
        destruct (certify_contracted_endpoint Σ Θ st _ l B a checked contracted free_context
          left_typed left_free lower_l IH raw_left) as (a' & left & same_left).
        destruct (certify_contracted_endpoint Σ Θ st _ r B b checked contracted free_context
          right_typed right_free lower_r IH raw_right) as (b' & right & same_right).
        assert (top : is_cell (now Θ st) (rest st) g ins out (S (levels B)) a' b' z).
        { rewrite <- (CoherenceEvalRank.sub_levels (kappa st) B).
          eapply AssignedCoherenceArguments.image_cell_endpoints_permutation;
            [symmetry; exact same_left|symmetry; exact same_right|exact (Logic.proj1 one)]. }
        destruct (assigned_directed_coherence_result Θ B s st E ys rho v g l r ins out a' b' z
          width contracted witness (map_preserving_generators _ _ _ _ _ _ assignment)
          boundaries args left right (aligned l) (aligned r) in_types out_type top)
          as (result & left_arg & right_arg & at_left & at_right & cell).
        exists (flat_map (image v) z). split; [exact result|].
        exists (map rho ins), (rho out), left_arg, right_arg.
        change (base_of (view (sub_ty (at_ s) B)) = Some (map var (map rho ins), var (rho out)) /\
          value_of E ys (sub (at_ s) l) left_arg /\ value_of E ys (sub (at_ s) r) right_arg /\
          is_cell E ys g (map rho ins) (rho out) (S (levels (sub_ty (at_ s) B))) left_arg right_arg (flat_map (image v) z)).
        rewrite (CoherenceEvalRank.sub_levels (at_ s) B). tauto.
      * inversion witness as [| |D xs g' B' l' r' a b raw_left raw_right same]; subst.
        destruct (certify_contracted_endpoint Σ Θ st _ l B a checked contracted free_context
          left_typed left_free lower_l IH raw_left) as (a' & left & same_left).
        destruct (certify_contracted_endpoint Σ Θ st _ r B b checked contracted free_context
          right_typed right_free lower_r IH raw_right) as (b' & right & same_right).
        assert (equivalent : Permutation a' b') by (transitivity a; [exact same_left|transitivity b; [exact same|now symmetry]]).
        assert (unique : forall t, derivable Σ (j_tm Θ t B) -> operation_free t ->
          forall x y, value_of E ys (sub (at_ s) t) x -> value_of E ys (sub (at_ s) t) y ->
          Permutation x y).
        { intros t' t_typed t_free x y first second.
          eapply typed_operation_free_value_unique; [exact checked| | |exact first|exact second].
          - exact (substitute_complete_term Σ checked Θ Γ s t' B substitution t_typed).
          - apply ContractionValueExistence.operation_free_term_substitution; [|exact t_free].
            intros i. unfold at_.
            destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
            + eapply Forall_forall; [exact free_args|now apply nth_In].
            + rewrite nth_overflow by exact outside. constructor. }
        destruct (assigned_equality_coherence_result Θ B s st E ys rho v g l r a' b'
          width contracted witness (map_preserving_generators _ _ _ _ _ _ assignment)
          args left right equivalent (aligned l) (aligned r)
          (unique l left_typed left_free) (unique r right_typed right_free)) as [result value].
        now exists [].
Qed.

Theorem typed_operation_free_assigned_value Σ Γ t A :
  definitions_ok Σ -> pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, assigned_value_of (tyat Γ) (seq 0 (length Γ)) t z /\
    typed_value_at (tyat Γ) (seq 0 (length Γ)) A z.
Proof.
  intros checked. exact (typed_operation_free_assigned_values Σ checked t Γ A).
Qed.
