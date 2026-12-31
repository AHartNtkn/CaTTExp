(* Typing canonical reflexivity after reordering its bound arguments. *)
From CaTTExp.Kernel Require Import Coherence Equal Rules.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionChecks ContractionReflexivity
  Equality PastingDuality PastingOrientedContractions PastingReflexivityReindexing
  PastingReindexedValues Presupposition ReflexivityEquality ReflexivityTemplate
  RenamingSyntax Substitution.
Import ListNotations.

Local Abbreviation selected := Orientation.reflexivity_reindex_plan.
Local Abbreviation canonical := Orientation.canonical_shape_hom.
Local Abbreviation shape_of := Orientation.reflexivity_shape_of.
Local Abbreviation reindex_args := Orientation.reindex_all_reflexivity_args.

Local Lemma recognized_source sym D A H shape :
  selected sym D A = Some (H, shape) ->
  exists K, D = map (orient_free_ty sym) (reflexivity_context K) /\
    A = orient_free_ty sym (reflexivity_result K) /\
    (sym = Mirror -> gap_of K <= length (inputs K)).
Proof.
  destruct A as [|xs y|[|] g B t u]; try discriminate.
  unfold selected. set (K := canonical (shape_of B) (orient_gap sym (declaration_arity B) g)).
  rewrite reflexivity_annotation_normal_form.
  destruct (_ && _) eqn:accepted; [|discriminate]. intros _.
  exists K. apply andb_true_iff in accepted as [context annotation].
  apply (Logic.proj1 (leqb_eq _ eqty_eq _ _)) in context.
  apply (Logic.proj1 (eqty_eq _ _)) in annotation.
  split; [exact context|]. split; [exact annotation|].
  intros ->. unfold K. rewrite PastingReflexivityReindexing.reflexivity_arity.
  destruct (shape_of B) as [[n|] ks]; cbn [canonical inputs base_of gap_of option_map fst orient_gap].
  - rewrite repeat_length. lia.
  - lia.
Qed.

Local Lemma reflexivity_template_base_gap K :
  faces (view (wk_ty 1 (reflexivity_shape_type K))) <> [] ->
  gap_of (view (wk_ty 1 (reflexivity_shape_type K))) = gap_of K.
Proof.
  destruct K as [base g fs]. induction fs as [|[[k t] u] fs _] using rev_ind.
  - destruct base as [[xs y]|].
    + rewrite (Logic.proj1 (Logic.proj2 (ContractionReflexivityTyping.reflexivity_shape_map_base xs y g))).
      contradiction.
    + contradiction.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_shape_type_add_face. reflexivity.
Qed.

Local Lemma reflexivity_template_base_arity K :
  declaration_arity (wk_ty 1 (reflexivity_shape_type K)) = length (inputs K).
Proof.
  rewrite PastingReflexivityReindexing.reflexivity_arity, PastingReflexivityReindexing.reflexivity_base_shape.
  unfold PastingReflexivityReindexing.hom_reflexivity_shape, inputs.
  now destruct (base_of K) as [[xs y]|].
Qed.

Local Lemma orient_variable_list sym xs :
  map (orient_reindexed_tm sym) (map var xs) = map var xs.
Proof. induction xs; cbn [map]; [reflexivity|now rewrite PastingReflexivityReindexing.reindexed_variable, IHxs]. Qed.

Local Lemma instantiate_variables s :
  sub_args (at_ s) (ids (length s)) = s.
Proof.
  unfold sub_args, ids. rewrite map_map.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_seq.
  - intros i inside. rewrite length_map, length_seq in inside.
    rewrite (@nth_indep tm _ i (var 0) (at_ s 0)) by now rewrite length_map, length_seq.
    change (nth i (map (at_ s) (seq 0 (length s))) (at_ s 0) = nth i s (var 0)).
    rewrite map_nth, seq_nth by exact inside. apply nth_indep. exact inside.
Qed.

Local Lemma orient_at sym s i :
  orient_reindexed_tm sym (at_ s i) = at_ (map (orient_reindexed_tm sym) s) i.
Proof.
  unfold at_. rewrite length_map.
  symmetry. exact (map_nth (orient_reindexed_tm sym) s (var (i - length s)) i).
Qed.

Theorem orient_recognized_reflexivity_typing Σ sym Γ C B s H shape :
  definitions_ok Σ -> operation_free_ty B ->
  selected sym (map (orient_free_ty sym) C) (orient_free_ty sym B) = Some (H, shape) ->
  derivable Σ (j_ty (map (orient_reindexed_ty sym) C) (orient_reindexed_ty sym B)) ->
  derivable Σ (j_sub (map (orient_reindexed_ty sym) Γ) (map (orient_reindexed_tm sym) s)
    (map (orient_reindexed_ty sym) C)) ->
  derivable Σ (j_tm (map (orient_reindexed_ty sym) Γ) (orient_reindexed_tm sym (coh C B s))
    (orient_reindexed_ty sym (B[^ s]))).
Proof.
  intros checked free recognized formed args.
  destruct (recognized_source sym _ _ H shape recognized) as (K & context & annotation & bound).
  assert (annotation' : orient_reindexed_ty sym B = orient_reindexed_ty sym (reflexivity_result K)).
  { unfold orient_reindexed_ty. now rewrite annotation. }
  set (Q := wk_ty 1 (reflexivity_shape_type K)).
  set (g := orient_gap sym (declaration_arity Q) (gap_of K)).
  assert (result : orient_reindexed_ty sym B =
    cell Eq g (orient_reindexed_ty sym Q) (var 0) (var 0)).
  { rewrite annotation'. unfold reflexivity_result. fold Q.
    rewrite PastingReflexivityReindexing.reindexed_cell_type.
    now destruct (orient_exchanges sym Q). }
  rewrite result in formed.
  pose proof (refl_at_typed Σ _ g _ _ _ formed) as open_reflexivity.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args open_reflexivity) as instantiated.
  rewrite orient_reindexed_type_substitution by exact free.
  rewrite (sub_ty_ext (orient_reindexed_ty sym B) _ _ (orient_at sym s)), result.
  assert (reflected_open : orient_reindexed_tm sym
      (coh (reflexivity_context K) (reflexivity_result K) (ids (length (reflexivity_context K)))) =
    refl_at g (orient_reindexed_ty sym Q) (var 0)).
  { unfold ids. rewrite <- (reflexivity_at_template_variables K 0). fold Q.
    rewrite orient_reindexed_reflexivity; [reflexivity|apply reflexivity_template_base_gap|].
    intros mirror _. unfold Q. rewrite reflexivity_template_base_arity. now apply bound. }
  assert (width : length (map (orient_reindexed_tm sym) s) = length (reflexivity_context K)).
  { apply SubstitutionJudgment.substitution_iff in args as [_ args].
    apply SubstitutionJudgment.arguments_length in args.
    apply (f_equal (@length ty)) in context.
    repeat rewrite length_map in args. repeat rewrite length_map in context.
    rewrite length_map. exact (eq_trans args context). }
  rewrite <- reflected_open in instantiated.
  rewrite PastingReindexedValues.reindexed_coherence_form in instantiated |- *.
  unfold reindex_reflexivity_template in instantiated |- *.
  rewrite <- context, <- annotation, recognized, reflexivity_annotation_normal_form in instantiated.
  rewrite recognized, reflexivity_annotation_normal_form.
  unfold ids at 1 in instantiated. rewrite orient_variable_list in instantiated.
  change (derivable Σ (j_tm (map (orient_reindexed_ty sym) Γ)
    (coh (reflexivity_context H) (reflexivity_result H)
      (sub_args (at_ (map (orient_reindexed_tm sym) s))
        (reindex_args sym shape (ids (length (reflexivity_context K))))))
    ((cell Eq g (orient_reindexed_ty sym Q) (var 0) (var 0))[^ map (orient_reindexed_tm sym) s])))
    in instantiated.
  unfold sub_args in instantiated.
  rewrite <- PastingReflexivityReindexing.reindex_all_args_map in instantiated.
  fold (sub_args (at_ (map (orient_reindexed_tm sym) s)) (ids (length (reflexivity_context K)))) in instantiated.
  rewrite <- width, instantiate_variables in instantiated.
  exact instantiated.
Qed.
