(* Value transport for reindexed canonical reflexivity coherences. *)
From CaTTExp.Kernel Require Import Coherence Equal Rules.
From CaTTExp.Facts Require Import ContractionChecks ContractionReflexivity ContractionValueExistence Equality PastingDuality
  PastingDualityGenerators PastingOrientedAnnotations PastingOrientedContractions PastingOrientedTypedValues PastingReflexivityReindexing
  PlanarAssignments Presupposition ReflexivityDirected ReflexivityEquality ReflexivityTemplate RenamingSyntax Substitution TypedValueUniqueness
  TypedOperationFreeValues.
Import ListNotations.

Local Abbreviation shape_of := Orientation.reflexivity_shape_of.
Local Abbreviation hom_shape := PastingReflexivityReindexing.hom_reflexivity_shape.
Local Abbreviation canonical := Orientation.canonical_shape_hom.
Local Abbreviation reindex_args := Orientation.reindex_all_reflexivity_args.
Local Abbreviation selected := Orientation.reflexivity_reindex_plan.

Local Lemma canonical_shape_exact shape g :
  hom_shape (canonical shape g) = shape.
Proof.
  destruct shape as [[n|] kinds].
  - unfold hom_shape, canonical. cbn [base_of option_map fst faces].
    rewrite repeat_length, map_map.
    change ((Some n, rev (map (fun k => k) (rev kinds))) = (Some n, kinds)).
    now rewrite map_id, rev_involutive.
  - unfold hom_shape, canonical. cbn [base_of option_map fst faces].
    rewrite map_map.
    change ((@None nat, rev (map (fun k => k) (rev kinds))) = (None, kinds)).
    now rewrite map_id, rev_involutive.
Qed.

Local Lemma directed_shape A :
  all_to A <-> match shape_of A with
    | (Some _, ks) => Forall (fun k => k = To) ks
    | (None, _) => False
    end.
Proof.
  induction A as [|xs y|k g B IH t u]; cbn [all_to shape_of].
  - tauto.
  - split; [constructor|tauto].
  - destruct (shape_of B) as [[n|] ks]; [|tauto].
    rewrite Forall_cons_iff, IH. reflexivity.
Qed.

Local Lemma oriented_canonical_reflexivity_shape sym H n :
  reflexivity_shape H n ->
  reflexivity_shape (canonical (hom_shape H) (orient_gap sym (length (inputs H)) (gap_of H))) n.
Proof.
  induction 1 as [|H directed bound|H t u n valid IH].
  - destruct sym; constructor.
  - apply reflexivity_shape_directed.
    + apply directed_shape in directed. apply directed_shape.
      now rewrite !PastingReflexivityReindexing.shape_of_type, ?canonical_shape_exact in *.
    + unfold canonical, hom_shape in *. destruct H as [[[xs y]|] g fs];
        cbn [inputs base_of gap_of option_map fst faces] in *.
      * rewrite repeat_length. destruct sym; cbn [orient_gap]; lia.
      * destruct sym; cbn [orient_gap]; lia.
  - rewrite PastingReflexivityReindexing.canonical_shape_add_face.
    apply reflexivity_shape_equality. exact IH.
Qed.

Local Lemma recognized_reflexivity_context_length sym D A H shape :
  selected sym D A = Some (H, shape) ->
  length (reflexivity_context H) = length D.
Proof.
  destruct A as [|xs y|[|] g B t u]; try discriminate.
  unfold selected. rewrite reflexivity_annotation_normal_form.
  destruct (_ && _) eqn:accept; [|discriminate].
  intro found. injection found as <- _.
  apply andb_true_iff in accept as [context _].
  apply (Logic.proj1 (leqb_eq eqty eqty_eq _ _)) in context.
  apply (f_equal (@length ty)) in context. rewrite length_map in context.
  rewrite context, !ReflexivityEquality.reflexivity_context_size.
  now destruct (shape_of B).
Qed.

Local Lemma recognized_reflexivity_is_coherent Σ sym C A H shape :
  derivable Σ (j_ty C A) ->
  selected sym (map (orient_free_ty sym) C) (orient_free_ty sym A) = Some (H, shape) ->
  is_eq A /\ length (reflexivity_context H) = length C /\ coherent (reflexivity_context H) (reflexivity_result H).
Proof.
  intros formed recognized.
  pose proof (recognized_reflexivity_context_length sym _ _ _ _ recognized) as width.
  rewrite length_map in width.
  destruct A as [|xs y|[|] g B t u]; try discriminate.
  split; [exact I|]. split; [exact width|].
  destruct (reflexivity_view_formed_shape Σ C Eq g B t u formed) as (n & valid).
  assert (annotation : orient_free_ty sym (cell Eq g B t u) =
    cell Eq (orient_gap sym (declaration_arity B) g) (orient_free_ty sym B)
      (if orient_exchanges sym B then orient_free_tm sym u else orient_free_tm sym t)
      (if orient_exchanges sym B then orient_free_tm sym t else orient_free_tm sym u)).
  { reflexivity. }
  rewrite annotation in recognized. unfold selected in recognized.
  rewrite reflexivity_annotation_normal_form in recognized.
  destruct (_ && _); [|discriminate].
  injection recognized as <- _.
  apply (reflexivity_shape_coherent _ n).
  rewrite PastingReflexivityReindexing.shape_of_orientation, PastingReflexivityReindexing.shape_of_view.
  exact (oriented_canonical_reflexivity_shape sym (set_gap g (view B)) n valid).
Qed.

Local Lemma reindex_shape_args_permutation {A} sym arity kinds (args : list A) :
  Permutation (Orientation.reindex_shape_args sym arity kinds args) args.
Proof.
  revert args. induction kinds as [|k kinds IH]; intros args.
  - destruct sym, arity, args; cbn [Orientation.reindex_shape_args];
      try reflexivity. apply perm_skip. symmetry. apply Permutation_rev.
  - destruct args as [|y [|x rest]]; cbn [Orientation.reindex_shape_args]; try reflexivity.
    destruct (Orientation.pair_exchange sym arity (length kinds)).
    + transitivity (x :: y :: rest); [now apply perm_skip, perm_skip, IH|apply perm_swap].
    + now apply perm_skip, perm_skip, IH.
Qed.

Local Lemma reindex_args_permutation {A} sym shape (args : list A) :
  Permutation (reindex_args sym shape args) args.
Proof. destruct args; [reflexivity|apply perm_skip, reindex_shape_args_permutation]. Qed.

Local Lemma reindexed_coherence_form sym C B s :
  orient_reindexed_tm sym (coh C B s) =
    reindex_reflexivity_template sym (map (orient_free_ty sym) C) (orient_free_ty sym B)
      (map (orient_reindexed_ty sym) C) (orient_reindexed_ty sym B) (map (orient_reindexed_tm sym) s).
Proof. unfold orient_reindexed_tm, orient_reindexed_ty. cbn [orient_free_tm reindex_reflexivity_tm]. now rewrite !map_map. Qed.

Theorem orient_recognized_reflexivity_value Σ sym C A s H shape D names z :
  derivable Σ (j_ty C A) -> length s = length C ->
  selected sym (map (orient_free_ty sym) C) (orient_free_ty sym A) = Some (H, shape) ->
  Forall (fun t => exists w, value_of (orient_lookup sym D) names (orient_reindexed_tm sym t) w) s ->
  value_of D names (coh C A s) z ->
  value_of (orient_lookup sym D) names (orient_reindexed_tm sym (coh C A s)) [] /\ z = [].
Proof.
  intros formed width recognized args original.
  destruct (recognized_reflexivity_is_coherent Σ sym C A H shape formed recognized)
    as (equality & context_width & coherent').
  split.
  - destruct coherent' as (_ & _ & _ & st & contracted & q & witness).
    assert (empty : q = []).
    { change (the_cell (now (reflexivity_context H) st) (rest st)
        (cell Eq (gap_of H) (sub_ty (kappa st) (wk_ty 1 (reflexivity_shape_type H)))
          (kappa st 0) (kappa st 0)) q) in witness.
      now inversion witness. }
    subst q. rewrite reindexed_coherence_form. unfold reindex_reflexivity_template.
    rewrite recognized, reflexivity_annotation_normal_form.
    set (s' := reindex_args sym shape (map (orient_reindexed_tm sym) s)).
    assert (permuted : Permutation (map (orient_reindexed_tm sym) s) s') by
      (unfold s'; symmetry; apply reindex_args_permutation).
    assert (values : forall c, In c (rest st) -> exists w,
      value_of (orient_lookup sym D) names (nth c s' (var 0)) w).
    { assert (all : Forall (fun t => exists w, value_of (orient_lookup sym D) names t w) s').
      { eapply Permutation_Forall; [exact permuted|now apply Forall_map]. }
      intros c inside. apply (Logic.proj1 (Forall_forall _ _) all), nth_In.
      rewrite <- (Permutation_length permuted), length_map, width, <- context_width.
      exact (contracts_rest_in_range _ _ (Logic.proj1 contracted) c inside). }
    destruct (choose_on_names [] _ _ values) as [v chose].
    change (value_of (orient_lookup sym D) names (coh (reflexivity_context H) (reflexivity_result H) s')
      (flat_map (image v) [])).
    eapply value_coh; [exact contracted|exact witness|exact chose].
  - destruct A as [|xs y|[|] g B t u]; try contradiction.
    inversion original as [| |? ? ? ? ? st q v contracted witness values]; subst.
    assert (empty : q = []) by now inversion witness.
    now subst q.
Qed.

Local Lemma reindexed_annotation sym A :
  orient_reindexed_ty sym A =
    map_annotation_terms (orient_reindexed_tm sym) (orient_declaration sym A).
Proof.
  assert (compose : forall f A,
    reindex_reflexivity_ty sym (map_annotation_terms f A) =
      map_annotation_terms (fun t => reindex_reflexivity_tm sym (f t)) A).
  { intros f X. induction X; cbn [map_annotation_terms reindex_reflexivity_ty]; [reflexivity|now rewrite map_map|now rewrite IHX]. }
  unfold orient_reindexed_ty. rewrite PastingOrientedAnnotations.orient_free_annotation.
  apply compose.
Qed.

Local Lemma reindexed_annotation_image Σ sym C B st z :
  derivable Σ (j_ty C B) -> Forall operation_free_ty C -> ct C st ->
  the_cell (now C st) (rest st) (sub_ty (kappa st) B) z ->
  (match sub_ty (kappa st) B with
   | cell To g A _ _ => g <= declaration_arity A
   | _ => True
   end) ->
  (match sub_ty (kappa st) B with
   | cell _ _ _ t u =>
       oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) t /\
       oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) u
   | _ => True
   end) ->
  exists st', ct (map (orient_reindexed_ty sym) C) st' /\
    reindexed_contraction_state sym st st' /\
    the_cell (orient_lookup sym (now C st)) (rest st)
      (orient_reindexed_ty sym (sub_ty (kappa st) B)) (map (orient_generator sym) z).
Proof.
  intros formed free_context contracted faces bound endpoints.
  destruct (orient_reindexed_formed_contraction_pasting Σ sym C st
    (type_context Σ C B formed) free_context contracted) as (st' & contracted' & state).
  assert (reflected : the_cell (orient_lookup sym (now C st)) (rest st)
    (orient_reindexed_ty sym (sub_ty (kappa st) B)) (map (orient_generator sym) z)).
  { rewrite reindexed_annotation. exact (orient_coherence_annotation_with sym (orient_reindexed_tm sym)
      _ _ _ _ (PastingReflexivityReindexing.reindexed_variable sym) (Logic.proj2 contracted) bound endpoints faces). }
  now exists st'.
Qed.

Theorem orient_unrecognized_coherence_value Σ sym D names C B s st rho v z :
  derivable Σ (j_ty C B) ->
  length s = length C -> Forall operation_free_ty C -> operation_free_ty B ->
  ct C st ->
  the_cell (now C st) (rest st) (sub_ty (kappa st) B) z ->
  generator_image_assignment (now C st) (rest st) D names rho v ->
  selected sym (map (orient_free_ty sym) C) (orient_free_ty sym B) = None ->
  (match sub_ty (kappa st) B with
   | cell To g A _ _ => g <= declaration_arity A
   | _ => True
   end) ->
  (match sub_ty (kappa st) B with
   | cell _ _ _ t u =>
       oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) t /\
       oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) u
   | _ => True
   end) ->
  (forall c, In c (rest st) -> exists w,
    value_of (orient_lookup sym D) names (orient_reindexed_tm sym (nth c s (var 0))) w /\
    Permutation (map (orient_generator sym) (v c)) w) ->
  exists w, value_of (orient_lookup sym D) names (orient_reindexed_tm sym (coh C B s)) w /\
    Permutation (map (orient_generator sym) (flat_map (image v) z)) w.
Proof.
  intros formed width free_context free_type contracted faces assigned recognized bound endpoints values.
  destruct (reindexed_annotation_image Σ sym C B st z formed free_context contracted faces bound endpoints)
    as (st' & contracted' & state & reflected).
  rewrite reindexed_coherence_form. unfold reindex_reflexivity_template. rewrite recognized.
  exact (orient_contracted_coherence_value_with sym (reindexed_contraction_orientation sym)
    D names C B s st st' rho v z width free_context free_type contracted contracted' state
    faces reflected assigned values).
Qed.

Local Lemma reindex_value_arguments_complete sym t :
  value_args_complete t -> value_args_complete (reindex_reflexivity_tm sym t).
Proof.
  revert t. fix IH 2. intros t complete.
  destruct complete as [x|C B s width args]; [constructor|].
  cbn [reindex_reflexivity_tm]. unfold reindex_reflexivity_template.
  assert (mapped : Forall value_args_complete (map (reindex_reflexivity_tm sym) s)).
  { clear width. induction args; cbn [map]; constructor; [now apply IH|exact IHargs]. }
  destruct (selected sym C B) as [[H shape]|] eqn:recognized.
  - rewrite reflexivity_annotation_normal_form. constructor.
    + rewrite (Permutation_length (reindex_args_permutation sym shape _)), length_map.
      now rewrite (recognized_reflexivity_context_length sym C B H shape recognized).
    + eapply Permutation_Forall; [symmetry; apply reindex_args_permutation|exact mapped].
  - constructor; [now rewrite !length_map|exact mapped].
Qed.

Local Lemma orient_reindexed_term_renaming sym rho t :
  operation_free t -> orient_reindexed_tm sym (ren rho t) = ren rho (orient_reindexed_tm sym t).
Proof.
  intros free. rewrite !ren_tm_as_sub.
  now rewrite orient_reindexed_term_substitution by exact free.
Qed.

Local Lemma orient_reindexed_value_arguments_complete sym t :
  value_args_complete t -> value_args_complete (orient_reindexed_tm sym t).
Proof.
  intros complete. apply reindex_value_arguments_complete.
  now apply PastingOrientedTypedValues.orient_value_arguments_complete.
Qed.

Theorem orient_reindexed_nested_typed_value sym Σ :
  definitions_ok Σ -> forall t Γ A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  oriented_endpoint_values sym (orient_reindexed_tm sym) (tyat Γ) (seq 0 (length Γ)) t.
Proof.
  intros checked t Γ A pasted typed free.
  eapply (orient_nested_typed_value_with sym (orient_reindexed_tm sym) (fun _ => True) Σ);
    [apply PastingReflexivityReindexing.reindexed_variable| | | | | | |
     exact checked|exact pasted|exact typed|exact free|exact I].
  - apply orient_reindexed_term_renaming.
  - apply orient_reindexed_value_arguments_complete.
  - firstorder.
  - intros C B s _. induction s; constructor; [exact I|exact IHs].
  - intros C B s st _ _ _. now destruct B.
  - intros E C B s st rho v z T typed_coherence diagram annotation substitution width
      free_context free_type free_args _ contracted witness assignment args bound endpoints values raw original.
    destruct (selected sym (map (orient_free_ty sym) C) (orient_free_ty sym B)) as [[H shape]|] eqn:recognized.
    + assert (all : Forall (fun u => exists w,
        value_of (orient_lookup sym (tyat E)) (seq 0 (length E)) (orient_reindexed_tm sym u) w) s).
      { apply Forall_forall. intros u present. apply In_nth_error in present as (c & found).
        assert (within : c < length C) by (rewrite <- width; apply nth_error_Some; now rewrite found).
        assert (indexed : nth c s (var 0) = u) by now apply nth_error_nth.
        destruct (typed_operation_free_pasting_arguments_have_values Σ E C s diagram substitution free_args c within)
          as (a & value).
        destruct (values c within a value) as (w & oriented_value & _).
        rewrite indexed in oriented_value. now exists w. }
      destruct (orient_recognized_reflexivity_value Σ sym C B s H shape _ _ _
        annotation width recognized all original) as (evaluated & ->).
      now exists [].
    + destruct (orient_unrecognized_coherence_value Σ sym _ _ C B s st rho v z
        annotation width free_context free_type contracted witness assignment recognized bound endpoints)
        as (w & evaluated & same).
      { intros c present. exact (values c (contracts_rest_in_range _ _ (Logic.proj1 contracted) c present) _ (args c present)). }
      exists w. split; [exact evaluated|].
      transitivity (map (orient_generator sym) (flat_map (image v) z)); [|exact same].
      apply Permutation_map.
      eapply typed_operation_free_value_unique; [exact checked|exact typed_coherence|now constructor|exact original|].
      eapply value_coh; [exact contracted|exact witness|exact args].
Qed.

Section OperationFreeReindexing.
Context (sym : pasting_symmetry).
Local Fixpoint operation_free_reindex_tm t (free : operation_free t) {struct free} :
  operation_free (reindex_reflexivity_tm sym t)
with operation_free_reindex_ty A (free : operation_free_ty A) {struct free} :
  operation_free_ty (reindex_reflexivity_ty sym A).
Proof.
  - destruct free as [x|C B s context annotation args]; [constructor|].
    cbn [reindex_reflexivity_tm]. unfold reindex_reflexivity_template.
    assert (args' : Forall operation_free (map (reindex_reflexivity_tm sym) s)).
    { induction args; cbn [map]; constructor; [now apply operation_free_reindex_tm|exact IHargs]. }
    destruct (selected sym C B) as [[H shape]|].
    + rewrite reflexivity_annotation_normal_form.
      destruct (reflexivity_template_operation_free H) as [context' annotation'].
      apply free_coh; [exact context'|exact annotation'|].
      eapply Permutation_Forall; [symmetry; apply reindex_args_permutation|exact args'].
    + apply free_coh; [|now apply operation_free_reindex_ty|exact args'].
      induction context; cbn [map]; constructor; [now apply operation_free_reindex_ty|exact IHcontext].
  - destruct free as [|xs y args output|k g B t u base left right]; cbn [reindex_reflexivity_ty].
    + constructor.
    + constructor; [|now apply operation_free_reindex_tm].
      induction args; cbn [map]; constructor; [now apply operation_free_reindex_tm|exact IHargs].
    + constructor; [now apply operation_free_reindex_ty|now apply operation_free_reindex_tm|now apply operation_free_reindex_tm].
Qed.
End OperationFreeReindexing.

Theorem operation_free_orient_reindexed_tm sym t :
  operation_free t -> operation_free (orient_reindexed_tm sym t).
Proof.
  intros free. apply operation_free_reindex_tm.
  now apply PastingReflexivityReindexing.oriented_free_term.
Qed.

Theorem operation_free_orient_reindexed_ty sym A :
  operation_free_ty A -> operation_free_ty (orient_reindexed_ty sym A).
Proof.
  intros free. apply operation_free_reindex_ty.
  now apply PastingReflexivityReindexing.oriented_free_type.
Qed.

Local Lemma orient_reindexed_contracted_endpoint Σ sym C st t A :
  definitions_ok Σ -> Forall operation_free_ty C -> ct C st ->
  derivable Σ (j_tm C t A) -> operation_free t ->
  oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) (sub (kappa st) t).
Proof.
  intros checked free_context contracted typed free.
  eapply (PastingOrientedTypedValues.orient_contracted_endpoint_with sym (orient_reindexed_tm sym)
    (fun _ => True) Σ C st t A);
    [apply orient_reindexed_term_renaming|apply orient_reindexed_value_arguments_complete|
     exact checked|exact contracted|exact typed| |intros; exact I|].
  - exact (operation_free_contraction_image C st t free_context contracted free).
  - intros u Γ B _ pasted typed_u free_u _. now apply (orient_reindexed_nested_typed_value sym Σ checked u Γ B).
Qed.

Theorem orient_reindexed_coherent Σ sym C B :
  definitions_ok Σ -> derivable Σ (j_ty C B) -> coherent C B ->
  coherent (map (orient_reindexed_ty sym) C) (orient_reindexed_ty sym B).
Proof.
  intros checked formed (nonstar & free_context & free_type & st & contracted & z & witness).
  assert (bound : match sub_ty (kappa st) B with
    | cell To g A _ _ => g <= declaration_arity A
    | _ => True
    end).
  { destruct B as [|xs y|[|] g A t u]; try exact I.
    change (g <= declaration_arity (sub_ty (kappa st) A)).
    rewrite PastingOrientedContractions.sub_ty_arity.
    now apply (reflexivity_view_gap_bound Σ C To g A t u). }
  assert (endpoints : match sub_ty (kappa st) B with
    | cell _ _ _ t u =>
        oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) t /\
        oriented_endpoint_values sym (orient_reindexed_tm sym) (now C st) (rest st) u
    | _ => True
    end).
  { destruct B as [|xs y|k g A t u]; [exact I|exact I|].
    destruct (typed_cell_endpoints Σ C k g A t u formed) as [typed_t typed_u].
    inversion free_type as [| |? ? ? ? ? _ free_t free_u]; subst.
    exact (conj
      (orient_reindexed_contracted_endpoint Σ sym C st t A checked free_context contracted typed_t free_t)
      (orient_reindexed_contracted_endpoint Σ sym C st u A checked free_context contracted typed_u free_u)). }
  destruct (reindexed_annotation_image Σ sym C B st z formed free_context contracted witness bound endpoints)
    as (st' & contracted' & state & oriented_witness).
  split.
  - rewrite reindexed_annotation. destruct B as [|xs y|k g A t u]; [contradiction|discriminate|].
    destruct A; cbn [orient_declaration]; try discriminate;
      destruct (exchange_faces sym _); discriminate.
  - split.
    + apply Forall_map. eapply Forall_impl; [apply operation_free_orient_reindexed_ty|exact free_context].
    + split; [now apply operation_free_orient_reindexed_ty|].
      exists st'. split; [exact contracted'|].
      exists (map (orient_generator sym) z).
      exact (orient_contracted_annotation_with sym (reindexed_contraction_orientation sym) C B st st' z
        free_context free_type contracted state oriented_witness).
Qed.
