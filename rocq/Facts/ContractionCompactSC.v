(* Typing for a coherence's contracted annotation and its endpoints. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionCompactPresentation
  ContractionCompactContext ContractionCompactTyping ContractionPastingOrder
  ContractionRank ContractionTypedAgreement FiniteSubstitution Presupposition StructuralStatementProofs
  Substitution SubstitutionJudgment TypingScope.

Theorem typed_compact_contracted_type Σ D st T A :
  definitions_ok Σ -> contracts D st ->
  planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  derivable Σ (j_ty D A) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_ty (compact_context D st names)
    (sub_ty (compact_name names) (sub_ty (kappa st) A))) /\
  sub_ty (kappa st) A = ren_ty (compact_survivor_renaming names)
    (sub_ty (compact_name names) (sub_ty (kappa st) A)).
Proof.
  intros checked contracted tree used typed names.
  pose proof (type_context Σ D A typed) as formed.
  destruct (contraction_pasting_compact_order D st T tree used) as [reorder order].
  fold names in reorder, order.
  pose proof (Logic.proj2 (checked_type_scope Σ checked D A typed)) as scoped.
  split.
  - pose proof (contraction_pasting_substitution_from_ambient_transport Σ D st T
      checked formed contracted tree used) as arguments.
    fold names in arguments.
    pose proof (substitute_complete_type Σ checked D _ _ A arguments typed) as compact_typed.
    change (derivable Σ (j_ty (compact_context D st names)
      (sub_ty (at_ (compact_arguments D st names)) A))) in compact_typed.
    rewrite (sub_ty_comp A _ _
      (compose_sub (kappa st) (compact_name names))) by reflexivity.
    erewrite <- sub_ty_agree; [exact compact_typed|exact scoped|].
    intros x bound. unfold compose_sub. now apply ContractionCompactTyping.compact_arguments_at.
  - assert (finished : ct D st).
    { split; [exact contracted|]. exists T. now split. }
    pose proof (checked_context_scope Σ checked D formed) as ctx.
    destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
      (formed_contraction_endpoint_closure Σ D checked formed) (Logic.proj1 contracted))
      as [state _].
    apply (compact_type_image D st names A); try assumption.
    + exact (formed_contraction_survivor_support Σ D st checked formed finished).
    + intros x present. exact (Permutation_in x reorder present).
Qed.

Corollary typed_compact_contracted_endpoints Σ D st T k g A t u :
  definitions_ok Σ -> contracts D st ->
  planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  derivable Σ (j_ty D (cell k g A t u)) ->
  let names := rev (tree_declarations T) in
  let Γ := compact_context D st names in
  let f := compose_sub (kappa st) (compact_name names) in
  derivable Σ (j_tm Γ (sub f t) (sub_ty f A)) /\
  derivable Σ (j_tm Γ (sub f u) (sub_ty f A)) /\
  sub (kappa st) t = ren (compact_survivor_renaming names) (sub f t) /\
  sub (kappa st) u = ren (compact_survivor_renaming names) (sub f u).
Proof.
  intros checked contracted tree used typed names Γ f.
  destruct (typed_compact_contracted_type Σ D st T _ checked contracted tree used typed)
    as [typed_compact recovered].
  fold names in typed_compact, recovered.
  change (derivable Σ (j_ty Γ
    (cell k g (sub_ty (compact_name names) (sub_ty (kappa st) A))
      (sub (compact_name names) (sub (kappa st) t))
      (sub (compact_name names) (sub (kappa st) u))))) in typed_compact.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed_compact) as [left right].
  rewrite (sub_ty_comp A _ _ f) in left, right by reflexivity.
  rewrite (sub_tm_comp t _ _ f) in left by reflexivity.
  rewrite (sub_tm_comp u _ _ f) in right by reflexivity.
  change (cell k g (sub_ty (kappa st) A) (sub (kappa st) t) (sub (kappa st) u) =
    cell k g
      (ren_ty (compact_survivor_renaming names) (sub_ty (compact_name names) (sub_ty (kappa st) A)))
      (ren (compact_survivor_renaming names) (sub (compact_name names) (sub (kappa st) t)))
      (ren (compact_survivor_renaming names) (sub (compact_name names) (sub (kappa st) u)))) in recovered.
  injection recovered as _ equal_left equal_right.
  rewrite (sub_tm_comp t _ _ f) in equal_left by reflexivity.
  rewrite (sub_tm_comp u _ _ f) in equal_right by reflexivity.
  now repeat split.
Qed.

Theorem typed_compact_sc_presentation Σ D st A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_ty D A) ->
  exists Γ ρ B,
    pasting (tyat Γ) (seq 0 (length Γ)) /\
    Permutation (map ρ (seq 0 (length Γ))) (rest st) /\
    (forall i, i < length Γ -> now D st (ρ i) = ren_ty ρ (tyat Γ i)) /\
    derivable Σ (j_ty Γ B) /\ sub_ty (kappa st) A = ren_ty ρ B.
Proof.
  intros checked contracted typed.
  pose proof (type_context Σ D A typed) as formed.
  destruct (Logic.proj2 contracted) as (T & tree & used).
  destruct (contraction_pasting_compact_order D st T tree used) as [reorder order].
  set (names := rev (tree_declarations T)) in *.
  exists (compact_context D st names), (compact_survivor_renaming names),
    (sub_ty (compact_name names) (sub_ty (kappa st) A)).
  split.
  - exact (formed_contraction_compact_pasting Σ D st names checked formed contracted reorder order).
  - split.
    + rewrite compact_context_length, compact_survivor_renaming_enumerates.
      now apply Permutation_sym.
    + split.
      * rewrite compact_context_length.
        exact (Logic.proj1 (formed_contraction_compact_presentation Σ D st names
          checked formed contracted reorder order)).
      * exact (typed_compact_contracted_type Σ D st T A checked (Logic.proj1 contracted) tree used typed).
Qed.
