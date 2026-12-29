(* The map classifying the constant sphere at a point of G. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaGeneratorsTyping CompleteSubstitution LiftsFormation
  LiftsStructureTyping NaturalNumberFormation NullaryProductFormation PlacesAmbientOrdinaryComma
  Presupposition ProductProjectionTyping RunSound SourceSubstitution SphereOverFormation
  SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition gap_inverse_assoc W X Y Z f g h :=
  glue (H1 W Z) [thenm W X Z f (thenm X Y Z g h); comp3 W X Y Z f g h]
    [(0, 1, assoc W X Y Z f g h)] 1 0.

Local Definition inverse_assoc_context : list ty :=
  [maps [var 3] (var 2); maps [var 3] (var 2); maps [var 3] (var 2); star; star; star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma inverse_assoc_template Σ :
  let W := var 6 in let X := var 5 in let Y := var 4 in let Z := var 3 in
  let f := var 2 in let g := var 1 in let h := var 0 in
  derivable Σ (j_tm inverse_assoc_context (gap_inverse_assoc W X Y Z f g h)
    (eqT (maps [W] Z) (comp3 W X Y Z f g h) (thenm W X Z f (thenm X Y Z g h)))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 24 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma gap_inverse_assoc_typed Σ Γ W X Y Z f g h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ f (maps [W] X)) -> derivable Σ (j_tm Γ g (maps [X] Y)) ->
  derivable Σ (j_tm Γ h (maps [Y] Z)) ->
  derivable Σ (j_tm Γ (gap_inverse_assoc W X Y Z f g h)
    (eqT (maps [W] Z) (comp3 W X Y Z f g h) (thenm W X Z f (thenm X Y Z g h)))).
Proof.
  intros checked W_typed X_typed Y_typed Z_typed f_typed g_typed h_typed.
  pose proof (inverse_assoc_template Σ) as template. cbn zeta in template.
  assert (args : derivable Σ (j_sub Γ [h; g; f; Z; Y; X; W] inverse_assoc_context)).
  { apply substitution_iff. split; [exact (term_context Σ _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.

Local Lemma gap_product_generators Σ Γ G :
  definitions_ok Σ -> derivable Σ (j_tm Γ G star) ->
  let P := times_sg G N_ in let GN := gen P 0 in
  derivable Σ (j_tm Γ GN star) /\ derivable Σ (j_tm Γ (gen P 1) (maps [GN] G)) /\
  derivable Σ (j_tm Γ (gen P 2) (maps [GN] N_)).
Proof.
  intros checked G_typed. cbn zeta. unfold times_sg.
  pose proof (term_context Σ Γ G star G_typed) as formed.
  pose proof (N_typed Σ Γ checked formed) as N_formation.
  pose proof (comma_ob_sg_swap false 1 G N_ top (bang G) (bang N_)) as orientation.
  change (comma_ob_sg true 1 N_ G top (bang N_) (bang G) =
    comma_ob_sg false 1 G N_ top (bang G) (bang N_)) in orientation.
  rewrite orientation.
  destruct (comma_generators_typed Σ Γ 1 G N_ top (bang G) (bang N_) checked (le_n 1)
    G_typed N_formation (top_typed Σ Γ formed) (bang_typed Σ Γ G G_typed) (bang_typed Σ Γ N_ N_formation))
    as (GN_typed & x_typed & j_typed & _).
  exact (conj GN_typed (conj x_typed j_typed)).
Qed.

Theorem gap_map_typed Σ Γ G H g :
  definitions_ok Σ -> derivable Σ (j_tm Γ G star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ g (maps [G] H)) ->
  derivable Σ (j_tm Γ (gap_map G H g) (maps [times G N_] (gen (Lifts_sg G H g) 0))).
Proof.
  intros checked G_typed H_typed g_typed.
  destruct (gap_product_generators Σ Γ G checked G_typed) as (GN_typed & x_typed & j_typed).
  set (P := times_sg G N_) in *.
  set (GN := gen P 0) in *; set (x := gen P 1) in *; set (j := gen P 2) in *.
  destruct (S_over_generators_typed Σ Γ GN j checked GN_typed j_typed) as (SW_typed & _ & q_typed & _).
  set (SW := gen (S_over GN j) 0) in *; set (q := gen (S_over GN j) 2) in *.
  set (y := thenm GN G H x g). set (e := thenm SW GN G q x).
  set (k := gap_inverse_assoc SW GN G H q x g).
  assert (y_typed : derivable Σ (j_tm Γ y (maps [GN] H))).
  { unfold y. now apply ProductProjectionTyping.thenm_typed. }
  assert (e_typed : derivable Σ (j_tm Γ e (maps [SW] G))).
  { unfold e. now apply ProductProjectionTyping.thenm_typed. }
  assert (k_typed : derivable Σ (j_tm Γ k (lifts_comparison_type G H GN g y j e))).
  { exact (gap_inverse_assoc_typed Σ Γ SW GN G H q x g checked SW_typed GN_typed G_typed H_typed q_typed x_typed g_typed). }
  change (derivable Σ (j_tm Γ (lft (Lifts_sg G H g) [k; e; j; y; GN] 0)
    (maps [GN] (gen (Lifts_sg G H g) 0)))).
  apply lifts_carrier_lift_typed; try assumption.
  rewrite lifts_instantiated_context.
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split; [|exact j_typed].
      apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split; [|exact GN_typed].
        apply arguments_empty_iff. exact (term_context Σ Γ G star G_typed).
      * change (derivable Σ (j_tm Γ y (maps [GN] ((wk (length [GN]) H)[! [GN]])))).
        now rewrite SourceSubstitution.subst_args_cancel_wk.
    + rewrite lifts_section_substitution.
      change (derivable Σ (j_tm Γ e (lifts_section_type ((wk (length [j; y; GN]) G)[! [j; y; GN]]) GN j))).
      rewrite SourceSubstitution.subst_args_cancel_wk. exact e_typed.
  - rewrite lifts_comparison_substitution.
    change (derivable Σ (j_tm Γ k
      (lifts_comparison_type ((wk (length [e; j; y; GN]) G)[! [e; j; y; GN]])
        ((wk (length [e; j; y; GN]) H)[! [e; j; y; GN]]) GN
        ((wk (length [e; j; y; GN]) g)[! [e; j; y; GN]]) y j e))).
    now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
