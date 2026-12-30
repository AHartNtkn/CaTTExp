(* Thm 6(6). Formation of the fill premise, symbols and applications. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CommaGeneratorsTyping CommaObjectFormation CompleteSubstitution
  ContractionReflexivityTyping CubesFormation EqualityTelescopeFormation FillPremiseSubstitution
  JudgmentPresentations LiftsFormation MerelyImageFormation NaturalNumberFormation
  NullaryProductFormation ObjectArrowTyping PlacesAmbientOrdinaryComma Presupposition
  ProductProjectionTyping RenamingSyntax ResidualFormation RuleResultScope RunSound
  SourceSubstitution SphereOverFormation SubstitutionJudgment SymbolApplicationFormation
  TermFormation TypedRenaming TypedSubstitutionLaws.
Import ListNotations.

(* The instantiated field context and carrier lift of the last Lifts signature. *)

Lemma lifts_instantiated_context G H g :
  sg_ctx (entries (Lifts_sg G H g)) =
  [lifts_comparison_type (wk 4 G) (wk 4 H) (var 3) (wk 4 g) (var 2) (var 1) (var 0);
   lifts_section_type (wk 3 G) (var 2) (var 0);
   maps [var 1] N_; maps [var 0] (wk 1 H); star].
Proof.
  rewrite lifts_template.
  change ([sub_ty (up_sub 4 (at_ [g; H; G])) (lifts_comparison_type (var 6) (var 5) (var 3) (var 4) (var 2) (var 1) (var 0));
    sub_ty (up_sub 3 (at_ [g; H; G])) (lifts_section_type (var 5) (var 2) (var 0));
    maps [var 1] N_; maps [var 0] (wk 1 H); star] =
    [lifts_comparison_type (wk 4 G) (wk 4 H) (var 3) (wk 4 g) (var 2) (var 1) (var 0);
     lifts_section_type (wk 3 G) (var 2) (var 0);
     maps [var 1] N_; maps [var 0] (wk 1 H); star]).
  now rewrite lifts_section_substitution, lifts_comparison_substitution.
Qed.

Theorem lifts_carrier_lift_typed Σ Γ G H g W y j e k :
  definitions_ok Σ -> derivable Σ (j_tm Γ G star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ g (maps [G] H)) ->
  derivable Σ (j_args Γ [k; e; j; y; W] (sg_ctx (entries (Lifts_sg G H g)))) ->
  derivable Σ (j_tm Γ (lft (Lifts_sg G H g) [k; e; j; y; W] 0)
    (maps [W] (gen (Lifts_sg G H g) 0))).
Proof.
  intros checked G_typed H_typed g_typed args.
  pose proof (lifts_signature_formed Σ Γ G H g checked G_typed H_typed g_typed) as signature.
  apply signature_over_iff in signature.
  set (P := Lifts_sg G H g) in *.
  apply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P ++ [j_args Γ [k; e; j; y; W] (sg_ctx (entries P))])).
  - apply r_tm. unfold P. rewrite lifts_template. reflexivity.
  - change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++
      [j_args Γ [k; e; j; y; W] (sg_ctx (entries P))])).
    apply Forall_app. split; [exact signature|now constructor].
Qed.

(* The map classifying the constant sphere at a point of G. *)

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

(* The source, target and projection in the premise of fill. *)

Section Formation.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Theorem fill_premise_formed Γ X Y a :
  holds (j_tm Γ X star) -> holds (j_tm Γ Y star) -> holds (j_tm Γ a (maps [X] Y)) ->
  holds (j_tm Γ (fill_source X Y a) star) /\
  holds (j_tm Γ (fill_target X Y a) star) /\
  holds (j_tm Γ (fill_inclusion X Y a) (maps [fill_source X Y a] (fill_target X Y a))).
Proof.
  intros X_typed Y_typed a_typed.
  pose proof (Cube_typed Σ Γ X registry X_typed) as source.
  pose proof (Cube_typed Σ Γ Y registry Y_typed) as target.
  pose proof (Cube_map_typed Σ Γ X Y a registry X_typed Y_typed a_typed) as map_typed.
  assert (numbers : holds (j_tm Γ N_ star)).
  { apply (N_typed Σ Γ registry). exact (Presupposition.term_context Σ Γ X star X_typed). }
  pose proof (lifts_object_typed Σ Γ _ _ _ registry source target map_typed) as lifted.
  pose proof (gap_map_typed Σ Γ _ _ _ registry source target map_typed) as gap.
  pose proof (times_typed Σ Γ _ _ registry source numbers) as inputs.
  split; [exact (im_object_typed Σ Γ _ _ _ registry inputs lifted gap)|].
  split; [exact lifted|exact (im_projection_typed Σ Γ _ _ _ registry inputs lifted gap)].
Qed.
End Formation.

(* Thm 6(6). Formation of the fill symbols and of their applications. *)

Local Abbreviation v := var.

Local Definition fill_parameters := [maps [v 1] (v 0);star;star].
Local Definition fill_parameters_with_object := fill_inverse_object (v 2) (v 1) (v 0) :: fill_parameters.
Local Definition fill_arity :=
  fill_inverse_comparison (v 3) (v 2) (v 1) (v 0) :: fill_parameters_with_object.

Local Lemma fill_symbol_arities_agree : fst (kernel_symbol 6) = fst (kernel_symbol 7).
Proof. reflexivity. Qed.

Section Formation.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Lemma fill_arity_shape : fst (kernel_symbol 6) = fill_arity.
Proof.
  change ([lower_ty 4 (fill_inverse_comparison (v 0) (v 1) (v 2) (v 3));
    lower_ty 3 (fill_inverse_object (v 0) (v 1) (v 2));maps [v 1] (v 0);star;star] = fill_arity).
  unfold lower_ty. rewrite !ren_ty_as_sub.
  now rewrite fill_inverse_comparison_substitution, fill_inverse_object_substitution.
Qed.

Local Lemma fill_two_objects : holds (j_ctx [star;star]).
Proof.
  do 2 (apply reflexivity_context_extend; eapply derive; [apply r_star|constructor; [|constructor]]).
  eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma fill_parameters_formed : holds (j_ctx fill_parameters).
Proof.
  apply reflexivity_context_extend, maps_formation_iff.
  split; [exact fill_two_objects|]. split.
  - exact (variable_derivable Σ _ 0 star fill_two_objects eq_refl).
  - constructor; [exact (variable_derivable Σ _ 1 star fill_two_objects eq_refl)|constructor].
Qed.

Local Lemma fill_inverse_object_formed : holds (j_ctx fill_parameters_with_object).
Proof.
  pose proof (variable_derivable Σ _ 2 star fill_parameters_formed eq_refl) as X_typed.
  pose proof (variable_derivable Σ _ 1 star fill_parameters_formed eq_refl) as Y_typed.
  pose proof (variable_derivable Σ _ 0 (maps [v 1] (v 0)) fill_parameters_formed eq_refl) as a_typed.
  destruct (fill_premise_formed Σ registry _ _ _ _
    X_typed Y_typed a_typed) as (source & target & _).
  apply reflexivity_context_extend, equality_type_formation_at_last_gap.
  - eapply derive; [apply r_star|now constructor; [exact fill_parameters_formed|constructor]].
  - exact source.
  - exact target.
Qed.

Theorem fill_arity_formed : holds (j_ctx (fst (kernel_symbol 6))).
Proof.
  rewrite fill_arity_shape.
  pose proof (variable_derivable Σ _ 3 star fill_inverse_object_formed eq_refl) as X_typed.
  pose proof (variable_derivable Σ _ 2 star fill_inverse_object_formed eq_refl) as Y_typed.
  pose proof (variable_derivable Σ _ 1 (maps [v 1] (v 0)) fill_inverse_object_formed eq_refl) as a_typed.
  pose proof (variable_derivable Σ _ 0 (fill_inverse_object (v 2) (v 1) (v 0))
    fill_inverse_object_formed eq_refl) as c_typed.
  unfold wk_ty in c_typed. rewrite ren_ty_as_sub, fill_inverse_object_substitution in c_typed.
  destruct (fill_premise_formed Σ registry _ _ _ _
    X_typed Y_typed a_typed) as (source & target & inclusion).
  apply reflexivity_context_extend, equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact fill_inverse_object_formed|].
    split; [exact target|now constructor].
  - exact (object_arrow_typed Σ _ _ _ _ source target c_typed).
  - exact inclusion.
Qed.

Local Lemma fill_symbol_parameters_typed :
  let Γ := fst (kernel_symbol 6) in
  holds (j_tm Γ (v 4) star) /\ holds (j_tm Γ (v 3) star) /\
  holds (j_tm Γ (v 2) (maps [v 4] (v 3))).
Proof.
  cbn zeta. pose proof fill_arity_formed as context.
  rewrite fill_arity_shape in context |- *.
  split; [exact (variable_derivable Σ _ 4 star context eq_refl)|].
  split; [exact (variable_derivable Σ _ 3 star context eq_refl)|].
  exact (variable_derivable Σ _ 2 (maps [v 1] (v 0)) context eq_refl).
Qed.

Local Lemma fill_first_result_shape : snd (kernel_symbol 6) = Inv1 (v 4) (v 3).
Proof. reflexivity. Qed.

Local Lemma fill_second_result_shape :
  snd (kernel_symbol 7) = Inv2 (v 4) (v 3) (v 2) (op 6 (ids 5)).
Proof. reflexivity. Qed.

Local Lemma fill_first_result_formed :
  holds (j_ty (fst (kernel_symbol 6)) (snd (kernel_symbol 6))).
Proof.
  destruct fill_symbol_parameters_typed as (X_typed & Y_typed & _).
  rewrite fill_first_result_shape. apply equality_type_formation_at_last_gap; try assumption.
  eapply derive; [apply r_star|now constructor; [exact fill_arity_formed|constructor]].
Qed.

Theorem fill_first_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 6))) /\ holds (j_ty (fst (kernel_symbol 6)) (snd (kernel_symbol 6))).
Proof. exact (conj fill_arity_formed fill_first_result_formed). Qed.

Local Definition symbol_context := fst (kernel_symbol 6).

Local Lemma fill_inverse_typed : holds (j_tm symbol_context (op 6 (ids 5)) (Inv1 (v 4) (v 3))).
Proof.
  pose proof (typed_substitution_identity Σ registry _ fill_arity_formed) as identity.
  change (holds (j_sub symbol_context (ids 5) symbol_context)) in identity.
  pose proof (typed_ty_identity Σ registry _ _ fill_first_result_formed) as instance.
  change ((snd (kernel_symbol 6))[^ ids 5] = snd (kernel_symbol 6)) in instance.
  assert (application : holds (j_tm symbol_context (op 6 (ids 5)) ((snd (kernel_symbol 6))[^ ids 5]))).
  { apply (derive Σ _ [j_sub symbol_context (ids 5) symbol_context]).
    - apply r_tm. cbn [rule_tm]. rewrite symbol_check_equation. reflexivity.
    - now constructor. }
  now rewrite instance, fill_first_result_shape in application.
Qed.

Theorem fill_second_symbol_formation :
  holds (j_ctx (fst (kernel_symbol 7))) /\ holds (j_ty (fst (kernel_symbol 7)) (snd (kernel_symbol 7))).
Proof.
  rewrite <- fill_symbol_arities_agree. split; [exact fill_arity_formed|].
  destruct fill_symbol_parameters_typed as (X_typed & Y_typed & a_typed).
  rewrite fill_second_result_shape.
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact fill_arity_formed|].
    split; [exact Y_typed|now constructor].
  - exact (object_arrow_typed Σ _ _ _ _ X_typed Y_typed fill_inverse_typed).
  - exact a_typed.
Qed.

Theorem fill_symbols_formation h :
  6 <= h < 8 -> holds (j_ctx (fst (kernel_symbol h))) /\
  holds (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))).
Proof.
  intros range. assert (which : h = 6 \/ h = 7) by lia.
  destruct which as [-> | ->]; [exact fill_first_symbol_formation|exact fill_second_symbol_formation].
Qed.

Theorem fill_rule_formation Γ h s A ps :
  6 <= h < 8 -> rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall holds ps -> holds (j_ty Γ A).
Proof.
  intros range row premises.
  apply (kernel_symbol_rule_formation_from_type Σ Γ h s A ps registry); try assumption.
  - unfold symbol_count. lia.
  - exact (Logic.proj2 (fill_symbols_formation h range)).
Qed.
End Formation.
