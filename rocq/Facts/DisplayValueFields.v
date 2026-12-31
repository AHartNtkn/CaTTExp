(* Recover literal fields and ambient parameters of displayed values and motives. *)
From CaTTExp.Kernel Require Import Displays Judgments.
From CaTTExp.Facts Require Import FibrationPremiseTyping LastCommaCovariance Presupposition
  ResultTypeFormation SignatureProjectionTyping SignatureScope StructuredValueProjectionTyping
  SubstitutionJudgment TypedRenaming WeakeningReflection.

Local Lemma thenm_right_argument_typed Σ Γ X Y Z p q A :
  derivable Σ (j_tm Γ (thenm X Y Z p q) A) ->
  derivable Σ (j_tm Γ q (maps [Y] Z)).
Proof.
  intro typed.
  change (derivable Σ (j_tm Γ
    (coh [maps [var 3] (var 2); maps [var 0] (var 2); star; star; star]
      (maps [var 2] (var 3)) [q; p; X; Z; Y]) A)) in typed.
  apply SignatureProjectionTyping.typed_coherence_arguments in typed.
  apply arguments_ext_iff in typed as [_ right].
  exact right.
Qed.

Local Lemma literal_map_target Σ Γ Xs Z :
  derivable Σ (j_ty Γ (maps Xs Z)) -> derivable Σ (j_tm Γ Z star).
Proof.
  intro typed.
  exact (Forall_inv (displayed_map_objects_typed Σ Γ (maps Xs Z) I typed)).
Qed.

Lemma pull_parameters_readback Σ Γ E S N p q :
  definitions_ok Σ -> derivable Σ (j_tm Γ (pull E S N p q) star) ->
  derivable Σ (j_tm Γ E star) /\ derivable Σ (j_tm Γ S star) /\
  derivable Σ (j_tm Γ N star) /\ derivable Σ (j_tm Γ q (maps [S] N)).
Proof.
  intros registry typed.
  destruct (generated_object_signature_premises _ _ _ _ _ typed) as [_ rows].
  pose proof (Forall_inv rows) as formed.
  set (E1 := maps [var 0] (wk 1 E)).
  set (S2 := maps [var 1] (wk 2 S)).
  set (base := maps [var 2] (wk 3 N)).
  set (left := thenm (var 2) (wk 3 E) (wk 3 N) (var 1) (wk 3 p)).
  set (right := thenm (var 2) (wk 3 S) (wk 3 N) (var 0) (wk 3 q)).
  change (derivable Σ (j_ctx (eqT base left right :: S2 :: E1 :: star :: Γ))) in formed.
  pose proof (context_suffix Σ [eqT base left right] _ formed) as source_context.
  pose proof (context_suffix Σ [S2] _ source_context) as total_context.
  pose proof (TypedRenaming.context_head _ _ _ formed) as square.
  pose proof (typed_comparison_endpoints _ _ _ _ _ square) as [_ right_typed].
  assert (based : derivable Σ (j_ty (S2 :: E1 :: star :: Γ) base)).
  {
    change (derivable Σ (j_ty (S2 :: E1 :: star :: Γ) (cell Eq 1 base left right))) in square.
    inversion square as [J ps row premises]; subst. inversion row; subst.
    exact (Forall_inv premises).
  }
  split.
  - apply (strengthen_weakened_term Σ [star] Γ E star registry).
    exact (literal_map_target _ _ _ _ (TypedRenaming.context_head _ _ _ total_context)).
  - split.
    + apply (strengthen_weakened_term Σ [E1; star] Γ S star registry).
      exact (literal_map_target _ _ _ _ (TypedRenaming.context_head _ _ _ source_context)).
    + split.
      * apply (strengthen_weakened_term Σ [S2; E1; star] Γ N star registry).
        exact (literal_map_target _ _ _ _ based).
      * apply (strengthen_weakened_term Σ [S2; E1; star] Γ q (maps [S] N) registry).
        exact (thenm_right_argument_typed _ _ _ _ _ _ _ _ right_typed).
Qed.

Lemma core_parameter_readback Σ Γ Z :
  definitions_ok Σ -> derivable Σ (j_tm Γ (core Z) star) ->
  derivable Σ (j_tm Γ Z star).
Proof.
  intros registry typed.
  destruct (generated_object_signature_premises _ _ _ _ _ typed) as [_ rows].
  pose proof (Forall_inv rows) as formed.
  remember (sg_ctx (entries (core_sg Z))) as C eqn:shown in formed.
  pose proof (context_suffix Σ (firstn 4 C) (skipn 4 C ++ Γ)) as suffix.
  rewrite app_assoc, firstn_skipn in suffix.
  specialize (suffix formed).
  subst C.
  change (derivable Σ (j_ctx (maps [var 0] (wk 1 Z) :: star :: Γ))) in suffix.
  apply (strengthen_weakened_term Σ [star] Γ Z star registry).
  exact (literal_map_target _ _ _ _ (TypedRenaming.context_head _ _ _ suffix)).
Qed.

(* Literal value and family fields are typed in their ambient context. *)
Local Lemma checked_family_parts Σ Γ N v s G :
  definitions_ok Σ -> length G = fib_size ->
  Forall (derivable Σ) (families_ok Γ [Fibration N v s G]) ->
  derivable Σ (j_tm Γ N star) /\ Forall (display_derivable Σ) (map (show_tm Γ) G).
Proof.
  intros registry width checked.
  pose proof (fun j => fibration_part_typed Σ Γ N v s G j checked) as part.
  split.
  - pose proof (part 1 ltac:(unfold fib_size; lia)) as projection.
    change (derivable Σ (j_tm Γ (part_of G 1) (maps [part_of G 0] N))) in projection.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection)) as formed.
    exact (Forall_inv (displayed_map_objects_typed Σ Γ (maps [part_of G 0] N) I formed)).
  - apply Forall_map, Forall_forall. intros t member.
    apply (In_nth G t (var 0)) in member as (j & within & <-).
    assert (bound : 7 - j < fib_size) by (unfold fib_size; lia).
    pose proof (part (7 - j) bound) as typed.
    unfold part_of in typed. replace (7 - (7 - j)) with j in typed by (unfold fib_size in *; lia).
    eexists. exact typed.
Qed.

Local Lemma value_display_and_source_formed Σ Γ w :
  definitions_ok Σ -> value_shape w ->
  derivable Σ (j_tm Γ (val_total w) star) ->
  Forall (derivable Σ) (families_ok Γ (value_families w)) ->
  Forall (display_derivable Σ) (value_displays Γ w) /\
  derivable Σ (j_tm Γ (val_source w) star).
Proof.
  intro registry. revert w. fix go 1. intros [S t N F|N F|Z P] shape total checked.
  - change (derivable Σ (j_tm Γ (pull (fam_total F) S N (fam_map F) t) star)) in total.
    destruct (pull_parameters_readback _ _ _ _ _ _ _ registry total) as (E & source & base & map_term).
    split; [|exact source].
    cbn [value_displays].
    constructor; [now exists star|].
    constructor; [now exists (maps [S] N)|].
    constructor; [now exists star|].
    destruct F as [v s G|w].
    + exact (Logic.proj2 (checked_family_parts Σ Γ N v s G registry shape checked)).
    + exact (Logic.proj1 (go w (Logic.proj1 shape) E checked)).
  - destruct F as [v s G|w].
    + destruct (checked_family_parts Σ Γ N v s G registry shape checked) as [base components].
      split; [constructor; [now exists star|exact components]|exact base].
    + destruct shape as [shape ->].
      destruct (go w shape total checked) as [inner base].
      split; [constructor; [now exists star|exact inner]|exact base].
  - change (derivable Σ (j_tm Γ (gen P 0) star)) in total.
    pose proof (Logic.proj1 (structured_value_projection_typed Σ Γ Z P registry shape total)) as source.
    split; [|exact source].
    rewrite structure_source_is_core in source by exact shape.
    cbn [value_displays]. constructor.
    + exists star. now apply (core_parameter_readback _ _ _ registry).
    + constructor; [now apply (generated_object_signature_premises Σ Γ P 0 star)|constructor].
Qed.

Theorem value_displays_formed Σ Γ w :
  definitions_ok Σ -> value_shape w ->
  derivable Σ (j_tm Γ (val_total w) star) ->
  Forall (derivable Σ) (families_ok Γ (value_families w)) ->
  Forall (display_derivable Σ) (value_displays Γ w).
Proof.
  intros registry shape total checked.
  exact (Logic.proj1 (value_display_and_source_formed Σ Γ w registry shape total checked)).
Qed.

Theorem family_displays_formed Σ Γ N F :
  definitions_ok Σ -> family_shape N F ->
  derivable Σ (j_tm Γ (fam_total F) star) ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  Forall (display_derivable Σ) (family_displays Γ F) /\
  derivable Σ (j_tm Γ N star).
Proof.
  intros registry shape total parts.
  destruct (value_display_and_source_formed Σ Γ (itself N F) registry shape total parts)
    as [displays source].
  exact (conj (Forall_inv_tail displays) source).
Qed.

(* A family motive retains its literal sources, families and pullback maps. *)
Local Lemma motive_value_displays_formed Σ Γ vis S F :
  definitions_ok Σ -> motive_value_ok vis S F ->
  derivable Σ (j_tm Γ (motive_total S F) star) ->
  Forall (derivable Σ) (families_ok Γ (value_families (motive_value_term F))) ->
  Forall (display_derivable Σ) (motive_value_displays Γ F).
Proof.
  intros registry [placed _] typed parts.
  destruct F as [w|w f].
  - exact (value_displays_formed Σ Γ w registry
      (star_term_value_shape _ _ _ _ placed) typed parts).
  - destruct (pull_parameters_readback _ _ _ _ _ _ _ registry typed) as (total & _ & _ & map_typed).
    constructor; [now exists (maps [S] (val_source w))|].
    exact (value_displays_formed Σ Γ w registry
      (star_term_value_shape _ _ _ _ placed) total parts).
Qed.

Theorem natural_data_displays_formed Σ Γ P C D :
  definitions_ok Σ -> derivable Σ (j_natural Γ P C D) ->
  Forall (display_derivable Σ) (natural_data_displays Γ D).
Proof.
  intros registry checked. inversion checked as [J ps row premises]; subst.
  inversion row; subst.
  match goal with valid : displayed_natural _ _ _ |- _ =>
    destruct valid as
      [vis maps sources target | sources d F G vis g h S fixed left right signs sign_left sign_right ends]
  end.
  - constructor.
  - cbn [natural_data_ok natural_families] in premises.
    apply Forall_app in premises as [families totals].
    unfold families_ok in families. cbn [natural_families] in families.
    rewrite flat_map_app in families.
    apply Forall_app in families as [left_parts right_parts].
    apply Forall_app in totals as [source_terms totals].
    cbn [natural_data_displays]. apply Forall_app. split.
    + rewrite Forall_map in source_terms |- *.
      eapply Forall_impl; [|exact source_terms]. intros t typed. now exists star.
    + apply Forall_app. split.
      * exact (motive_value_displays_formed Σ Γ vis S F registry left (Forall_inv totals) left_parts).
      * exact (motive_value_displays_formed Σ Γ vis S G registry right
          (Forall_inv (Forall_inv_tail totals)) right_parts).
Qed.
