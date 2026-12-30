(* Literal value and family fields are typed in their ambient context. *)
From CaTTExp.Kernel Require Import Displays Judgments.
From CaTTExp.Facts Require Import DisplayValueParameters LastCommaCovariance
  ResultTypeFormation SignatureProjectionTyping SignatureScope StructuredValueProjectionTyping.

Local Lemma checked_family_parts Σ Γ N v s G :
  definitions_ok Σ -> length G = fib_size ->
  Forall (derivable Σ) (families_ok Γ [Fibration N v s G]) ->
  derivable Σ (j_tm Γ N star) /\ Forall (display_derivable Σ) (map (show_tm Γ) G).
Proof.
  intros registry width checked.
  unfold families_ok in checked. cbn [flat_map data variance its_side base] in checked.
  rewrite app_nil_r, Forall_map, Forall_forall in checked.
  assert (part : forall j, j < fib_size ->
    derivable Σ (j_tm Γ (part_of G j) (fib_ty_at v s N G j))).
  { intros j within. apply checked, in_seq. lia. }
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
