(* Presupposition for occurrences in their own contexts. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Displays Judgments.
From CaTTExp.Facts Require Import ResultTypeFormation.
From CaTTExp.Facts Require Import DisplayBoundaries DisplayInputs DisplayMotiveFields DisplaySignatureFields JudgmentPresentations Presupposition
  SubstitutionJudgment TypedRenaming.

Local Lemma judgment_displays_formed Σ J :
  definitions_ok Σ -> derivable Σ J ->
  Forall (display_derivable Σ) (judgment_displays J).
Proof.
  intros registry typed. destruct J; cbn [judgment_displays]; rewrite ?Forall_cons_iff; try solve [constructor].
  - split; [exact typed|constructor].
  - exact (conj (type_context _ _ _ typed) (conj typed (Forall_nil _))).
  - pose proof (term_presupposition _ _ _ _ registry typed) as [context formed].
    exact (conj context (conj (typed_display _ _ _ _ typed) (conj formed (Forall_nil _)))).
  - exact (conj (arguments_context _ _ _ _ typed) (conj typed (Forall_nil _))).
  - destruct (substitution_contexts _ _ _ _ typed) as [source target].
    exact (conj source (conj typed (conj target (Forall_nil _)))).
  - split; [exact typed|constructor].
Qed.

Theorem display_children_formed Σ x :
  definitions_ok Σ -> display_derivable Σ x ->
  Forall (display_derivable Σ) (display_children Σ x).
Proof.
  intros registry typed.
  destruct x as [[|A Γ]|Γ [|Xs Z|k g A t u]|Γ t|Γ [|t s] [|A D]|Γ s D|Γ E|Γ P partial|Γ P C D];
    cbn [display_derivable display_children] in *; try solve [constructor].
  - constructor; [exact (context_suffix Σ [A] Γ typed)|].
    constructor; [exact (TypedRenaming.context_head _ _ _ typed)|constructor].
  - exact (map_displays _ _ _ _ typed).
  - exact (cell_displays _ _ _ _ _ _ _ typed).
  - destruct typed as [A typed]. exact (term_displays_formed _ _ _ _ typed).
  - apply arguments_ext_iff in typed as [tail head].
    constructor; [exact (typed_display _ _ _ _ head)|].
    constructor; [exact (Logic.proj2 (term_presupposition _ _ _ _ registry head))|].
    now repeat constructor.
  - apply substitution_iff in typed as [context arguments]. now repeat constructor.
  - destruct typed as (T & δ & typed).
    apply Forall_app. split; [exact (telescope_displays_formed _ _ _ _ _ typed)|].
    pose proof (telescope_formation _ _ _ _ _ registry typed) as [context point].
    apply telescope_contracts_iff in typed as (K & row & -> & -> & _).
    rewrite row. now repeat constructor.
  - apply Forall_app. split; [|exact (signature_literal_children_formed _ _ _ _ registry typed)].
    apply Forall_flat_map. destruct typed as [_ checked].
    eapply Forall_impl; [|exact checked].
    intros J derived. exact (judgment_displays_formed Σ J registry derived).
  - apply Forall_app. split; [|exact (natural_data_displays_formed _ _ _ _ _ registry typed)].
    inversion typed as [J ps row premises]; subst. inversion row; subst.
    apply Forall_flat_map. eapply Forall_impl; [|exact premises].
    intros J derived. exact (judgment_displays_formed Σ J registry derived).
Qed.

Theorem displayed_part_formed Σ x y :
  definitions_ok Σ -> display_derivable Σ x -> displayed_part Σ x y -> display_derivable Σ y.
Proof.
  intros registry typed parts. revert typed.
  induction parts as [x|x z y child suffix IH]; intro typed; [exact typed|].
  apply IH. pose proof (display_children_formed _ _ registry typed) as checked.
  exact (Logic.proj1 (Forall_forall _ _) checked _ child).
Qed.

Theorem judgment_part_formed Σ J x y :
  definitions_ok Σ -> derivable Σ J ->
  In x (judgment_displays J) -> displayed_part Σ x y -> display_derivable Σ y.
Proof.
  intros registry derived shown path.
  apply (displayed_part_formed Σ x y registry); [|exact path].
  exact (Logic.proj1 (Forall_forall _ _) (judgment_displays_formed Σ J registry derived) _ shown).
Qed.
