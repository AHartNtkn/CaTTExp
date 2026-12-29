(* Reduce the lift and contraction beta rows to bounds for morphism builders. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  RuleHeadBounds RuleScope SignatureInputHeadBounds ContractionInputHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds.

Definition identity_morphism_head_bounds :=
  forall n d es σ, bounded_entries n es -> bounded_types n (sg_ctx es) ->
    bounded_terms n σ -> bounded_terms n (one_mor d es σ).

Definition morphism_type_head_bounds :=
  forall n d es i σ τ h ones, i < total mor_size es ->
    bounded_entries n es -> bounded_types n (sg_ctx es) ->
    bounded_terms n σ -> bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones ->
    type_head_bound (mor_ty d es i σ τ h ones) <= n.

Local Lemma bounded_generators n P :
  signature_head_bound P <= n -> bounded_terms n (gens P).
Proof.
  intros signature. unfold gens. apply Forall_map, Forall_forall. intros i _.
  exact (bounded_gen n P i signature).
Qed.

Local Lemma bounded_lifts n P σ i :
  signature_head_bound P <= n -> bounded_terms n σ -> bounded_terms n (lifts P σ i).
Proof.
  intros signature args. unfold lifts. apply Forall_map, Forall_forall. intros j _.
  exact (bounded_lift n P σ j signature args).
Qed.

Local Lemma displayed_signature_context_bound n Γ P :
  Forall (premise_head_bounds n) (sg_ok Γ P) -> bounded_types n (sg_ctx (entries P)).
Proof.
  intro premises. pose proof (Forall_inv premises) as context.
  change (context_head_bound (sg_ctx (entries P) ++ Γ) <= n) in context.
  unfold context_head_bound in context. rewrite list_head_bound_app, Nat.max_lub_iff in context.
  apply list_head_bound_iff. exact (Logic.proj1 context).
Qed.

Lemma lift_rule_head_bounds Σ P s i :
  identity_morphism_head_bounds -> morphism_type_head_bounds ->
  term_rule_head_bounds Σ (lft P s i).
Proof.
  intros identity components Γ A ps row derived bounds.
  cbn [rule_tm] in row. destruct (i <? sg_mor P) eqn:valid; [|discriminate].
  apply Nat.ltb_lt in valid.
  pose proof (side_derivation Σ (s_signature P)) as placed.
  set (n := symbol_count + length Σ).
  assert (inputs :
    signature_head_bound P <= n /\ bounded_types n (sg_ctx (entries P)) /\ bounded_terms n s).
  { destruct (dir_of P); injection row as <- _; apply Forall_inv_tail in bounds;
      change (Forall (premise_head_bounds n) (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])) in bounds;
      apply Forall_app in bounds as [signature args].
    all: split; [apply (first_or_last_signature_head_bound n Γ P); [apply placed; exact (Forall_inv derived)|exact signature]|].
    all: split; [exact (displayed_signature_context_bound n Γ P signature)|].
    all: apply list_head_bound_iff; exact (Logic.proj1 (Forall_inv args)). }
  destruct inputs as (signature & context & args).
  pose proof (bounded_generators n P signature) as generators.
  assert (entries_bound : bounded_entries n (entries P)).
  { destruct P. now apply list_head_bound_iff. }
  split; [exact (bounded_lift n P s i signature args)|].
  pose proof (bounded_lifts n P s i signature args) as lifts_bound.
  destruct (dir_of P); injection row as _ <-.
  - exact (components n First (entries P) i (gens P) s (lifts P s i) _
      valid entries_bound context generators args lifts_bound
      (identity n First (entries P) (gens P) entries_bound context generators)).
  - exact (components n Last (entries P) i s (gens P) (lifts P s i) _
      valid entries_bound context args generators lifts_bound
      (identity n Last (entries P) s entries_bound context args)).
Qed.

Local Lemma contraction_point_from_row (K K' : contraction) :
  Some K = Some K' -> point_ K' = point_ K.
Proof. now intros [= <-]. Qed.

Lemma contraction_point_head_bound n Γ E K :
  identity_morphism_head_bounds ->
  contracts_to Γ E = Some K -> telescope_head_bound E <= n ->
  Forall (premise_head_bounds n) (premises K) ->
  args_head_bound (point_ K) <= n.
Proof.
  intro identity.
  destruct E as [lf g A u|P s|P s|Xs Ys A bs p q r|lf A C Ws t]; cbn [contracts_to].
  - intros [= <-] heads _.
    change (Nat.max (type_head_bound A) (term_head_bound u) <= n) in heads.
    apply Nat.max_lub_iff in heads as [base point].
    apply list_head_bound_iff. constructor; [|now constructor].
    apply bounded_refl; [|exact point].
    destruct (faces (view A)); [apply bounded_set_gap|]; now apply bounded_view.
  - destruct (dir_of P);
      destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|]; try discriminate.
    all: intros [= <-] heads _; change (Nat.max (signature_head_bound P) (args_head_bound s) <= n) in heads;
      apply Nat.max_lub_iff in heads as [signature args];
      apply list_head_bound_iff, (bounded_lifts n P s (sg_mor P) signature), list_head_bound_iff, args.
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|]; [|discriminate].
    intros [= <-] heads display. change (Nat.max (signature_head_bound P) (args_head_bound s) <= n) in heads.
    apply Nat.max_lub_iff in heads as [signature args].
    apply Forall_inv_tail in display.
    change (Forall (premise_head_bounds n) (sg_ok Γ P ++ ps)) in display.
    apply Forall_app in display as [formation _].
    change (args_head_bound (one_mor (dir_of P) (entries P) s ++ s) <= n).
    unfold args_head_bound. rewrite list_head_bound_app, Nat.max_lub_iff.
    split; [|exact args]. apply list_head_bound_iff, identity.
    + destruct P. now apply list_head_bound_iff.
    + exact (displayed_signature_context_bound n Γ P formation).
    + now apply list_head_bound_iff.
  - intros row heads _. rewrite (contraction_point_from_row _ _ row).
    change (args_head_bound (map (arr Xs Ys A bs p q r) [3; 2; 1; 0]) <= n).
    apply list_head_bound_iff. rewrite Forall_map. apply Forall_forall.
    intros j _. exact heads.
  - intros row heads _. rewrite (contraction_point_from_row _ _ row).
    change (args_head_bound (map (res lf A C Ws t) [1; 0]) <= n).
    apply list_head_bound_iff. rewrite Forall_map. apply Forall_forall.
    intros j _. exact heads.
Qed.

Lemma contraction_beta_rule_head_bounds Σ M C p :
  identity_morphism_head_bounds -> term_rule_head_bounds Σ (conb M C p).
Proof.
  intros identity Γ A ps row derived bounds.
  cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:computed; [|discriminate].
  injection row as <- <-.
  apply Forall_app in derived as [derived _]. apply Forall_app in bounds as [display body].
  set (n := symbol_count + length Σ).
  pose proof (contraction_motive_head_bound Σ n Γ M K C _ computed derived display body) as motive.
  pose proof (Logic.proj2 (Forall_inv body)) as motive_type.
  pose proof (Logic.proj1 (Forall_inv (Forall_inv_tail (Forall_inv_tail body)))) as point.
  split.
  - change (Nat.max (motive_head_bound M) (Nat.max (type_head_bound C) (term_head_bound p)) <= n).
    now rewrite !Nat.max_lub_iff.
  - pose proof (contraction_telescope_head_bound Σ n Γ _ K computed derived display) as telescope_bound.
    pose proof (contraction_point_head_bound n Γ _ K identity computed telescope_bound display) as points.
    apply bounded_eqT; [| |exact point].
    + apply substitute_type_head_bound; [|exact motive_type]. intro i. now apply argument_at_head_bound.
    + change (Nat.max (motive_head_bound M)
        (Nat.max (type_head_bound C) (Nat.max (term_head_bound p) (args_head_bound (point_ K)))) <= n).
      now rewrite !Nat.max_lub_iff.
Qed.
