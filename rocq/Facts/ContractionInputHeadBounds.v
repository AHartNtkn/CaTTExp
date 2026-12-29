(* Bounds on the raw displays recovered from contraction and generator premises. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  RuleHeadBounds RuleScope SignatureInputHeadBounds.

Local Definition endpoint_head_bound (p : tm * tm) :=
  Nat.max (term_head_bound (fst p)) (term_head_bound (snd p)).

Lemma arrow_display_head_bound n Xs Ys Z bs p q r :
  type_head_bound (ty_of (arr_hom Xs Ys Z bs)) <= n ->
  term_head_bound p <= n -> term_head_bound q <= n -> term_head_bound r <= n ->
  telescope_head_bound (eArr Xs Ys Z bs p q r) <= n.
Proof.
  intros type p_bound q_bound r_bound. apply bounded_ty_of in type.
  destruct type as [sources [target faces_bound]].
  change (bounded_terms n (Xs ++ I_ :: Ys)) in sources.
  apply Forall_app in sources as [left right].
  pose proof (Forall_inv_tail right) as right_sources.
  change (term_head_bound Z <= n) in target.
  change (Forall (bounded_face n) (map (fun b => (To, fst b, snd b)) bs)) in faces_bound.
  rewrite Forall_map in faces_bound.
  change (Nat.max (args_head_bound Xs) (Nat.max (args_head_bound Ys)
    (Nat.max (list_head_bound endpoint_head_bound bs) (args_head_bound [Z;p;q;r]))) <= n).
  rewrite !Nat.max_lub_iff. split; [now apply list_head_bound_iff|].
  split; [now apply list_head_bound_iff|]. split.
  - apply list_head_bound_iff. eapply Forall_impl; [|exact faces_bound].
    intros [s t] ends. exact (Logic.proj2 (Nat.max_lub_iff _ _ _) ends).
  - apply list_head_bound_iff.
    constructor; [exact target|]. constructor; [exact p_bound|]. constructor; [exact q_bound|].
    constructor; [exact r_bound|constructor].
Qed.

Lemma residual_display_head_bound n (lf : bool) X Z Ws t :
  type_head_bound (maps (if lf then X :: Ws else Ws ++ [X]) Z) <= n ->
  term_head_bound t <= n -> telescope_head_bound (eRes lf X Z Ws t) <= n.
Proof.
  intros type term. apply bounded_maps in type as [sources target].
  change (Nat.max (args_head_bound Ws) (args_head_bound [X;Z;t]) <= n).
  assert (heads : term_head_bound X <= n /\ bounded_terms n Ws).
  { destruct lf.
    - exact (Logic.proj1 (Forall_cons_iff _ _ _) sources).
    - apply Forall_app in sources as [left right]. exact (conj (Forall_inv right) left). }
  destruct heads as [domain inputs]. apply Nat.max_lub_iff.
  split; [now apply list_head_bound_iff|].
  apply list_head_bound_iff.
  constructor; [exact domain|]. constructor; [exact target|]. constructor; [exact term|constructor].
Qed.

Local Lemma subst_ok_args_head_bound n Γ s Δ ps :
  subst_ok Γ s Δ = Some ps -> Forall (premise_head_bounds n) ps -> args_head_bound s <= n.
Proof.
  revert Δ ps. induction s as [|t s IH]; intros [|A Δ] ps; cbn [subst_ok]; try discriminate.
  - intros. apply Nat.le_0_l.
  - destruct (subst_ok Γ s Δ) as [tail|] eqn:computed; [|discriminate].
    intros [= <-] premises.
    change (Nat.max (term_head_bound t) (args_head_bound s) <= n).
    apply Nat.max_lub_iff. split; [exact (Logic.proj1 (Forall_inv premises))|].
    apply (IH Δ tail computed). exact (Forall_inv_tail premises).
Qed.

Local Lemma contraction_premises_from_row (K K' : contraction) :
  Some K = Some K' -> premises K' = premises K.
Proof. now intros [= <-]. Qed.

Lemma contraction_telescope_head_bound Σ n Γ E K :
  contracts_to Γ E = Some K ->
  Forall (derivable Σ) (premises K) ->
  Forall (premise_head_bounds n) (premises K) ->
  telescope_head_bound E <= n.
Proof.
  destruct E as [lf g A u|P s|P s|Xs Ys A bs p q r|lf A C Ws t];
    cbn [contracts_to].
  - intros [= <-] _ bounds.
    change (Nat.max (type_head_bound A) (term_head_bound u) <= n).
    apply Nat.max_lub_iff.
    exact (conj (Logic.proj2 (Forall_inv bounds)) (Logic.proj1 (Forall_inv (Forall_inv_tail bounds)))).
  - destruct (dir_of P);
      destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args; try discriminate.
    all: intros [= <-] derived bounds;
      pose proof (side_derivation Σ (s_signature P) (Forall_inv derived)) as shape;
      apply Forall_inv_tail in bounds;
      change (Forall (premise_head_bounds n) (sg_ok Γ P ++ ps)) in bounds;
      apply Forall_app in bounds as [signature arguments].
    all: change (Nat.max (signature_head_bound P) (args_head_bound s) <= n);
      apply Nat.max_lub_iff; split;
      [exact (first_or_last_signature_head_bound n Γ P shape signature)
      |exact (subst_ok_args_head_bound n Γ s _ _ args arguments)].
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args; [|discriminate].
    intros [= <-] derived bounds.
    pose proof (side_derivation Σ (s_any P) (Forall_inv derived)) as shape.
    apply Forall_inv_tail in bounds.
    change (Forall (premise_head_bounds n) (sg_ok Γ P ++ ps)) in bounds.
    apply Forall_app in bounds as [signature arguments].
    change (Nat.max (signature_head_bound P) (args_head_bound s) <= n).
    apply Nat.max_lub_iff. split.
    + exact (any_signature_head_bound n Γ P shape signature).
    + exact (subst_ok_args_head_bound n Γ s _ _ args arguments).
  - intros row _ bounds. rewrite (contraction_premises_from_row _ _ row) in bounds.
    cbn [premises] in bounds. apply arrow_display_head_bound.
    + exact (Logic.proj2 (Forall_inv bounds)).
    + exact (Logic.proj1 (Forall_inv (Forall_inv_tail bounds))).
    + exact (Logic.proj1 (Forall_inv (Forall_inv_tail (Forall_inv_tail bounds)))).
    + exact (Logic.proj1 (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail bounds))))).
  - intros [= <-] _ bounds. apply residual_display_head_bound.
    + exact (Logic.proj2 (Forall_inv bounds)).
    + exact (Logic.proj1 (Forall_inv (Forall_inv_tail bounds))).
Qed.

Lemma contraction_motive_head_bound Σ n Γ M K C ps :
  contracts_to Γ (motive_tel M) = Some K ->
  Forall (derivable Σ) (premises K) ->
  Forall (premise_head_bounds n) (premises K) ->
  Forall (premise_head_bounds n) (j_ty (telescope K ++ Γ) C :: motive_condition Γ K M C :: ps) ->
  motive_head_bound M <= n.
Proof.
  intros row derived bounds body.
  pose proof (contraction_telescope_head_bound Σ n Γ _ K row derived bounds) as telescope_bound.
  destruct M as [E|P s sources d F G]; [exact telescope_bound|].
  change (Nat.max (signature_head_bound P) (args_head_bound s) <= n) in telescope_bound.
  apply Nat.max_lub_iff in telescope_bound as [signature arguments].
  destruct (Forall_inv (Forall_inv_tail body)) as (sources_bound & F_bound & G_bound).
  change (Nat.max (signature_head_bound P)
    (Nat.max (args_head_bound s)
      (Nat.max (args_head_bound sources) (Nat.max (motive_value_head_bound F) (motive_value_head_bound G)))) <= n).
  now rewrite !Nat.max_lub_iff.
Qed.

Lemma contraction_rule_head_bounds Σ M C p e :
  term_rule_head_bounds Σ (con M C p e).
Proof.
  intros Γ A ps row derived bounds.
  cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:computed; [|discriminate].
  injection row as <- <-.
  apply Forall_app in derived as [derived _].
  apply Forall_app in bounds as [display body].
  pose proof (contraction_motive_head_bound Σ (symbol_count + length Σ) Γ M K C _ computed derived display body) as motive.
  pose proof (Logic.proj2 (Forall_inv body)) as motive_type.
  pose proof (Forall_inv_tail (Forall_inv_tail body)) as point_arguments.
  pose proof (Logic.proj1 (Forall_inv point_arguments)) as point.
  pose proof (Logic.proj1 (Forall_inv (Forall_inv_tail point_arguments))) as arguments.
  split.
  - change (Nat.max (motive_head_bound M)
      (Nat.max (type_head_bound C) (Nat.max (term_head_bound p) (args_head_bound e))) <= symbol_count + length Σ).
    now rewrite !Nat.max_lub_iff.
  - apply substitute_type_head_bound; [|exact motive_type].
    intro i. now apply argument_at_head_bound.
Qed.

Lemma generator_rule_head_bounds Σ P i :
  term_rule_head_bounds Σ (gen P i).
Proof.
  intros Γ A ps row derived bounds.
  assert (signature : signature_head_bound P <= symbol_count + length Σ).
  { pose proof row as computed.
    cbn [rule_tm] in computed. destruct (i <? sg_size P); [|discriminate].
    injection computed as <- _.
    apply (first_or_last_signature_head_bound _ Γ P).
    - exact (side_derivation Σ (s_signature P) (Forall_inv derived)).
    - exact (Forall_inv_tail bounds). }
  split; [exact signature|].
  exact (generator_result_head_bound Σ Γ P i A ps _ row bounds signature).
Qed.
