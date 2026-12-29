(* Operation-head bounds tracked by the ordinary typing and displayed-family premises. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal
  NamedHeadBounds Presupposition RuleResultScope UnfoldingSymbolAction.

Definition natural_data_head_bounds n D : Prop :=
  match D with
  | no_families => True
  | displayed_families sources _ F G =>
      args_head_bound sources <= n /\ motive_value_head_bound F <= n /\ motive_value_head_bound G <= n
  end.

Definition premise_head_bounds n J : Prop :=
  match J with
  | j_ctx Γ => context_head_bound Γ <= n
  | j_ty Γ A => context_head_bound Γ <= n /\ type_head_bound A <= n
  | j_tm _ t A => term_head_bound t <= n /\ type_head_bound A <= n
  | j_args _ s Δ | j_sub _ s Δ => args_head_bound s <= n /\ context_head_bound Δ <= n
  | j_side _ => True
  | j_natural _ _ _ D => natural_data_head_bounds n D
  end.

Lemma structural_rule_head_bounds Σ n J ps :
  rule Σ J ps ->
  (match J with j_tm _ _ _ | j_natural _ _ _ _ => False | _ => True end) ->
  Forall (premise_head_bounds n) ps ->
  premise_head_bounds n J.
Proof.
  intros row structural premises. destruct row; try contradiction.
  - apply Nat.le_0_l.
  - change (Nat.max (type_head_bound A) (context_head_bound Γ) <= n).
    apply Nat.max_lub_iff. destruct (Forall_inv premises) as [ctx ty]. now split.
  - now split; [exact (Forall_inv premises)|apply Nat.le_0_l].
  - split; [exact (Forall_inv premises)|].
    change (Nat.max (args_head_bound Xs) (term_head_bound Z) <= n).
    pose proof (Forall_inv_tail premises) as terms.
    rewrite Forall_map in terms. apply Forall_cons_iff in terms as [out inputs].
    apply Nat.max_lub_iff. split; [|exact (Logic.proj1 out)].
    apply list_head_bound_iff. eapply Forall_impl; [|exact inputs].
    intros t head. exact (Logic.proj1 head).
  - destruct (Forall_inv premises) as [ctx ty]. split; [exact ctx|].
    pose proof (Forall_inv_tail premises) as terms.
    destruct (Forall_inv terms) as [term_t _].
    destruct (Forall_inv (Forall_inv_tail terms)) as [term_u _].
    change (Nat.max (type_head_bound A) (Nat.max (term_head_bound t) (term_head_bound u)) <= n).
    rewrite !Nat.max_lub_iff. tauto.
  - split; apply Nat.le_0_l.
  - destruct (Forall_inv premises) as [args types].
    destruct (Forall_inv (Forall_inv_tail premises)) as [term type].
    change (Nat.max (term_head_bound t) (args_head_bound s) <= n /\
      Nat.max (type_head_bound A) (context_head_bound Δ) <= n).
    rewrite !Nat.max_lub_iff. split; [now split|].
    split; [|exact types].
    exact (substitute_type_head_bound_reflect A (at_ s) n type).
  - exact (Forall_inv (Forall_inv_tail premises)).
  - exact I.
Qed.

Local Lemma lookup_context_head_bound Γ i A n :
  context_head_bound Γ <= n -> nth_error Γ i = Some A -> type_head_bound A <= n.
Proof.
  intro bounded. unfold context_head_bound in bounded. apply list_head_bound_iff in bounded.
  intros lookup. apply nth_error_In in lookup. rewrite Forall_forall in bounded. exact (bounded A lookup).
Qed.

Lemma symbol_index_in_bound Σ i D A :
  symbol Σ i = Some (D, A) -> i < symbol_count + length Σ.
Proof.
  rewrite symbol_check_equation. destruct (i <? symbol_count) eqn:builtin.
  - intros _. apply Nat.ltb_lt in builtin. lia.
  - apply Nat.ltb_ge in builtin.
    destruct (nth_error Σ (i - symbol_count)) as [o|] eqn:entry; [|discriminate].
    intros _. assert (earlier : i - symbol_count < length Σ).
    { apply nth_error_Some. now rewrite entry. }
    lia.
Qed.

Definition term_rule_head_bounds Σ t : Prop :=
  forall Γ A ps, rule_tm Σ Γ t = Some (ps, A) ->
    Forall (derivable Σ) ps ->
    Forall (premise_head_bounds (symbol_count + length Σ)) ps ->
    premise_head_bounds (symbol_count + length Σ) (j_tm Γ t A).

Lemma variable_rule_head_bounds Σ i : term_rule_head_bounds Σ (var i).
Proof.
  intros Γ A ps row _ premises.
  cbn [rule_tm] in row. destruct (nth_error Γ i) as [B|] eqn:lookup; [|discriminate].
  injection row as <- <-.
  split; [apply Nat.le_0_l|]. unfold wk_ty. apply rename_type_head_bound.
  exact (lookup_context_head_bound Γ i B _ (Forall_inv premises) lookup).
Qed.

Lemma coherence_rule_head_bounds Σ D B s : term_rule_head_bounds Σ (coh D B s).
Proof.
  intros Γ A ps [= <- <-] _ premises.
  destruct (Forall_inv premises) as [ctx ty].
  destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))) as [args _].
  split.
  - change (Nat.max (context_head_bound D) (Nat.max (type_head_bound B) (args_head_bound s)) <= symbol_count + length Σ).
    now rewrite !Nat.max_lub_iff.
  - apply substitute_type_head_bound; [|exact ty]. intro i. now apply argument_at_head_bound.
Qed.

Lemma operation_rule_head_bounds Σ i s :
  symbol_interfaces_bounded Σ -> term_rule_head_bounds Σ (op i s).
Proof.
  intros interfaces Γ A ps row _ premises.
  cbn [rule_tm] in row.
  destruct (symbol Σ i) as [[D B]|] eqn:found; [|discriminate].
  injection row as <- <-.
  destruct (Forall_inv premises) as [args _]. split.
  - change (Nat.max (S i) (args_head_bound s) <= symbol_count + length Σ). apply Nat.max_lub_iff.
    split; [exact (symbol_index_in_bound Σ i D B found)|exact args].
  - apply substitute_type_head_bound; [intros j; now apply argument_at_head_bound|].
    pose proof (interfaces i D B found) as bounded.
    now apply Nat.max_lub_iff in bounded as [_ ty].
Qed.

Lemma generator_result_head_bound Σ Γ P i A ps n :
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  Forall (premise_head_bounds n) ps ->
  signature_head_bound P <= n ->
  type_head_bound A <= n.
Proof.
  intros row premises signature.
  cbn [rule_tm] in row. destruct (i <? sg_size P); [|discriminate].
  injection row as <- <-.
  pose proof (Forall_inv (Forall_inv_tail premises)) as context.
  change (context_head_bound (sg_ctx (entries P) ++ Γ) <= n) in context.
  unfold context_head_bound in context. rewrite list_head_bound_app in context.
  apply Nat.max_lub_iff in context as [entry_types _].
  apply substitute_type_head_bound.
  - intro j. apply argument_at_head_bound, list_head_bound_iff.
    apply Forall_map, Forall_forall. intros index _. exact signature.
  - apply list_head_bound_iff in entry_types.
    change (type_head_bound (nth (sg_size P - 1 - i) (sg_ctx (entries P)) star) <= n).
    rewrite Forall_forall in entry_types.
    destruct (Nat.lt_ge_cases (sg_size P - 1 - i) (length (sg_ctx (entries P)))) as [inside|outside].
    + apply entry_types. now apply nth_In.
    + rewrite nth_overflow by lia. apply Nat.le_0_l.
Qed.

Local Lemma term_arguments_head_bound n Γ pairs :
  Forall (premise_head_bounds n) (map (fun p : tm * ty => j_tm Γ (fst p) (snd p)) pairs) ->
  bounded_terms n (map fst pairs).
Proof.
  unfold bounded_terms. rewrite !Forall_map. apply Forall_impl. intros [t A] bounded. exact (Logic.proj1 bounded).
Qed.

Local Lemma inverse_input_heads n B b g x y t s s' l r :
  type_head_bound B <= n -> term_head_bound x <= n -> term_head_bound y <= n ->
  bounded_terms n [t; s; s'; l; r] -> term_head_bound (inv b g B x y t s s' l r) <= n.
Proof.
  intros base left right args.
  change (Nat.max (type_head_bound B) (args_head_bound [x; y; t; s; s'; l; r]) <= n).
  apply Nat.max_lub_iff. split; [exact base|].
  apply list_head_bound_iff. now constructor; [|constructor].
Qed.

Local Lemma bounded_inverse_result n B (b : bool) g x y t s s' l r :
  type_head_bound B <= n -> term_head_bound x <= n -> term_head_bound y <= n ->
  term_head_bound t <= n -> term_head_bound (inv false g B x y t s s' l r) <= n ->
  type_head_bound (match B with
    | star => if b then eqT (maps [x] y) (cong_T star x y (inv false g star x y t s s' l r)) t
              else cell Eq g star x y
    | _ => if b then cell Eq g (cell To g B x y)
        (arrow_of (inverse_hom g B) x y (inv false g B x y t s s' l r)) t else cell Eq g B x y
    end) <= n.
Proof.
  intros base left right t_bound inverse.
  assert (hom : bounded_hom n (inverse_hom g B)).
  { unfold inverse_hom. destruct (faces (view B)); [apply bounded_set_gap|]; now apply bounded_view. }
  destruct B, b.
  all: try solve [apply bounded_cell; auto].
  - apply bounded_eqT; [apply bounded_maps; now split; [constructor|]| |exact t_bound].
    apply bounded_cong_T; auto using Nat.le_0_l.
  - apply bounded_cell. split; [apply bounded_cell; auto|].
    split; [now apply bounded_arrow_in|exact t_bound].
  - apply bounded_cell. split; [apply bounded_cell; auto|].
    split; [now apply bounded_arrow_in|exact t_bound].
Qed.

Lemma inverse_rule_head_bounds Σ b g B x y t s s' l r :
  term_rule_head_bounds Σ (inv b g B x y t s s' l r).
Proof.
  intros Γ A ps row _ premises.
  assert (shape :
    type_head_bound B <= symbol_count + length Σ /\
    term_head_bound x <= symbol_count + length Σ /\
    term_head_bound y <= symbol_count + length Σ /\
    bounded_terms (symbol_count + length Σ) [t; s; s'; l; r]).
  { destruct B; cbn [rule_tm] in row; injection row as <- _.
    - pose proof (Logic.proj2 (Forall_inv premises)) as maps.
      apply bounded_maps in maps as [src dst].
      repeat split; try exact dst; try apply Nat.le_0_l.
      + exact (Forall_inv src).
      + eapply (term_arguments_head_bound _ Γ
          [(t, _); (s, _); (s', _); (l, _); (r, _)]).
        exact (Forall_inv_tail (Forall_inv_tail premises)).
    - pose proof (Logic.proj2 (Forall_inv premises)) as cell.
      apply bounded_cell in cell as (base & src & dst).
      repeat split; try assumption.
      eapply (term_arguments_head_bound _ Γ
          [(t, _); (s, _); (s', _); (l, _); (r, _)]).
      exact (Forall_inv_tail premises).
    - pose proof (Logic.proj2 (Forall_inv premises)) as cell.
      apply bounded_cell in cell as (base & src & dst).
      repeat split; try assumption.
      eapply (term_arguments_head_bound _ Γ
          [(t, _); (s, _); (s', _); (l, _); (r, _)]).
      exact (Forall_inv_tail premises). }
  destruct shape as (base & left & right & arguments).
  pose proof (Forall_inv arguments) as t_bound.
  split.
  - now apply inverse_input_heads.
  - assert (result : type_head_bound
      (match B with
      | star => if b then eqT (maps [x] y) (cong_T star x y (inv false g star x y t s s' l r)) t
                else cell Eq g star x y
      | _ => if b then cell Eq g (cell To g B x y)
          (arrow_of (inverse_hom g B) x y (inv false g B x y t s s' l r)) t else cell Eq g B x y
      end) <= symbol_count + length Σ).
    { apply bounded_inverse_result; try assumption. now apply inverse_input_heads. }
    destruct B; cbn [rule_tm] in row; injection row as _ <-; exact result.
Qed.

(* The only extra information retained from a naturality judgment is the
   displayed data that a family contraction stores in its raw syntax. *)
Definition displayed_head_step n :=
  forall Γ P C D, displayed_natural P C D ->
    Forall (premise_head_bounds n) (natural_data_ok Γ D) ->
    natural_data_head_bounds n D.

Theorem derivation_head_bounds_from_rows Σ :
  (forall t, term_rule_head_bounds Σ t) ->
  displayed_head_step (symbol_count + length Σ) ->
  forall J, derivable Σ J -> premise_head_bounds (symbol_count + length Σ) J.
Proof.
  intros terms displayed. apply derivable_induction.
  intros J ps row derived premises.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D];
    try solve [eapply structural_rule_head_bounds; [exact row|exact I|exact premises]].
  - apply term_rule_iff in row. exact (terms t Γ A ps row derived premises).
  - inversion row; subst. eapply displayed; eassumption.
Qed.
