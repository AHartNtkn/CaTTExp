(* Recover the raw heads of a value from its total and fibration premises. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  RuleHeadBounds SignatureScope TypeHeadReflection.

Local Lemma entry_head_bound_skip n prefix es :
  list_head_bound entry_head_bound es <= n ->
  list_head_bound entry_head_bound (skipn prefix es) <= n.
Proof.
  intro bounded.
  rewrite <- (firstn_skipn prefix es) in bounded.
  rewrite list_head_bound_app, Nat.max_lub_iff in bounded. exact (Logic.proj2 bounded).
Qed.

Local Lemma core_parameter_head_bound n Z :
  term_head_bound (core Z) <= n -> term_head_bound Z <= n.
Proof.
  intro bounded.
  change (list_head_bound entry_head_bound (entries (core_sg Z)) <= n) in bounded.
  pose proof (entry_head_bound_skip n 4 _ bounded) as source.
  change (Nat.max (type_head_bound (maps [var 0] (wk 1 Z))) 0 <= n) in source.
  apply Nat.max_lub_iff in source as [source _]. apply bounded_maps in source as [_ Z_bound].
  exact (Logic.proj1 (rename_term_head_bound Z (Nat.add 1) n) Z_bound).
Qed.

Local Lemma structure_parameter_head_bound n Z P :
  over_core Z (entries P) -> signature_head_bound P <= n ->
  term_head_bound Z <= n /\ term_head_bound (val_source (structure Z P)) <= n.
Proof.
  destruct P as [d es]. cbn [entries]. unfold over_core.
  destruct (rev es) as [|e [|f rest]] eqn:ends; intros shape bounded; try contradiction.
  all: destruct e; try contradiction.
  assert (reversed : Forall (fun e => entry_head_bound e <= n) (rev es)).
  { apply Forall_rev, list_head_bound_iff. exact bounded. }
  rewrite ends in reversed.
  pose proof (Forall_inv (Forall_inv_tail reversed)) as head.
  cbn [val_source entries]. rewrite ends. cbn [nth_error].
  assert (projected : term_head_bound (wk 1 (core Z)) <= n).
  { destruct f; try contradiction.
    - change (term_head_bound B <= n) in head. now rewrite shape in head.
    - change (type_head_bound A <= n) in head. rewrite shape in head.
      exact (Logic.proj2 (Logic.proj1 (bounded_maps n [var 0] (wk 1 (core Z))) head)). }
  replace (match f with field (maps _ B) _ | proj B => unwk 1 B | _ => Z end)
    with (unwk 1 (wk 1 (core Z))) by (destruct f; try contradiction; now rewrite shape).
  split.
  - exact (core_parameter_head_bound n Z
      (Logic.proj1 (rename_term_head_bound (core Z) (Nat.add 1) n) projected)).
  - unfold unwk. now apply rename_term_head_bound.
Qed.

Local Lemma pull_parameters_head_bound n E S_ N p t :
  term_head_bound (pull E S_ N p t) <= n ->
  term_head_bound E <= n /\ term_head_bound S_ <= n /\ term_head_bound N <= n /\ term_head_bound t <= n.
Proof.
  intro total.
  change (Nat.max
    (type_head_bound (eqT (maps [var 2] (wk 3 N))
      (thenm (var 2) (wk 3 E) (wk 3 N) (var 1) (wk 3 p))
      (thenm (var 2) (wk 3 S_) (wk 3 N) (var 0) (wk 3 t))))
    (Nat.max (type_head_bound (maps [var 1] (wk 2 S_))) (Nat.max (type_head_bound (maps [var 0] (wk 1 E))) 0)) <= n) in total.
  rewrite !Nat.max_lub_iff in total. destruct total as (square & projection & to_total & _).
  apply bounded_maps in to_total as [_ to_total].
  apply bounded_maps in projection as [_ projection].
  apply eqT_head_bound_reflect in square as (base & _ & right).
  apply bounded_maps in base as [_ base].
  apply thenm_head_bound_reflect in right.
  split; [exact (Logic.proj1 (rename_term_head_bound E (Nat.add 1) n) to_total)|].
  split; [exact (Logic.proj1 (rename_term_head_bound S_ (Nat.add 2) n) projection)|].
  split; [exact (Logic.proj1 (rename_term_head_bound N (Nat.add 3) n) base)|].
  exact (Logic.proj1 (rename_term_head_bound t (Nat.add 3) n) (Forall_inv right)).
Qed.

Local Lemma fibration_head_bounds n Γ N v s G :
  length G = fib_size ->
  Forall (premise_head_bounds n) (families_ok Γ [Fibration N v s G]) ->
  term_head_bound N <= n /\ family_head_bound (Fam v s G) <= n.
Proof.
  intros size premises.
  unfold families_ok in premises. cbn [flat_map data variance its_side base] in premises.
  rewrite app_nil_r, Forall_map, Forall_forall in premises.
  assert (part :
    forall j, j < fib_size -> term_head_bound (part_of G j) <= n /\ type_head_bound (fib_ty_at v s N G j) <= n).
  { intros j within. apply premises, in_seq. lia. }
  split.
  - destruct (part 1 ltac:(unfold fib_size; lia)) as [_ map_type].
    exact (Logic.proj2 (Logic.proj1 (bounded_maps n _ _ ) map_type)).
  - change (args_head_bound G <= n). apply list_head_bound_iff, Forall_forall.
    intros t member. apply (In_nth G t (var 0)) in member as (i & within & <-).
    pose proof (Logic.proj1 (part (7 - i) ltac:(unfold fib_size in *; lia))) as bounded.
    unfold part_of in bounded. now replace (7 - (7 - i)) with i in bounded by (unfold fib_size in *; lia).
Qed.

Lemma value_shape_head_bound n Γ w :
  value_shape w -> term_head_bound (val_total w) <= n ->
  Forall (premise_head_bounds n) (families_ok Γ (value_families w)) ->
  value_head_bound w <= n /\ term_head_bound (val_source w) <= n.
Proof.
  revert w. fix IH 1. intros [S_ t N F|N F|Z P] shape total premises.
  - change (term_head_bound (pull (fam_total F) S_ N (fam_map F) t) <= n) in total.
    apply pull_parameters_head_bound in total as (E_bound & source & base & arrow).
    split; [|exact source].
    change (Nat.max (args_head_bound [S_; t; N]) (family_head_bound F) <= n).
    apply Nat.max_lub_iff. split.
    + apply list_head_bound_iff. now repeat constructor.
    + destruct F as [v s G|w].
      * exact (Logic.proj2 (fibration_head_bounds n Γ N v s G shape premises)).
      * exact (Logic.proj1 (IH w (Logic.proj1 shape) E_bound premises)).
  - change (Nat.max (term_head_bound N) (family_head_bound F) <= n /\ term_head_bound N <= n).
    destruct F as [v s G|w].
    + destruct (fibration_head_bounds n Γ N v s G shape premises) as [base parts].
      split; [now apply Nat.max_lub_iff|exact base].
    + destruct shape as [shape ->]. destruct (IH w shape total premises) as [bounded source].
      split; [now apply Nat.max_lub_iff|exact source].
  - change (signature_head_bound P <= n) in total.
    destruct (structure_parameter_head_bound n Z P shape total) as [base source].
    split; [|exact source].
    change (Nat.max (term_head_bound Z) (signature_head_bound P) <= n).
    now apply Nat.max_lub_iff.
Qed.

Lemma ordinary_value_head_bound n Γ vis w {bz} :
  star_term vis [] bz w -> term_head_bound (val_total w) <= n ->
  Forall (premise_head_bounds n) (families_ok Γ (value_families w)) -> value_head_bound w <= n.
Proof.
  intros placed total parts.
  exact (Logic.proj1 (value_shape_head_bound n Γ w (star_term_value_shape _ _ _ _ placed) total parts)).
Qed.

Local Lemma displayed_value_head_bound n Γ vis S F :
  motive_value_ok vis S F -> term_head_bound (motive_total S F) <= n ->
  Forall (premise_head_bounds n) (families_ok Γ (value_families (motive_value_term F))) ->
  motive_value_head_bound F <= n.
Proof.
  destruct F as [w|w f]; intros [placed source] total parts.
  - exact (ordinary_value_head_bound n Γ vis w placed total parts).
  - change (term_head_bound (pull (val_total w) S (val_source w) (val_map w) f) <= n) in total.
    apply pull_parameters_head_bound in total as (total & _ & _ & arrow).
    change (Nat.max (value_head_bound w) (term_head_bound f) <= n).
    apply Nat.max_lub_iff. split; [|exact arrow].
    exact (ordinary_value_head_bound n Γ vis w placed total parts).
Qed.

Theorem displayed_natural_head_bounds n : displayed_head_step n.
Proof.
  intros Γ P C D valid.
  destruct valid as
    [vis maps sources target | sources d F G vis g h S fixed left right signs sign_left sign_right ends].
  - exact (fun _ => I).
  - unfold natural_data_ok. cbn [natural_families]. intros bounds.
    apply Forall_app in bounds as [families totals].
    unfold families_ok in families. rewrite flat_map_app in families.
    apply Forall_app in families as [left_parts right_parts].
    apply Forall_app in totals as [source_bounds totals].
    split.
    + apply list_head_bound_iff. rewrite Forall_map in source_bounds.
      eapply Forall_impl; [|exact source_bounds].
      intros t bounded. exact (Logic.proj1 bounded).
    + split.
      * exact (displayed_value_head_bound n Γ vis S F left (Logic.proj1 (Forall_inv totals)) left_parts).
      * exact (displayed_value_head_bound n Γ vis S G right
          (Logic.proj1 (Forall_inv (Forall_inv_tail totals))) right_parts).
Qed.
