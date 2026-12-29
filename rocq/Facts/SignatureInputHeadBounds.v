(* Recover the operation heads of signature entries from their displayed premises. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  RuleHeadBounds SignatureScope TypeHeadReflection ValueHeadRecovery.

Local Definition bounded_endpoints n bs :=
  Forall (fun '(s, t) => term_head_bound s <= n /\ term_head_bound t <= n) bs.

Local Lemma bounded_endpoints_numeric n bs :
  bounded_endpoints n bs ->
  list_head_bound (fun p : tm * tm => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) bs <= n.
Proof.
  unfold bounded_endpoints. intros endpoints. apply list_head_bound_iff.
  eapply Forall_impl; [|exact endpoints].
  intros [s t] head. now apply Nat.max_lub_iff.
Qed.

Local Lemma first_star_boundary_heads n bs T :
  type_head_bound (fold_left (fun A ab => eqT A (fst ab) (snd ab)) bs T) <= n ->
  type_head_bound T <= n /\ bounded_endpoints n bs.
Proof.
  revert T. induction bs as [|[a b] bs IH]; intros T head.
  - split; [exact head|constructor].
  - apply IH in head as [first rest].
    apply eqT_head_bound_reflect in first as [base ends].
    split; [exact base|now constructor].
Qed.

Local Lemma star_boundary_heads n bs T S_ :
  Nat.even (length bs) = true ->
  type_head_bound (fst (star_boundary_types T S_ bs)) <= n ->
  type_head_bound (snd (star_boundary_types T S_ bs)) <= n ->
  type_head_bound T <= n /\ type_head_bound S_ <= n /\ bounded_endpoints n bs.
Proof.
  revert bs T S_. fix IH 1.
  intros [|[a c] [|[b d] bs]] T S_ even first second.
  - split; [exact first|]. split; [exact second|constructor].
  - discriminate.
  - cbn [star_boundary_types fst snd] in first, second.
    destruct (IH bs _ _ even first second) as [total [over ends]].
    apply eqT_head_bound_reflect in total as (total & a_bound & b_bound).
    apply eq_snd_over_heads in over as (over & c_bound & d_bound).
    split; [exact total|]. split; [exact over|]. repeat constructor; tauto.
Qed.

Local Lemma first_star_heads n F G bs :
  type_head_bound (star_first_type F G bs) <= n ->
  term_head_bound (val_total F) <= n /\ term_head_bound (val_total G) <= n /\ bounded_endpoints n bs.
Proof.
  unfold star_first_type, star_ends. destruct (star_sign F G); intro bound;
    apply first_star_boundary_heads in bound as [maps ends];
    apply bounded_maps in maps as [ins out].
  - exact (conj (Forall_inv ins) (conj out ends)).
  - exact (conj out (conj (Forall_inv ins) ends)).
Qed.

Local Lemma full_star_heads n F G bs :
  Nat.even (length bs) = true ->
  type_head_bound (fst (star_types F G bs)) <= n ->
  type_head_bound (snd (star_types F G bs)) <= n ->
  term_head_bound (val_total F) <= n /\ term_head_bound (val_total G) <= n /\ bounded_endpoints n bs.
Proof.
  unfold star_types, star_ends. destruct (star_sign F G); intros even first second;
    destruct (star_boundary_heads n bs _ _ even first second) as [maps [_ ends]];
    apply bounded_maps in maps as [ins out].
  - exact (conj (Forall_inv ins) (conj out ends)).
  - exact (conj out (conj (Forall_inv ins) ends)).
Qed.

Local Lemma inverse_data_heads n Γ es w c i r :
  length i = 0 \/ length i = 2 ->
  Forall (premise_head_bounds n) (inverse_ok Γ es (over_cell w c i r)) ->
  args_head_bound i <= n.
Proof.
  destruct i as [|b [|a [|extra rest]]]; try (cbn [length]; lia).
  - intros. apply Nat.le_0_l.
  - cbn [inverse_ok]. destruct (value_map es w c) as [[P Q] h].
    intros _ premises. apply list_head_bound_iff.
    constructor; [exact (Logic.proj1 (Forall_inv (Forall_inv_tail premises)))|].
    constructor; [exact (Logic.proj1 (Forall_inv premises))|constructor].
Qed.

Local Lemma entry_parts_head_bound n m Γ es e {bz} :
  entry_ok m [] [] bz es e ->
  (forall j, j < entry_size e -> type_head_bound (part_ty es e j) <= n) ->
  Forall (premise_head_bounds n) (families_ok Γ (entry_families e)) ->
  Forall (premise_head_bounds n) (inverse_ok Γ es e) ->
  entry_head_bound e <= n.
Proof.
  intros shape parts families inverse.
  assert (first : type_head_bound (part_ty es e 0) <= n).
  { apply (parts 0). destruct e; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia. }
  destruct e as [|B|v s|A records|w|w r|w c i r|k F G r bs|w r|w r|F G r bs];
    cbn [entry_head_bound]; try exact (Nat.le_0_l n).
  - change (type_head_bound (maps [var 0] B) <= n) in first.
    exact (Logic.proj2 (Logic.proj1 (bounded_maps n _ _) first)).
  - exact first.
  - inversion shape; subst. cbn [part_ty declared] in first.
    pose proof (projection_shift A r es0 ltac:(assumption)) as projection.
    destruct (proj_of (field A r :: es0) (target_of (wk_ty 1 A))) as [[p C]|] eqn:found; try contradiction.
    exact (Logic.proj2 (Logic.proj2 (eqT_head_bound_reflect _ _ _ _ first))).
  - inversion shape; subst. cbn [part_ty] in first.
    destruct (declared es) as [[A records] o]. rewrite wk_value_zero in first.
    apply bounded_maps in first as [sources _].
    eapply ordinary_value_head_bound; [eassumption|exact (Forall_inv sources)|exact families].
  - inversion shape; subst.
    pose proof (parts 1 ltac:(cbn [entry_size]; lia)) as second.
    change (type_head_bound (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w) <= n) in first.
    change (type_head_bound
      (eq_snd_over (cell_transport es) (Pair (pT (cell_transport es)) (pS (cell_transport es)) w c)) <= n) in second.
    pose proof (Logic.proj2 (Logic.proj2 (eqT_head_bound_reflect _ _ _ _ first))) as w_bound.
    assert (c_bound : term_head_bound c <= n).
    { unfold eq_snd_over, eq_snd, wk_pair in second. cbn [pT pS fst_ snd_] in second.
      exact (Logic.proj1 (rename_term_head_bound c (Nat.add 1) n)
        (Logic.proj2 (Logic.proj2 (eqT_head_bound_reflect _ _ _ _ second)))). }
    assert (i_bound : args_head_bound i <= n).
    { apply (inverse_data_heads n Γ es w c i r); [|exact inverse]. destruct k, A; auto. }
    change (Nat.max (term_head_bound w) (Nat.max (term_head_bound c) (args_head_bound i)) <= n).
    now rewrite !Nat.max_lub_iff.
  - inversion shape; subst.
    assert (width : 1 < entry_size (star_cell k F G r bs))
      by (destruct k, bs; cbn [entry_size]; lia).
    pose proof (parts 1 width) as second.
    assert (even : Nat.even (length bs) = true).
    { destruct bs; [reflexivity|]. apply Nat.even_spec.
      match goal with consistent : _ -> k = Eq /\ Nat.Even _ |- _ =>
        exact (Logic.proj2 (consistent ltac:(discriminate)))
      end. }
    cbn [part_ty] in first, second.
    destruct (star_types F G bs) as [T S_] eqn:types.
    destruct (star_ends F G) as [a b] eqn:ends.
    assert (total : type_head_bound (fst (star_types F G bs)) <= n) by now rewrite types.
    assert (over : type_head_bound (snd (star_types F G bs)) <= n) by now rewrite types.
    destruct (full_star_heads n F G bs even total over) as (F_total & G_total & faces).
    unfold families_ok in families. cbn [entry_families] in families.
    rewrite flat_map_app in families. apply Forall_app in families as [F_parts G_parts].
    rewrite !Nat.max_lub_iff. split; [eapply ordinary_value_head_bound; eassumption|].
    split; [eapply ordinary_value_head_bound; eassumption|now apply bounded_endpoints_numeric].
  - inversion shape; subst. cbn [part_ty] in first.
    destruct (declared es) as [[A records] o]. rewrite wk_value_zero in first.
    apply bounded_maps in first as [sources _].
    eapply ordinary_value_head_bound; [eassumption|exact (Forall_inv sources)|exact families].
  - change (type_head_bound (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w) <= n) in first.
    exact (Logic.proj2 (Logic.proj2 (eqT_head_bound_reflect _ _ _ _ first))).
  - inversion shape; subst. change (type_head_bound (star_first_type F G bs) <= n) in first.
    destruct (first_star_heads n F G bs first) as (F_total & G_total & faces).
    unfold families_ok in families. cbn [entry_families] in families.
    rewrite flat_map_app in families. apply Forall_app in families as [F_parts G_parts].
    rewrite !Nat.max_lub_iff. split; [eapply ordinary_value_head_bound; eassumption|].
    split; [eapply ordinary_value_head_bound; eassumption|now apply bounded_endpoints_numeric].
Qed.

Local Lemma signature_entries_head_bound n m Γ es {bz} :
  all_entries m [] [] bz es ->
  context_head_bound (sg_ctx es ++ Γ) <= n ->
  Forall (premise_head_bounds n) (entry_premises Γ es) ->
  list_head_bound entry_head_bound es <= n.
Proof.
  induction es as [|e es IH]; [intros; apply Nat.le_0_l|].
  intros placed context extra.
  inversion placed as [|? ? ? ? ? ? tail head]; subst.
  change (list_head_bound type_head_bound
    ((map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es) ++ Γ) <= n) in context.
  rewrite <- app_assoc, list_head_bound_app, Nat.max_lub_iff in context.
  destruct context as [types context].
  apply list_head_bound_iff, Forall_map in types. rewrite Forall_forall in types.
  cbn [entry_premises] in extra.
  apply Forall_app in extra as [families extra].
  apply Forall_app in extra as [inverse extra].
  change (Nat.max (entry_head_bound e) (list_head_bound entry_head_bound es) <= n).
  apply Nat.max_lub_iff. split.
  - eapply entry_parts_head_bound; [exact head| |exact families|exact inverse].
    intros j valid. apply types, (Logic.proj1 (in_rev _ _)), in_seq. lia.
  - now apply IH.
Qed.

Lemma any_signature_head_bound n Γ P :
  any_signature P -> Forall (premise_head_bounds n) (sg_ok Γ P) -> signature_head_bound P <= n.
Proof.
  destruct P as [d es]. intros placed premises.
  destruct (any_signature_entries _ placed) as [bz ok].
  apply (signature_entries_head_bound n AnySignature Γ es ok).
  - exact (Forall_inv premises).
  - exact (Forall_inv_tail premises).
Qed.

Lemma first_or_last_signature_head_bound n Γ P :
  first_or_last P -> Forall (premise_head_bounds n) (sg_ok Γ P) -> signature_head_bound P <= n.
Proof.
  destruct P as [d es]. intros placed premises.
  destruct (first_or_last_entries _ placed) as [bz ok].
  eapply signature_entries_head_bound; [exact ok|exact (Forall_inv premises)|exact (Forall_inv_tail premises)].
Qed.
