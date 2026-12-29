(* Bounds for component assembly, in terms of the recorded source-map builders. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ValueHeadBuilders MorphismAtomHeadBounds MorphismBuilderHeadBounds.

Local Lemma mor_index_entry e j : j < mor_size e -> j < entry_size e.
Proof. destruct e as [|B|v s|A records|w|w r|w c i r|k F G r bs|w r|w r|F G r bs]; try (destruct k, bs); cbn [mor_size entry_size]; unfold fib_size; lia. Qed.

Local Lemma first_index_entry e : 0 < entry_size e.
Proof. destruct e as [|B|v s|A records|w|w r|w c i r|k F G r bs|w r|w r|F G r bs]; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia. Qed.

Local Lemma bounded_signature_tail n e es :
  bounded_types n (sg_ctx (e :: es)) -> bounded_types n (sg_ctx es).
Proof.
  intros types.
  change (bounded_types n (map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es)) in types.
  now apply Forall_app in types as [_ tail].
Qed.

Local Lemma bounded_el_fields n es σ :
  bounded_terms n σ ->
  let '(X,E,p) := el_at es σ in term_head_bound X <= n /\ term_head_bound E <= n /\ term_head_bound p <= n.
Proof.
  intro args. unfold el_at. cbv zeta.
  split; [now apply bounded_nth_term|]. split; now apply bounded_nth_term.
Qed.

Local Lemma bounded_swap_one n E X p :
  bounded_terms n [E; X; p] -> term_head_bound (swap_one E X p) <= n.
Proof.
  intro args. unfold swap_one, mapT, eqm.
  apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - exact args.
Qed.

Local Lemma bounded_one_comp n d es e j σ ones :
  source_map_head_bounds -> bounded_identity_pull n self_pull ->
  j < mor_size e -> bounded_entries n (e :: es) -> bounded_types n (sg_ctx (e :: es)) ->
  bounded_terms n σ -> bounded_terms n ones ->
  term_head_bound (one_comp d es e j σ ones) <= n.
Proof.
  intros maps self within entries types σ_bound ones_bound.
  pose proof (Forall_inv entries) as head.
  pose proof (Forall_inv_tail entries) as tail.
  pose proof (bounded_signature_part_type n es e 0 types (first_index_entry e)) as first.
  pose proof (bounded_signature_part_type n es e j types (mor_index_entry e j within)) as part.
  pose proof (component_atom_head_bound n es e j tail head first part) as atom_bound.
  set (k := entry_size e - j).
  pose proof (bounded_one_at n self_pull d (cut e j es)
    (Atom (part_ty es e j) (part_sources es e j)) (skipn k σ) ones (nth (k - 1) σ (var 0))
    maps self (bounded_cut_entries n es e j tail head) atom_bound
    (bounded_skip_terms n σ k σ_bound) ones_bound (bounded_nth_term n σ (k - 1) σ_bound)) as ordinary.
  destruct e; try exact ordinary.
  - apply bounded_id_ob. now apply bounded_nth_term.
  - pose proof (bounded_el_fields n es σ σ_bound) as fields.
    cbn [one_comp]. destruct (el_at es σ) as [[X E] p].
    destruct fields as (X_bound & E_bound & p_bound).
    destruct j as [|[|[|j]]].
    + now apply bounded_id_ob.
    + apply bounded_swap_one.
      constructor; [exact E_bound|]. constructor; [exact X_bound|].
      constructor; [exact p_bound|constructor].
    + exact (Logic.proj1 (self E X p E_bound X_bound p_bound)).
    + exact (Logic.proj2 (self E X p E_bound X_bound p_bound)).
Qed.

Lemma bounded_one_mor_from_sources n d es σ :
  source_map_head_bounds -> bounded_identity_pull n self_pull ->
  bounded_entries n es -> bounded_types n (sg_ctx es) -> bounded_terms n σ ->
  bounded_terms n (one_mor d es σ).
Proof.
  intros maps self. revert σ.
  induction es as [|e es IH]; intros σ entries types σ_bound; [constructor|].
  cbn [one_mor].
  assert (fold :
    forall js ones, Forall (fun j => j < mor_size e) js ->
    bounded_terms n ones ->
    bounded_terms n (fold_left (fun ones j => one_comp d es e j σ ones :: ones) js ones)).
  { intros js. induction js as [|j js IHjs]; intros ones within known; [exact known|].
    cbn [fold_left]. apply IHjs; [exact (Forall_inv_tail within)|].
    constructor; [apply bounded_one_comp; try assumption; exact (Forall_inv within)|exact known]. }
  apply fold.
  - apply Forall_forall. intros j inside. apply in_seq in inside. lia.
  - apply IH; [exact (Forall_inv_tail entries)|exact (bounded_signature_tail n e es types)|].
    now apply bounded_skip_terms.
Qed.

Local Lemma bounded_comp_ty n d es e j σ τ h ones :
  source_map_head_bounds -> bounded_identity_pull n self_pull ->
  j < mor_size e -> bounded_entries n (e :: es) -> bounded_types n (sg_ctx (e :: es)) ->
  bounded_terms n σ -> bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones ->
  type_head_bound (comp_ty d es e j σ τ h ones) <= n.
Proof.
  intros maps self within entries types σ_bound τ_bound h_bound ones_bound.
  pose proof (Forall_inv entries) as head.
  pose proof (Forall_inv_tail entries) as tail.
  pose proof (bounded_signature_part_type n es e 0 types (first_index_entry e)) as first.
  pose proof (bounded_signature_part_type n es e j types (mor_index_entry e j within)) as part.
  pose proof (component_atom_head_bound n es e j tail head first part) as atom_bound.
  set (k := entry_size e - j).
  pose proof (bounded_comp_at n self_pull d (cut e j es)
    (Atom (part_ty es e j) (part_sources es e j)) (skipn k σ) (skipn k τ) h ones
    (nth (k - 1) σ (var 0)) (nth (k - 1) τ (var 0)) maps self
    (bounded_cut_entries n es e j tail head) atom_bound
    (bounded_skip_terms n σ k σ_bound) (bounded_skip_terms n τ k τ_bound) h_bound ones_bound
    (bounded_nth_term n σ (k - 1) σ_bound) (bounded_nth_term n τ (k - 1) τ_bound)) as ordinary.
  destruct e; try exact ordinary.
  - apply bounded_maps. split.
    + constructor; [now apply bounded_nth_term|constructor].
    + now apply bounded_nth_term.
  - pose proof (bounded_el_fields n es σ σ_bound) as σ_fields.
    pose proof (bounded_el_fields n es τ τ_bound) as τ_fields.
    cbn [comp_ty]. destruct (el_at es σ) as [[X E] p]. destruct (el_at es τ) as [[X' E'] p'].
    destruct σ_fields as (X_bound & E_bound & p_bound). destruct τ_fields as (X'_bound & E'_bound & p'_bound).
    set (hX := nth (match es with proj _ :: _ => 1 | _ => 0 end + j) h (var 0)). set (hE := nth (j - 1) h (var 0)).
    assert (hX_bound : term_head_bound hX <= n) by now apply bounded_nth_term.
    assert (hE_bound : term_head_bound hE <= n) by now apply bounded_nth_term.
    assert (pull_bound : term_head_bound (pull E' X X' p' hX) <= n).
    { apply bounded_pull_sg.
      constructor; [exact E'_bound|]. constructor; [exact X_bound|].
      constructor; [exact X'_bound|]. constructor; [exact p'_bound|].
      constructor; [exact hX_bound|constructor]. }
    destruct j as [|[|[|j]]].
    + apply bounded_maps. split; [now constructor|exact E'_bound].
    + apply bounded_eqT.
      * apply bounded_maps. split; [now constructor|exact X'_bound].
      * apply bounded_thenm.
        constructor; [exact E_bound|]. constructor; [exact E'_bound|].
        constructor; [exact X'_bound|]. constructor; [exact hE_bound|].
        constructor; [exact p'_bound|constructor].
      * apply bounded_thenm.
        constructor; [exact E_bound|]. constructor; [exact X_bound|].
        constructor; [exact X'_bound|]. constructor; [exact p_bound|].
        constructor; [exact hX_bound|constructor].
    + exact (bounded_Inv1 n E _ E_bound pull_bound).
    + apply bounded_Inv2; [exact E_bound|exact pull_bound| |now apply bounded_nth_term].
      unfold into_pull. apply bounded_lift; [exact pull_bound|].
      constructor; [now apply bounded_nth_term|]. constructor; [exact p_bound|].
      constructor; [exact hE_bound|]. constructor; [exact E_bound|constructor].
Qed.

Lemma bounded_mor_ty_from_sources n d es i σ τ h ones :
  source_map_head_bounds -> bounded_identity_pull n self_pull ->
  i < total mor_size es ->
  bounded_entries n es -> bounded_types n (sg_ctx es) ->
  bounded_terms n σ -> bounded_terms n τ -> bounded_terms n h -> bounded_terms n ones ->
  type_head_bound (mor_ty d es i σ τ h ones) <= n.
Proof.
  intros maps self. revert i σ τ h ones.
  induction es as [|e es IH]; intros i σ τ h ones inside entries types σ_bound τ_bound h_bound ones_bound.
  - apply Nat.le_0_l.
  - cbn [mor_ty total] in *. destruct (total mor_size es <=? i) eqn:earlier.
    + apply Nat.leb_le in earlier. apply bounded_comp_ty; try assumption;
        [lia|now apply bounded_skip_terms].
    + apply Nat.leb_gt in earlier. apply IH; try assumption.
      * exact (Forall_inv_tail entries).
      * exact (bounded_signature_tail n e es types).
      * now apply bounded_skip_terms.
      * now apply bounded_skip_terms.
      * now apply bounded_skip_terms.
Qed.
