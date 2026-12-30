(* A contraction checks the four actual arrow types after weakening
   their displayed operands under the preceding telescope parts. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingRuleRank SyntaxRankActions PostcomposeRank
  ArrowBoundaryRank ArrowEndpointRank ArrowEndPartRank ArrowTensorRank ArrowMoveRank
  PointContractionRuleRank SignatureRuleRank.

Local Lemma arrow_part_room g :
  arrow_end_part_multiplier g <= arrow_part_multiplier g /\
  2 + (4*S g+2)*arrow_cylinder_multiplier g + arrow_move_multiplier g <= arrow_part_multiplier g.
Proof.
  unfold arrow_part_multiplier, arrow_end_part_multiplier, arrow_move_multiplier.
  change ((4*g+5)*cylinder_endpoint_multiplier g <=
    2*(128*S g*S g*(1+cylinder_endpoint_multiplier g+arrow_cylinder_multiplier g)) /\
    2+(4*S g+2)*arrow_cylinder_multiplier g+128*S g*S g*(1+cylinder_endpoint_multiplier g+arrow_cylinder_multiplier g) <=
      2*(128*S g*S g*(1+cylinder_endpoint_multiplier g+arrow_cylinder_multiplier g))).
  set (E := cylinder_endpoint_multiplier g). set (T := arrow_cylinder_multiplier g).
  set (W := 1+E+T).
  set (K := 128*S g*S g).
  assert (end_weight : 4*g+5 <= K) by (unfold K; nia).
  assert (edge_weight : (4*S g+2)+2 <= K) by (unfold K; nia).
  assert (larger_end : E <= W) by (unfold W; lia).
  assert (larger_cylinder : T <= W) by (unfold W; lia).
  assert (end_built : (4*g+5)*E <= K*W) by now apply Nat.mul_le_mono.
  assert (cylinder_built : ((4*S g+2)+2)*W <= K*W) by now apply Nat.mul_le_mono_r.
  rewrite Nat.mul_add_distr_r in cylinder_built.
  assert (with_equation : (4*S g+2)*T <= (4*S g+2)*W) by now apply Nat.mul_le_mono_l.
  assert (positive : 1 <= W) by (unfold W; lia).
  split; lia.
Qed.

Lemma arrow_parts_rank cost g n Xs Ys A bs p q r i c k0 k1 :
  16 <= n ->
  hom_extent g (arr_hom Xs Ys A bs) -> hom_parts_rank cost n (arr_hom Xs Ys A bs) ->
  term_rank cost c <= n -> term_rank cost p <= n -> term_rank cost q <= n -> term_rank cost r <= n ->
  term_rank cost k0 <= n -> term_rank cost k1 <= n ->
  type_rank cost (arr_part Xs Ys A bs p q r i c k0 k1) <= arrow_part_multiplier g*n.
Proof.
  intros enough shape pieces c_small p_small q_small r_small k0_small k1_small.
  destruct (arrow_part_room g) as [end_room final_room].
  destruct (Nat.lt_ge_cases i 3) as [end_part|last_part].
  - eapply Nat.le_trans; [eapply arrow_end_parts_rank; eassumption|].
    now apply Nat.mul_le_mono_r.
  - destruct i as [|[|[|i]]]; try lia.
    set (H := arr_hom Xs Ys A bs) in *.
    set (I := the_I (length Xs)).
    set (K := tens I H p q).
    set (T := arrow_cylinder_multiplier g).
    assert (positive : 1 <= n) by lia.
    pose proof (free_arrow_slot_rank cost n (length Xs) enough) as slot. fold I in slot.
    destruct (tens_boundary_rank cost g n I H p q positive slot shape pieces p_small q_small)
      as [K_arity [K_degree K_parts]]. fold K T in K_arity, K_degree, K_parts.
    assert (K_shape : hom_extent (S g) K) by (destruct shape; split; lia).
    assert (T_positive : 1 <= T) by (unfold T, arrow_cylinder_multiplier; apply ArrowTensorRank.cylinder_multiplier_positive).
    assert (enlarged : 1 <= T*n) by nia.
    pose proof (ranked_hom_type cost (S g) (T*n) K enlarged K_shape K_parts) as cylinder.
    pose proof (arrow_move_term_rank cost g n I (Cel H c) p k0 q k1 enough slot
      (conj shape (conj pieces c_small)) p_small q_small k0_small k1_small) as move.
    change (1 + type_rank cost (ty_of K) + term_rank cost (arrow_move I (Cel H c) p k0 q k1) +
      term_rank cost r <= arrow_part_multiplier g*n).
    fold T in final_room.
    eapply Nat.le_trans with ((2+(4*S g+2)*T+arrow_move_multiplier g)*n).
    + rewrite (Nat.mul_add_distr_r (2+(4*S g+2)*T) (arrow_move_multiplier g) n).
      rewrite (Nat.mul_add_distr_r 2 ((4*S g+2)*T) n), <- (Nat.mul_assoc (4*S g+2) T n).
      lia.
    + now apply Nat.mul_le_mono_r.
Qed.

Local Definition arrow_face_operand_rank cost (b : tm * tm) :=
  term_rank cost (fst b) + term_rank cost (snd b).

Definition arrow_operands_rank cost Xs Ys A bs p q r :=
  arguments_rank cost Xs + arguments_rank cost Ys +
    sum_sizes (arrow_face_operand_rank cost) bs + arguments_rank cost [A;p;q;r].

Lemma arrow_telescope_context_rank cost Γ Xs Ys A bs p q r K :
  contracts_to Γ (eArr Xs Ys A bs p q r) = Some K ->
  context_rank cost (telescope K) <= telescope_rank cost (eArr Xs Ys A bs p q r).
Proof.
  intro evaluates.
  pose proof (f_equal (fun x => match x with Some D => telescope D | None => [] end)
    evaluates) as actual.
  cbn [contracts_to telescope] in actual. rewrite <- actual.
  set (g := S (length Xs + length Ys + length bs)).
  set (s := arrow_operands_rank cost Xs Ys A bs p q r).
  set (n := 16*(1+s)).
  assert (enough : 16 <= n) by (unfold n; lia).
  assert (size_Xs : forall X, In X Xs -> term_rank cost X <= s).
  { intros X listed. pose proof (member_size_le_sum (term_rank cost) X Xs listed).
    unfold s, arrow_operands_rank, arguments_rank. lia. }
  assert (size_Ys : forall Y, In Y Ys -> term_rank cost Y <= s).
  { intros Y listed. pose proof (member_size_le_sum (term_rank cost) Y Ys listed).
    unfold s, arrow_operands_rank, arguments_rank. lia. }
  assert (size_bs : forall a b, In (a,b) bs -> term_rank cost a <= s /\ term_rank cost b <= s).
  { intros a b listed. pose proof (member_size_le_sum (arrow_face_operand_rank cost) _ bs listed) as face_size.
    change (term_rank cost a + term_rank cost b <= sum_sizes (arrow_face_operand_rank cost) bs) in face_size.
    assert (component : sum_sizes (arrow_face_operand_rank cost) bs <= s)
      by (unfold s, arrow_operands_rank; lia).
    split; lia. }
  assert (size_terms : term_rank cost A <= s /\ term_rank cost p <= s /\ term_rank cost q <= s /\ term_rank cost r <= s).
  { unfold s, arrow_operands_rank. cbn [arguments_rank sum_sizes fold_right].
    split; [lia|]. split; [lia|]. split; lia. }
  assert (s_below : s <= n) by (unfold n; lia).
  assert (each : forall i, type_rank cost (arr_part (wks i Xs) (wks i Ys) (wk i A) (wkp i bs)
    (wk i p) (wk i q) (wk i r) i (var (i-1)) (var (i-2)) (var (i-3))) <= arrow_part_multiplier g*n).
  { intros i.
    assert (shape : hom_extent g (arr_hom (wks i Xs) (wks i Ys) (wk i A) (wkp i bs))).
    { unfold hom_extent, inputs, dim, arr_hom. cbn [base_of faces].
      unfold wks, wkp. rewrite length_app. cbn [length]. rewrite !length_map. unfold g. lia. }
    assert (parts : hom_parts_rank cost n (arr_hom (wks i Xs) (wks i Ys) (wk i A) (wkp i bs))).
    { unfold hom_parts_rank, inputs, output, arr_hom. cbn [base_of faces].
      split.
      - apply Forall_app. split.
        + unfold wks. rewrite Forall_map, Forall_forall.
          intros X inside. pose proof (weakening_term_rank cost i X). specialize (size_Xs X inside). lia.
        + apply Forall_cons; [change (16 <= n); exact enough|].
          unfold wks. rewrite Forall_map, Forall_forall.
          intros Y inside. pose proof (weakening_term_rank cost i Y). specialize (size_Ys Y inside). lia.
      - split.
        + pose proof (weakening_term_rank cost i A). lia.
        + unfold wkp. rewrite map_map, Forall_map, Forall_forall.
          intros [a b] inside. destruct (size_bs a b inside).
          pose proof (weakening_term_rank cost i a). pose proof (weakening_term_rank cost i b).
          cbn [fst snd]. split; lia. }
    apply arrow_parts_rank; try assumption.
    all: try solve [change (1 <= n); lia].
    all: match goal with |- term_rank _ (wk ?i ?x) <= _ => pose proof (weakening_term_rank cost i x); lia end. }
  assert (context_bound : context_rank cost (map (fun i => arr_part (wks i Xs) (wks i Ys) (wk i A) (wkp i bs)
    (wk i p) (wk i q) (wk i r) i (var (i-1)) (var (i-2)) (var (i-3))) [3;2;1;0]) <=
      4 * S (arrow_part_multiplier g*n)).
  { unfold context_rank. apply PostcomposeRank.sum_sizes_upper.
    rewrite Forall_map, Forall_forall. intros i _. specialize (each i). cbn beta. lia. }
  eapply Nat.le_trans; [exact context_bound|].
  change (4*S (arrow_part_multiplier g*n) <= arrow_telescope_multiplier g*(1+s)).
  unfold arrow_telescope_multiplier. set (P := arrow_part_multiplier g) in *. unfold n. nia.
Qed.

Local Lemma arrow_face_count_rank cost bs :
  length bs <= sum_sizes (arrow_face_operand_rank cost) bs.
Proof.
  induction bs as [|[a b] bs IH]; [reflexivity|].
  change (S (length bs) <= term_rank cost a + term_rank cost b +
    sum_sizes (arrow_face_operand_rank cost) bs).
  pose proof (TypingRuleRank.term_rank_positive cost a). lia.
Qed.

Local Lemma arrow_subject_telescope_rank cost Xs Ys A bs p q r i :
  term_rank cost (arr Xs Ys A bs p q r i) <= telescope_rank cost (eArr Xs Ys A bs p q r).
Proof.
  pose proof (arrow_face_count_rank cost bs) as length_rank.
  set (weight := arrow_operands_rank cost Xs Ys A bs p q r).
  assert (subject : term_rank cost (arr Xs Ys A bs p q r i) = 18 + length bs + weight).
  { unfold weight, arrow_operands_rank, arrow_face_operand_rank, arguments_rank.
    cbn [term_rank]. lia. }
  assert (length_small : length bs <= weight).
  { unfold weight, arrow_operands_rank. lia. }
  rewrite subject.
  change (18 + length bs + weight <=
    arrow_telescope_multiplier (S (length Xs + length Ys + length bs)) * (1+weight)).
  eapply Nat.le_trans with (64*(1+weight)); [lia|].
  apply Nat.mul_le_mono_r. unfold arrow_telescope_multiplier. lia.
Qed.

Local Lemma arrow_core_premises_rank (Σ : list opaque) cost Γ Xs Ys A bs p q r K C t :
  contracts_to Γ (eArr Xs Ys A bs p q r) = Some K ->
  Forall (fun J => judgment_rank cost J <=
    context_rank cost Γ + telescope_rank cost (eArr Xs Ys A bs p q r) + type_rank cost C + term_rank cost t)
    (premises K ++ [j_ty (telescope K ++ Γ) C; condition K C; j_tm Γ t (C[^ point_ K])]).
Proof.
  intro evaluates.
  set (E := eArr Xs Ys A bs p q r) in *.
  pose proof (arrow_telescope_context_rank cost Γ Xs Ys A bs p q r K evaluates) as local_context.
  fold E in local_context.
  rewrite Forall_app. split.
  - set (a := arr Xs Ys A bs p q r 0).
    set (T := ty_of (arr_hom Xs Ys A bs)).
    assert (row : rule_tm Σ Γ a = Some (premises K, T)).
    { change (option_map (fun D => (premises D, T)) (contracts_to Γ E) = Some (premises K, T)).
      now rewrite evaluates. }
    pose proof (arrow_typing_rule_decreases Σ cost Xs Ys A bs p q r 0 Γ T (premises K) row) as actual.
    pose proof (arrow_subject_telescope_rank cost Xs Ys A bs p q r 0) as subject.
    change (term_rank cost a <= telescope_rank cost E) in subject.
    unfold typing_rule_decreases in actual.
    eapply Forall_impl; [|exact actual]. intros J below.
    change (judgment_rank cost J < context_rank cost Γ + term_rank cost a) in below. lia.
  - assert (condition_rank : judgment_rank cost (condition K C) = 0).
    { pose proof (f_equal
        (fun D => match D with Some D => judgment_rank cost (condition D C) | None => 0 end)
        evaluates) as checked.
      exact (eq_sym checked). }
    repeat apply Forall_cons; try apply Forall_nil.
    + cbn [judgment_rank]. rewrite SignatureRuleRank.context_rank_app. lia.
    + rewrite condition_rank. lia.
    + cbn [judgment_rank]. lia.
Qed.

Theorem arrow_contraction_typing_rules_decrease Σ cost Xs Ys A bs p q r C t :
  let M := ordinary_motive (eArr Xs Ys A bs p q r) in
  (forall args, term_typing_rule_decreases Σ cost (con M C t args)) /\
  term_typing_rule_decreases Σ cost (conb M C t).
Proof.
  apply ordinary_contraction_typing_rules_decrease.
  intros Γ K evaluates. exact (arrow_core_premises_rank Σ cost Γ Xs Ys A bs p q r K C t evaluates).
Qed.
