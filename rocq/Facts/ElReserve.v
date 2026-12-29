(* The fixed lift template is instantiated with eight variables and four
   comma parts. Bound these two templates separately. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions SignatureTemplateRank FibrationSubstitution.

Local Lemma comma_part_rank cost v s E X p i :
  term_rank cost (comma v s E X p i) <=
    el_comma_template_limit * (1 + arguments_rank cost [E; X; p]).
Proof.
  unfold comma, comma_sg. cbv zeta.
  eapply Nat.le_trans; [apply signature_template_generator_rank; repeat constructor|].
  apply Nat.mul_le_mono_r. apply Nat.leb_le. destruct v, s; lazy; reflexivity.
Qed.

Local Definition lift_template v s i := lift_ty v s
  (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5)
  i (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma lift_template_rank cost v s i : i < 6 ->
  type_rank cost (lift_template v s i) <= el_lift_template_limit.
Proof.
  intros valid. destruct i as [|[|[|[|[|[|i]]]]]]; [| | | | | |lia].
  all: apply Nat.leb_le; destruct v, s; lazy; reflexivity.
Qed.

Local Lemma bounded_template_images cost k args :
  1 <= k -> Forall (fun t => term_rank cost t <= k) args ->
  forall n, term_rank cost (at_ args n) <= k.
Proof.
  intros positive each n. unfold at_. destruct (Nat.lt_ge_cases n (length args)) as [inside|outside].
  - rewrite Forall_forall in each. apply each, nth_In, inside.
  - rewrite nth_overflow by exact outside. exact positive.
Qed.

Local Lemma lift_instance_rank cost k v s i E X p T g f phi a o l c j :
  1 <= k -> i < 6 ->
  Forall (fun t => term_rank cost t <= k) [j; c; l; o; a; phi; f; g; T; p; X; E] ->
  type_rank cost (lift_ty v s E X p T g f phi i a o l c j) <= el_lift_template_limit * k.
Proof.
  intros positive valid each. set (σ := at_ [j; c; l; o; a; phi; f; g; T; p; X; E]).
  change (type_rank cost (lift_ty v s (sub σ (var 11)) (sub σ (var 10)) (sub σ (var 9))
    (sub σ (var 8)) (sub σ (var 7)) (sub σ (var 6)) (sub σ (var 5))
    i (sub σ (var 4)) (sub σ (var 3)) (sub σ (var 2)) (sub σ (var 1)) (sub σ (var 0))) <= el_lift_template_limit * k).
  rewrite <- lift_ty_substitution.
  eapply Nat.le_trans.
  - apply substituted_type_rank with (k := k); [exact positive|].
    unfold σ. apply bounded_template_images; assumption.
  - apply Nat.mul_le_mono_r, lift_template_rank, valid.
Qed.

Local Lemma el_part_rank cost v s X E p i a o l c j :
  i < fib_size ->
  type_rank cost (fib_ty v s (var X) (var E) (var p) i (var a) (var o) (var l) (var c) (var j)) <=
  el_part_limit.
Proof.
  intros inside. unfold fib_size in inside.
  assert (comma_positive : 1 <= 4 * el_comma_template_limit)
    by (unfold el_comma_template_limit; lia).
  assert (small_parts : 3 <= el_part_limit).
  { unfold el_part_limit. eapply Nat.le_trans with (3 * 1); [reflexivity|].
    apply Nat.mul_le_mono; [apply Nat.leb_le; lazy; reflexivity|exact comma_positive]. }
  destruct i as [|[|i]].
  - change (1 <= el_part_limit). lia.
  - exact small_parts.
  - cbn [fib_ty]. unfold el_part_limit. apply lift_instance_rank; [exact comma_positive|lia|].
    repeat apply Forall_cons; try apply Forall_nil.
    all: try exact comma_positive.
    all: eapply Nat.le_trans; [apply comma_part_rank|].
    all: cbn [arguments_rank sum_sizes fold_right term_rank]; lia.
Qed.

Local Lemma sum_sizes_upper {X : Type} (size : X -> nat) n xs :
  (forall x, In x xs -> size x <= n) -> sum_sizes size xs <= length xs * n.
Proof.
  induction xs as [|x xs IH]; [intros _; reflexivity|]. intros bounded.
  change (size x + sum_sizes size xs <= n + length xs * n).
  apply Nat.add_le_mono; [apply bounded; now left|apply IH; intros y listed; apply bounded; now right].
Qed.

Theorem el_entry_context_rank cost es v s :
  context_rank cost (map (part_ty es (el v s)) (rev (seq 0 (entry_size (el v s))))) <=
  entry_rank cost (el v s).
Proof.
  change (context_rank cost (map (part_ty es (el v s)) (rev (seq 0 fib_size))) <= el_entry_limit).
  unfold context_rank, el_entry_limit. rewrite sum_sizes_map.
  eapply Nat.le_trans with (length (rev (seq 0 fib_size)) * (1 + el_part_limit));
    [|rewrite length_rev, length_seq; reflexivity].
  apply sum_sizes_upper. intros i listed. apply in_rev, in_seq in listed.
  change (S (type_rank cost (part_ty es (el v s) i)) <= 1 + el_part_limit).
  apply le_n_S. cbn [part_ty]. apply el_part_rank. lia.
Qed.
