(* Bound the four parts of a value compared with the declared fibration.
   The target family contributes variables even for an incomplete prefix. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions SignaturePrefixCosts
  PartialSignatureRank ValueRankBuilders TransportDeclarationRank PostcomposeRank PasteSubstitution
  StructurePairSubstitution.

Local Lemma weakened_value_rank cost n w : value_rank cost (wkv n w) <= value_rank cost w.
Proof.
  pose proof (@syntax_costs_scale cost 1 (Nat.le_refl 1) (nat -> nat)
    (fun f i => var (f i)) up_ren (fun _ _ _ _ => Nat.le_refl 1)) as (_ & _ & _ & _ & _ & bound & _).
  pose proof (bound w (Nat.add n) (fun _ => Nat.le_refl 1)) as smaller.
  now rewrite Nat.mul_1_r in smaller.
Qed.

Lemma value_source_rank cost w : term_rank cost (val_source w) <= value_rank cost w.
Proof.
  destruct w as [X t N F|N F|Z [d es]]; cbn [val_source value_rank]; try lia.
  change (term_rank cost (match nth_error (rev es) 1 with
    | Some (field (maps _ B) _) | Some (proj B) => unwk 1 B | _ => Z end) <=
    1 + term_rank cost Z + (1 + signature_prefix_rank (entry_rank cost) es)).
  destruct (nth_error (rev es) 1) as [e|] eqn:at_source; [|lia].
  assert (member : In e es) by (apply (Logic.proj2 (in_rev es e)); eapply nth_error_In; exact at_source).
  pose proof (signature_prefix_member_rank (entry_rank cost) es e member) as size.
  destruct e; try lia.
  - pose proof (Logic.proj1 (SyntaxRankActions.renaming_cost_bounds cost) B (fun n => n - 1)).
    cbn [entry_rank] in size. unfold unwk. lia.
  - destruct A as [|Xs Z1|k g B t u]; try lia.
    pose proof (Logic.proj1 (SyntaxRankActions.renaming_cost_bounds cost) Z1 (fun n => n - 1)).
    cbn [entry_rank type_rank] in size. unfold unwk. lia.
Qed.

Local Lemma weakened_target_parts_rank cost es A j :
  term_rank cost (fam_total (wk_fam j (target_fam es A))) <= 1 /\
  term_rank cost (fam_map (wk_fam j (target_fam es A))) <= 1.
Proof.
  destruct (TransportDeclarationRank.lookup_transport_family cost es A) as (v & s & data & -> & _ & ranks).
  change (term_rank cost (part_of (map (wk j) data) 0) <= 1 /\
    term_rank cost (part_of (map (wk j) data) 1) <= 1).
  assert (forall i, term_rank cost (nth i (map (wk j) data) (var 0)) <= 1) as bound.
  { assert (images : Forall (fun t => term_rank cost t <= 1) (map (wk j) data)).
    { rewrite Forall_map. eapply Forall_impl; [|exact ranks].
      intros t small. eapply Nat.le_trans; [apply weakening_term_rank|exact small]. }
    intro i. destruct (Nat.lt_ge_cases i (length (map (wk j) data))) as [inside|outside].
    - rewrite Forall_forall in images. apply images. now apply nth_In.
    - rewrite nth_overflow by exact outside. reflexivity. }
  split; apply bound.
Qed.

Lemma thenm_rank cost X Y Z f g :
  term_rank cost (thenm X Y Z f g) <= 64 * (1 + arguments_rank cost [X;Y;Z;f;g]).
Proof.
  set (args := [X;Y;Z;f;g]).
  change (term_rank cost (thenm (sub (at_ args) (var 0)) (sub (at_ args) (var 1))
    (sub (at_ args) (var 2)) (sub (at_ args) (var 3)) (sub (at_ args) (var 4))) <= 64 * (1 + arguments_rank cost args)).
  rewrite <- PasteSubstitution.subst_thenm.
  eapply Nat.le_trans; [apply substituted_term_rank with (k := 1 + arguments_rank cost args); [lia|apply argument_at_rank]|].
  apply Nat.mul_le_mono_r. cbv. lia.
Qed.

Local Lemma inv2_rank cost X Y t c :
  type_rank cost (Inv2 X Y t c) <= 64 * (1 + arguments_rank cost [X;Y;t;c]).
Proof.
  set (args := [X;Y;t;c]).
  change (type_rank cost (Inv2 (sub (at_ args) (var 0)) (sub (at_ args) (var 1))
    (sub (at_ args) (var 2)) (sub (at_ args) (var 3))) <= 64 * (1 + arguments_rank cost args)).
  rewrite <- inv2_substitution.
  eapply Nat.le_trans; [apply substituted_type_rank with (k := 1 + arguments_rank cost args); [lia|apply argument_at_rank]|].
  apply Nat.mul_le_mono_r. cbv. lia.
Qed.

Local Lemma into_pull_rank cost E S_ X p f W e x i :
  term_rank cost (into_pull E S_ X p f W e x i) <=
  128 * (1 + arguments_rank cost [f;p;X;S_;E]) + arguments_rank cost [i;x;e;W].
Proof.
  change (term_rank cost (gen (pull_sg E S_ X p f) 0) + arguments_rank cost [i;x;e;W] <=
    128 * (1 + arguments_rank cost [f;p;X;S_;E]) + arguments_rank cost [i;x;e;W]).
  apply Nat.add_le_mono_r, pull_part_rank.
Qed.

Local Lemma full_value_part_rank cost es w r j :
  type_rank cost (part_ty es (over_value w r) j) <= 64 * 2048 * (1 + value_rank cost w).
Proof.
  cbn [part_ty]. destruct (declared es) as [[A records] index].
  cbv zeta. set (n := 1 + value_rank cost w).
  set (W := val_total (wkv j w)). set (So := val_source (wkv j w)).
  set (f := val_map (wkv j w)). set (E := fam_total (wk_fam j (target_fam es A))).
  set (p := fam_map (wk_fam j (target_fam es A))).
  set (X := var (target_of A + j)). set (d := var (index + j)).
  pose proof (value_totals_rank cost (wkv j w)) as [W_small f_small]. fold W in W_small. fold f in f_small.
  pose proof (value_source_rank cost (wkv j w)) as source_small. fold So in source_small.
  pose proof (weakened_value_rank cost j w) as weak.
  pose proof (weakened_target_parts_rank cost es A j) as [E_small p_small]. fold E in E_small. fold p in p_small.
  assert (X_small : term_rank cost X = 1) by reflexivity.
  assert (d_small : term_rank cost d = 1) by reflexivity.
  pose proof (pull_part_rank cost E So X p d 0) as pull_small.
  change (term_rank cost (pull E So X p d) <= 128 * (1 + arguments_rank cost [d;p;X;So;E])) in pull_small.
  pose proof (thenm_rank cost W E X (var 0) p) as then_first.
  pose proof (thenm_rank cost W So X f d) as then_second.
  pose proof (into_pull_rank cost E So X p d W (var 2) f (var 1)) as into_small.
  pose proof (inv2_rank cost W (pull E So X p d) (into_pull E So X p d W (var 2) f (var 1)) (var 0)) as inverse_small.
  cbn [arguments_rank sum_sizes fold_right] in *.
  change (term_rank cost (thenm W E X (var 0) p) <=
    64 * (1 + (term_rank cost W + (term_rank cost E + (term_rank cost X + (1 + (term_rank cost p + 0))))))) in then_first.
  change (term_rank cost (into_pull E So X p d W (var 2) f (var 1)) <=
    128 * (1 + arguments_rank cost [d;p;X;So;E]) + arguments_rank cost [var 1; f; var 2; W]) in into_small.
  destruct j as [|[|[|j]]].
  - cbn [type_rank sum_sizes fold_right]. unfold n. lia.
  - rewrite equality_type_rank. cbn [type_rank sum_sizes fold_right]. unfold n. lia.
  - unfold Inv1. rewrite equality_type_rank. cbn [type_rank]. unfold n. lia.
  - cbn [arguments_rank sum_sizes fold_right term_rank] in into_small, inverse_small. unfold n. lia.
Qed.

Lemma over_value_context_rank cost es w r :
  context_rank cost (map (part_ty es (over_value w r))
    (rev (seq 0 (entry_size (over_value w r))))) <= entry_rank cost (over_value w r).
Proof.
  pose proof (full_value_part_rank cost es w r 0).
  pose proof (full_value_part_rank cost es w r 1).
  pose proof (full_value_part_rank cost es w r 2).
  pose proof (full_value_part_rank cost es w r 3).
  change (S (type_rank cost (part_ty es (over_value w r) 3)) +
    (S (type_rank cost (part_ty es (over_value w r) 2)) +
    (S (type_rank cost (part_ty es (over_value w r) 1)) +
    (S (type_rank cost (part_ty es (over_value w r) 0)) + 0))) <= full_value_entry_limit * (1 + value_rank cost w)).
  unfold full_value_entry_limit. lia.
Qed.
