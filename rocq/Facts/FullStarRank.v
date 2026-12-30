(* Each level in a star comparison repeats earlier boundary types. Number
   the endpoints before building those types and substitute them all at once. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions ValueRankBuilders FullValueRank
  FamilyPairRank PartialSignatureRank StructurePairSubstitution PasteSubstitution SourceSubstitution ConeSubstitution
  SignaturePartsSubstitution.

Local Fixpoint number_faces start (bs : list (tm * tm)) :=
  match bs with
  | [] => []
  | _ :: bs => (var start, var (S start)) :: number_faces (start + 2) bs
  end.

Local Definition boundary_args (bs : list (tm * tm)) := flat_map (fun b => [fst b; snd b]) bs.

Local Lemma numbered_faces_length start bs : length (number_faces start bs) = length bs.
Proof. revert start. induction bs; intros; [reflexivity|]. cbn [number_faces length]. now rewrite IHbs. Qed.

Local Lemma numbered_faces_instance prefix bs :
  SignaturePartsSubstitution.sub_boundary (at_ (prefix ++ boundary_args bs)) (number_faces (length prefix) bs) = bs.
Proof.
  revert prefix. induction bs as [|[a b] bs IH]; intro prefix; [reflexivity|].
  change ((at_ (prefix ++ a :: b :: boundary_args bs) (length prefix),
    at_ (prefix ++ a :: b :: boundary_args bs) (S (length prefix))) ::
    SignaturePartsSubstitution.sub_boundary (at_ (prefix ++ a :: b :: boundary_args bs)) (number_faces (length prefix+2) bs) = (a,b)::bs).
  assert (first : at_ (prefix ++ a :: b :: boundary_args bs) (length prefix) = a).
  { unfold at_. rewrite app_nth2 by lia. now rewrite Nat.sub_diag. }
  assert (second : at_ (prefix ++ a :: b :: boundary_args bs) (S (length prefix)) = b).
  { unfold at_. rewrite app_nth2 by lia. replace (S (length prefix)-length prefix) with 1 by lia. reflexivity. }
  rewrite first, second. f_equal.
  specialize (IH (prefix ++ [a;b])). rewrite length_app in IH.
  cbn [length] in IH. rewrite <- app_assoc in IH. exact IH.
Qed.

Local Lemma numbered_faces_rank cost start bs :
  Forall (fun b => term_rank cost (fst b) <= 1 /\ term_rank cost (snd b) <= 1) (number_faces start bs).
Proof.
  revert start. induction bs; intro start; [constructor|].
  constructor; [split; reflexivity|apply IHbs].
Qed.

Local Lemma variable_comparison_rank cost T S_ t s u v :
  term_rank cost t <= 1 -> term_rank cost s <= 1 -> term_rank cost u <= 1 -> term_rank cost v <= 1 ->
  let P := Pair T S_ t s in let Q := Pair T S_ u v in
  type_rank cost (eq_fst P Q) + type_rank cost (eq_snd_over P Q) <=
    32 + 4*(type_rank cost T + type_rank cost S_).
Proof.
  intros t_small s_small u_small v_small. cbv zeta. unfold eq_fst, eq_snd_over, eq_snd, wk_pair.
  cbn [pT pS fst_ snd_]. rewrite !equality_type_rank.
  pose proof (weakening_term_rank cost 1 t).
  pose proof (weakening_term_rank cost 1 s).
  pose proof (weakening_term_rank cost 1 u).
  pose proof (weakening_term_rank cost 1 v).
  pose proof (weakening_type_rank cost 1 T).
  pose proof (renamed_type_rank cost (wk_in 1 1) S_).
  pose proof (moved_term_rank cost (wk_ty 1 T) (ren_ty (wk_in 1 1) S_) (wk 1 t) (wk 1 s) (wk 1 u) (var 0)) as move.
  pose proof (family_type_instance_rank cost (ren_ty (wk_in 1 1) S_) (wk 1 u)) as instance_rank.
  cbn [term_rank] in move.
  assert (product : type_rank cost (ren_ty (wk_in 1 1) S_) * (1 + term_rank cost (wk 1 u)) <= type_rank cost S_ * 2).
  { apply Nat.mul_le_mono; lia. }
  change (1 + type_rank cost T + term_rank cost t + term_rank cost u +
    (1 + type_rank cost (ty_at (ren_ty (wk_in 1 1) S_) (wk 1 u)) +
      term_rank cost (moved (wk_ty 1 T) (ren_ty (wk_in 1 1) S_) (wk 1 t) (wk 1 s) (wk 1 u) (var 0)) +
      term_rank cost (wk 1 v)) <= 32 + 4*(type_rank cost T + type_rank cost S_)).
  replace (type_rank cost S_ * 2) with (2 * type_rank cost S_) in product by lia. lia.
Qed.

Local Lemma star_comparison_budget_monotone dimensions a b :
  a <= b -> star_comparison_budget dimensions a <= star_comparison_budget dimensions b.
Proof.
  revert a b. induction dimensions; cbn [star_comparison_budget]; intros; [assumption|].
  apply IHdimensions. lia.
Qed.

Local Lemma star_numbered_types_rank cost bs T S_ :
  Forall (fun b => term_rank cost (fst b) <= 1 /\ term_rank cost (snd b) <= 1) bs ->
  let '(A, B) := star_boundary_types T S_ bs in
  type_rank cost A + type_rank cost B <= star_comparison_budget (Nat.div2 (length bs))
    (type_rank cost T + type_rank cost S_).
Proof.
  revert bs T S_. fix IH 1. intros [|[t s] [|[u v] bs]] T S_ ranks; try apply Nat.le_refl.
  cbn [length Nat.div2 star_comparison_budget].
  destruct (Forall_inv ranks) as [t_small s_small].
  pose proof (Forall_inv_tail ranks) as rest. destruct (Forall_inv rest) as [u_small v_small].
  pose proof (variable_comparison_rank cost T S_ t s u v t_small s_small u_small v_small) as step.
  specialize (IH bs (eq_fst (Pair T S_ t s) (Pair T S_ u v))
    (eq_snd_over (Pair T S_ t s) (Pair T S_ u v)) (Forall_inv_tail rest)).
  cbn [star_boundary_types fst snd].
  destruct (star_boundary_types (eq_fst (Pair T S_ t s) (Pair T S_ u v))
    (eq_snd_over (Pair T S_ t s) (Pair T S_ u v)) bs) as [A B].
  eapply Nat.le_trans; [exact IH|]. now apply star_comparison_budget_monotone.
Qed.

Local Definition star_source_model :=
  eqT (maps [wk 1 (var 0)] (wk 1 (var 2)))
    (thenm (wk 1 (var 0)) (wk 1 (var 1)) (wk 1 (var 2)) (var 0) (wk 1 (var 3))) (wk 1 (var 4)).

Local Lemma star_source_instance f :
  sub_ty (up_sub 1 f) star_source_model =
  eqT (maps [wk 1 (f 0)] (wk 1 (f 2)))
    (thenm (wk 1 (f 0)) (wk 1 (f 1)) (wk 1 (f 2)) (var 0) (wk 1 (f 3))) (wk 1 (f 4)).
Proof.
  unfold star_source_model. rewrite subst_eqT, PasteSubstitution.subst_thenm.
  cbn [wk ren tr_tm sub sub_ty tr_ty sub_args map].
  unfold up_sub. cbn. reflexivity.
Qed.

Local Lemma raw_star_types_rank cost W Z X g f bs n :
  1 <= n -> arguments_rank cost ([W;Z;X;g;f] ++ boundary_args bs) <= n-1 ->
  let '(A,B) := star_boundary_types (maps [W] Z)
    (eqT (maps [wk 1 W] (wk 1 X)) (thenm (wk 1 W) (wk 1 Z) (wk 1 X) (var 0) (wk 1 g)) (wk 1 f)) bs in
  type_rank cost A + type_rank cost B <= star_comparison_budget (Nat.div2 (length bs)) 1024 * n.
Proof.
  intros positive args_bound.
  set (args := [W;Z;X;g;f] ++ boundary_args bs) in *.
  set (image := at_ args). set (F := number_faces 5 bs).
  assert (image_rank : forall i, term_rank cost (image i) <= n).
  { intro i. pose proof (argument_at_rank cost args i). unfold image. lia. }
  assert (lifted := SyntaxRankActions.lifted_substitution_images_fit cost n 1 image positive image_rank).
  pose proof (numbered_faces_instance [W;Z;X;g;f] bs) as faces_eq.
  change (SignaturePartsSubstitution.sub_boundary image F = bs) in faces_eq.
  pose proof (SignaturePartsSubstitution.star_boundary_substitution image F (maps [var 0] (var 1)) star_source_model) as instance_eq.
  rewrite faces_eq, star_source_instance in instance_eq.
  change (star_boundary_types (maps [W] Z)
    (eqT (maps [wk 1 W] (wk 1 X)) (thenm (wk 1 W) (wk 1 Z) (wk 1 X) (var 0) (wk 1 g)) (wk 1 f)) bs =
    let '(A, B) := star_boundary_types (maps [var 0] (var 1)) star_source_model F in
      (sub_ty image A, sub_ty (up_sub 1 image) B)) in instance_eq.
  rewrite instance_eq.
  pose proof (star_numbered_types_rank cost F (maps [var 0] (var 1)) star_source_model
    (numbered_faces_rank cost 5 bs)) as bound.
  replace (length F) with (length bs) in bound by (unfold F; symmetry; apply numbered_faces_length).
  destruct (star_boundary_types (maps [var 0] (var 1)) star_source_model F) as [A B].
  eapply Nat.le_trans with ((type_rank cost A + type_rank cost B) * n).
  - rewrite Nat.mul_add_distr_r. apply Nat.add_le_mono; now apply substituted_type_rank.
  - apply Nat.mul_le_mono_r. eapply Nat.le_trans; [exact bound|].
    apply star_comparison_budget_monotone. cbv. lia.
Qed.

Local Lemma boundary_arguments_rank cost bs :
  arguments_rank cost (boundary_args bs) =
  sum_sizes (fun b : tm * tm => term_rank cost (fst b) + term_rank cost (snd b)) bs.
Proof.
  induction bs as [|[t u] bs IH]; [reflexivity|].
  change (term_rank cost t + (term_rank cost u + arguments_rank cost (boundary_args bs)) =
    term_rank cost t + term_rank cost u +
      sum_sizes (fun b : tm * tm => term_rank cost (fst b) + term_rank cost (snd b)) bs).
  rewrite IH. lia.
Qed.

Local Definition star_cell_operands_rank cost F G bs :=
  1 + 3*(value_rank cost F + value_rank cost G + arguments_rank cost (boundary_args bs)).

Lemma placed_star_cell_context_rank cost es k F G records bs vis hid bz :
  star_term vis hid bz F -> star_term vis hid bz G ->
  context_rank cost (map (part_ty es (star_cell k F G records bs))
    (rev (seq 0 (entry_size (star_cell k F G records bs))))) <=
    entry_rank cost (star_cell k F G records bs).
Proof.
  intros placedF placedG.
  replace (entry_rank cost (star_cell k F G records bs)) with
    (star_comparison_limit (length bs) * star_cell_operands_rank cost F G bs) by
    (cbn [entry_rank]; unfold star_cell_operands_rank; now rewrite boundary_arguments_rank).
  unfold star_comparison_limit.
  eapply Nat.le_trans with (context_rank cost (map (part_ty es (star_cell k F G records bs)) [3;2;1;0])).
  { destruct k, bs; cbn [entry_size seq rev app map context_rank sum_sizes fold_right]; lia. }
  cbn [map part_ty]. cbv beta iota zeta.
  unfold star_types. destruct (star_ends F G) as [W V] eqn:ends.
  destruct (SignaturePartsSubstitution.star_ends_placed _ _ _ _ _ _ _ placedF placedG ends) as [placedW placedV].
  destruct (star_term_weakened_projections _ _ _ _ placedW 1) as (totalW & mapW & sourceW).
  destruct (star_term_weakened_projections _ _ _ _ placedV 1) as (totalV & mapV & sourceV).
  rewrite totalW, sourceW, totalV, mapW, mapV.
  set (n := star_cell_operands_rank cost F G bs).
  assert (enough : 1 <= n) by (unfold n, star_cell_operands_rank; lia).
  assert (ends_rank : value_rank cost W + value_rank cost V = value_rank cost F + value_rank cost G).
  { unfold star_ends in ends. destruct (star_sign F G); inversion ends; lia. }
  destruct (value_totals_rank cost W) as [W_total W_map].
  destruct (value_totals_rank cost V) as [V_total V_map].
  pose proof (value_source_rank cost W) as W_source.
  assert (args_rank : arguments_rank cost ([val_total W;val_total V;val_source W;val_map V;val_map W] ++ boundary_args bs) <= n-1).
  { change (term_rank cost (val_total W) + (term_rank cost (val_total V) +
      (term_rank cost (val_source W) + (term_rank cost (val_map V) +
       (term_rank cost (val_map W) + arguments_rank cost (boundary_args bs))))) <= n-1).
    unfold n, star_cell_operands_rank. lia. }
  pose proof (raw_star_types_rank cost _ _ _ _ _ bs n enough args_rank) as types_bound.
  destruct (star_boundary_types (maps [val_total W] (val_total V))
    (eqT (maps [wk 1 (val_total W)] (wk 1 (val_source W)))
      (thenm (wk 1 (val_total W)) (wk 1 (val_total V)) (wk 1 (val_source W)) (var 0) (wk 1 (val_map V)))
      (wk 1 (val_map W)))) as [A B] eqn:parts.
  pose proof (FullValueRank.inv2_rank cost (wk 3 (val_total W)) (wk 3 (val_total V)) (var 2) (var 0)) as inverse_two.
  pose proof (weakening_term_rank cost 2 (val_total W)).
  pose proof (weakening_term_rank cost 2 (val_total V)).
  pose proof (weakening_term_rank cost 3 (val_total W)).
  pose proof (weakening_term_rank cost 3 (val_total V)).
  unfold Inv1. cbn [context_rank sum_sizes fold_right].
  rewrite equality_type_rank, Nat.mul_add_distr_r.
  change (type_rank cost (Inv2 (wk 3 (val_total W)) (wk 3 (val_total V)) (var 2) (var 0)) <=
    64 * (1 + (term_rank cost (wk 3 (val_total W)) + (term_rank cost (wk 3 (val_total V)) + 2)))) in inverse_two.
  cbn [type_rank].
  unfold n, star_cell_operands_rank in *. lia.
Qed.
