From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Suspension CattSide DagFreeVars.
Import ListNotations.

Section CattSuspension.
Context {K : Type}.

Definition shift (n : nat) := S (S n).
Definition lift_levels xs := 0 :: 1 :: map shift xs.

Lemma suspend_dim (A : Ty K) : dim K (suspend_ty A) = S (dim K A).
Proof. induction A; [reflexivity|]. cbn [suspend_ty dim]. now rewrite IHA. Qed.

Lemma fv_shifted :
  (forall A : Ty K, forall i, In (shift i) (fv_ty K (suspend_ty A)) <-> In i (fv_ty K A)) /\
  (forall t : Tm K, forall i, In (shift i) (fv_tm K (suspend_tm t)) <-> In i (fv_tm K t)) /\
  (forall G : Ctx K, True) /\
  (forall s : Sub K, forall i, In (shift i) (fv_sub K (suspend_sub s)) <-> In i (fv_sub K s)).
Proof.
  apply syntax_ind.
  - intros i. unfold pole_arrow, shift. simpl. intuition lia.
  - intros A ah t th u uh i. cbn [suspend_ty fv_ty].
    now rewrite !in_app_iff, ah, th, uh.
  - intros v i. unfold shift. simpl. intuition lia.
  - intros D _ A _ s sh i. exact (sh i).
  - intros k i. reflexivity.
  - intros k D _ annotations A _ s sh i. exact (sh i).
  - exact I.
  - intros. exact I.
  - intros i. unfold pole_sub, shift. simpl. intuition lia.
  - intros s sh t th i. cbn [suspend_sub fv_sub].
    now rewrite !in_app_iff, sh, th.

Qed.

Lemma fv_poles (A : Ty K) :
  In 0 (fv_ty K (suspend_ty A)) /\ In 1 (fv_ty K (suspend_ty A)).
Proof.
  induction A; [now simpl; split; auto|].
  destruct IHA as [north south]. cbn [suspend_ty fv_ty].
  split; apply in_or_app; now left.
Qed.

Lemma shifted_in i xs : In (shift i) (map shift xs) <-> In i xs.
Proof.
  rewrite in_map_iff. split.
  - intros (j & matched & found). unfold shift in matched. now injection matched as ->.
  - intros found. now exists i.
Qed.

Lemma fv_lift t A n :
  In n (fv_tm_ty K (suspend_tm t) (suspend_ty A)) <->
  In n (lift_levels (fv_tm_ty K t A)).
Proof.
  unfold fv_tm_ty, lift_levels. destruct n as [|[|i]]; cbn [In].
  - split; [tauto|intros _; apply in_or_app; right; apply fv_poles].
  - split; [tauto|intros _; apply in_or_app; right; apply fv_poles].
  - rewrite !in_app_iff, (proj1 fv_shifted A i), (proj1 (proj2 fv_shifted) t i).
    change (In i (fv_tm K t) \/ In i (fv_ty K A) <->
      0 = S (S i) \/ 1 = S (S i) \/ In (shift i) (map shift (fv_tm K t ++ fv_ty K A))).
    rewrite shifted_in, in_app_iff. intuition lia.
Qed.

Lemma down_from_spec n i : In i (down_from n) <-> i < n.
Proof. induction n; simpl; [intuition lia|]. rewrite IHn. intuition lia. Qed.

Lemma vars_lift (G : Ctx K) n :
  In n (vars_ctx K (suspend_ctx G)) <-> In n (lift_levels (vars_ctx K G)).
Proof.
  unfold vars_ctx. rewrite down_from_spec, suspend_len.
  destruct n as [|[|i]]; cbn [lift_levels In]; try (intuition lia).
  change (S (S i) < S (S (len G)) <->
    0 = S (S i) \/ 1 = S (S i) \/ In (shift i) (map shift (down_from (len G)))).
  rewrite shifted_in, down_from_spec. intuition lia.
Qed.

Lemma lift_eqb xs ys : level_eqb xs ys = true -> level_eqb (lift_levels xs) (lift_levels ys) = true.
Proof.
  rewrite !level_eqb_spec. intros same [|[|i]]; cbn [lift_levels In]; try tauto.
  change (0 = S (S i) \/ 1 = S (S i) \/ In (shift i) (map shift xs) <->
          0 = S (S i) \/ 1 = S (S i) \/ In (shift i) (map shift ys)).
  rewrite !shifted_in. pose proof (same i). intuition lia.
Qed.

Lemma lift_equiv xs ys :
  (forall n, In n xs <-> In n ys) ->
  forall n, In n (lift_levels xs) <-> In n (lift_levels ys).
Proof.
  intros same. apply level_eqb_spec, lift_eqb, level_eqb_spec. exact same.
Qed.

Inductive odd_context : Ctx K -> Prop :=
| one_entry : forall A, odd_context (extend empty A)
| pair_entry : forall G A B, odd_context G -> odd_context (extend (extend G A) B).

Lemma pasting_odd G : pasting G -> odd_context G.
Proof.
  intros [D i d]. induction d; [constructor|now apply pair_entry|assumption].
Qed.

Lemma odd_target_nonempty G i : odd_context G -> tgt_vars K i G <> [].
Proof.
  intros odd. induction odd; [discriminate|].
  cbn [tgt_vars]. destruct (Nat.ltb i (dim K A)); [exact IHodd|].
  destruct (Nat.eqb (dim K A) i); intros no; apply app_eq_nil in no as [_ impossible]; discriminate.
Qed.

Lemma drop_last_map xs : map shift (drop_last xs) = drop_last (map shift xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. destruct xs; [reflexivity|].
  simpl in *. now rewrite IH.
Qed.

Lemma drop_last_lift xs : xs <> [] -> drop_last (lift_levels xs) = lift_levels (drop_last xs).
Proof.
  destruct xs as [|x xs]; [tauto|]. intros _.
  unfold lift_levels at 1. change (0 :: 1 :: drop_last (map shift (x :: xs)) = lift_levels (drop_last (x :: xs))).
  now rewrite <- drop_last_map.
Qed.

Lemma src_lift G i : odd_context G ->
  src_vars K (S i) (suspend_ctx G) = lift_levels (src_vars K i G).
Proof.
  intros odd. induction odd; [reflexivity|].
  cbn [src_vars suspend_ctx]. rewrite suspend_dim, suspend_len, IHodd.
  change ((if Nat.ltb i (S (dim K A)) then lift_levels (src_vars K i G)
           else lift_levels (src_vars K i G) ++ [shift (len G); shift (S (len G))]) =
          lift_levels (if Nat.ltb i (S (dim K A)) then src_vars K i G
                       else src_vars K i G ++ [len G; S (len G)])).
  destruct (Nat.ltb i (S (dim K A))); [reflexivity|].
  unfold lift_levels. now rewrite map_app.
Qed.

Lemma tgt_lift G i : odd_context G ->
  tgt_vars K (S i) (suspend_ctx G) = lift_levels (tgt_vars K i G).
Proof.
  intros odd. induction odd; [reflexivity|].
  cbn [tgt_vars suspend_ctx]. rewrite suspend_dim, suspend_len, IHodd.
  change ((if Nat.ltb i (dim K A) then lift_levels (tgt_vars K i G)
           else if Nat.eqb (dim K A) i
                then drop_last (lift_levels (tgt_vars K i G)) ++ [shift (len G)]
                else lift_levels (tgt_vars K i G) ++ [shift (len G); shift (S (len G))]) =
          lift_levels (if Nat.ltb i (dim K A) then tgt_vars K i G
                       else if Nat.eqb (dim K A) i
                            then drop_last (tgt_vars K i G) ++ [len G]
                            else tgt_vars K i G ++ [len G; S (len G)])).
  destruct (Nat.ltb i (dim K A)); [reflexivity|].
  destruct (Nat.eqb (dim K A) i).
  - rewrite drop_last_lift by now apply odd_target_nonempty.
    unfold lift_levels. now rewrite map_app.
  - unfold lift_levels. now rewrite map_app.
Qed.

Lemma dim_ctx_lift G : odd_context G -> dim_ctx K (suspend_ctx G) = S (dim_ctx K G).
Proof.
  intros odd. induction odd.
  - cbn [suspend_ctx dim_ctx]. rewrite suspend_dim.
    unfold poles. cbn [dim_ctx dim]. now rewrite !Nat.max_0_r.
  - cbn [suspend_ctx dim_ctx]. rewrite !suspend_dim, IHodd. reflexivity.
Qed.

Lemma point_if_dimension_zero G : pasting G -> dim_ctx K G = 0 -> G = extend empty star.
Proof.
  assert (all : forall D i A, dangling D i A -> dim_ctx K D = 0 -> D = extend empty star).
  { intros D i A d. induction d; intros zero_dim.
    - reflexivity.
    - cbn [dim_ctx dim] in zero_dim.
      pose proof (Nat.le_max_l (S (dim K A)) (Nat.max (dim K A) (dim_ctx K G0))). lia.
    - now apply IHd. }
  intros [D i d]. exact (all D i star d).
Qed.

Lemma catt_suspend_side (G : Ctx K) A t u :
  pasting G -> catt_side G A t u = true ->
  catt_side (suspend_ctx G) (suspend_ty A) (suspend_tm t) (suspend_tm u) = true.
Proof.
  intros ps original.
  pose proof (pasting_odd G ps) as odd.
  unfold catt_side, catt_coherence, catt_operation in *.
  rewrite orb_true_iff in *. rewrite !andb_true_iff, !level_eqb_spec in *.
  destruct original as [[src tgt]|[src tgt]].
  - left. split; intros n; rewrite fv_lift, vars_lift;
      now apply lift_equiv.
  - destruct (dim_ctx K G) as [|d] eqn:degree.
    + apply point_if_dimension_zero in degree; [|exact ps]. subst G.
      left. split; intros n; rewrite fv_lift, vars_lift;
        now apply lift_equiv.
    + assert (index : dim_ctx K (suspend_ctx G) - 1 = S (dim_ctx K G - 1)).
      { rewrite (dim_ctx_lift G odd), degree. lia. }
      right. unfold src_boundary, tgt_boundary in *.
      rewrite index, (src_lift G _ odd), (tgt_lift G _ odd).
      split; intros n; rewrite fv_lift; now apply lift_equiv.
Qed.

End CattSuspension.
