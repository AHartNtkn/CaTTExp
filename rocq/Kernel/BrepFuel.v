From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith DesHeads GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Fuel Kernel.Brep.
Import ListNotations.

(* BREP's rules are ranked (Kernel/Fuel.v): each premise is bounded by the
   kind's rank plus the bound of the index. *)
Definition kind_rank (k : brep_kind) : nat :=
  match k with
  | b_all => 0
  | b_leg | b_lam | b_op | b_lam_cell => 1
  | b_beta | b_op_beta | b_beta_cell => 2
  end.

Section Ranks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (brep : brep_name -> K) (rank : K -> nat).
Hypothesis brep_rank : forall b, rank (brep b) = kind_rank (b_kind b).

Local Notation tb := (tm_bound sig rank).
Local Notation yb := (ty_bound sig rank).
Local Notation cb := (ctx_bound sig rank).
Local Notation sb := (sub_bound sig rank).
Local Notation db := (data_bound sig rank).

Lemma lookup_sub_bound s i : tb (sub_lookup K s i) <= sb s.
Proof.
  induction s as [|s IH t]; cbn [sub_lookup]; [cbn; lia|].
  destruct (Nat.eqb i (sub_len K s)); simpl sub_bound; lia.
Qed.

Fixpoint tm_subst_bound (t : Tm K) s {struct t} : tb (subst_tm K t s) <= Nat.max (tb t) (sb s)
with compose_bound (r : Sub K) s {struct r} : sb (compose K r s) <= Nat.max (sb r) (sb s).
Proof.
  - destruct t as [i|D A r|k|k ix r]; cbn [subst_tm].
    + pose proof (lookup_sub_bound s i). simpl tm_bound. lia.
    + simpl tm_bound. pose proof (compose_bound r s). lia.
    + simpl tm_bound. lia.
    + simpl tm_bound. pose proof (compose_bound r s). lia.
  - destruct r as [|r t]; cbn [compose]; simpl sub_bound; [lia|].
    pose proof (compose_bound r s). pose proof (tm_subst_bound t s). lia.
Qed.

Lemma ty_subst_bound (A : Ty K) s : yb (subst_ty A s) <= Nat.max (yb A) (sb s).
Proof.
  induction A as [|A IH t u]; cbn [subst_ty]; simpl ty_bound; [lia|].
  pose proof (tm_subst_bound t s). pose proof (tm_subst_bound u s). lia.
Qed.

Lemma id_sub_bound n : sb (id_sub_n K n) = 0.
Proof. induction n as [|n IH]; [reflexivity|]. simpl id_sub_n. simpl sub_bound. rewrite IH. reflexivity. Qed.

Lemma extend_sub_bound (v : Sub K) n m : sb (extend_sub v n m) <= sb v.
Proof. induction m as [|m IH]; cbn [extend_sub]; [lia|]. simpl sub_bound. lia. Qed.

Lemma model_bound (P : Ctx K) q v E : sb (model P q v E) <= sb v.
Proof. apply extend_sub_bound. Qed.

Lemma instantiate_bound (P : Ctx K) q v E : cb (instantiate P q v E) <= Nat.max (cb P) (Nat.max (cb E) (sb v)).
Proof.
  induction E as [|E IH A]; cbn [instantiate]; [lia|].
  destruct (Nat.leb (len (extend E A)) q); [simpl ctx_bound; lia|].
  simpl ctx_bound. pose proof (ty_subst_bound A (extend_sub v (len P) (len E - q))).
  pose proof (extend_sub_bound v (len P) (len E - q)). lia.
Qed.

Lemma take_bound n (E : Ctx K) : cb (take n E) <= cb E.
Proof.
  induction E as [|E IH A]; cbn [take]; [lia|].
  destruct (Nat.leb (len (extend E A)) n); simpl ctx_bound; lia.
Qed.

Lemma lookup_ctx_bound (E : Ctx K) i A : lookup E i = Some A -> yb A <= cb E.
Proof.
  induction E as [|E IH B]; cbn [lookup]; [discriminate|].
  destruct (Nat.eqb i (len E)); [intros [= <-]|intros found; specialize (IH found)]; simpl ctx_bound; lia.
Qed.

Lemma comp_bound (a b f c g : Tm K) : tb (comp a b f c g) <= Nat.max (tb a) (Nat.max (tb b) (Nat.max (tb f) (Nat.max (tb c) (tb g)))).
Proof. unfold comp, composition. simpl tm_bound. lia. Qed.

Lemma whisker_bound (a b f g al c h : Tm K) : tb (whisker a b f g al c h) <=
  Nat.max (tb a) (Nat.max (tb b) (Nat.max (tb f) (Nat.max (tb g) (Nat.max (tb al) (Nat.max (tb c) (tb h)))))).
Proof. unfold whisker, comp, composition. simpl tm_bound. lia. Qed.

Lemma forall_bound E ms q i s : tb (forall_at brep E ms q i s) = Nat.max (sb s) (S (cb E)).
Proof. unfold forall_at. simpl tm_bound. rewrite brep_rank. cbn. lia. Qed.

Lemma leg_bound E ms q i s : tb (leg_at brep E ms q i s) = Nat.max (sb s) (S (S (cb E))).
Proof. unfold leg_at. simpl tm_bound. rewrite brep_rank. cbn. lia. Qed.

Lemma op_parts_bound P q v E ms d W c k : op_parts brep P q v E ms d = Some (W, c, k) ->
  tb W <= S (Nat.max (cb E) (sb v)) /\ tb c <= S (S (Nat.max (cb E) (sb v))).
Proof.
  unfold op_parts. destruct (negb (Nat.leb q d)); [discriminate|].
  destruct (lookup E d) as [A|] eqn:found; [|discriminate].
  pose proof (lookup_ctx_bound E d A found) as entry.
  destruct A as [|B src tgt]; [discriminate|]. destruct B; [|discriminate].
  assert (src_small : tb src <= cb E).
  { change (yb (arr star src tgt)) with (Nat.max (yb star) (Nat.max (tb src) (tb tgt))) in entry. lia. }
  clear entry.
  destruct tgt as [n| | |]; try (destruct src; discriminate).
  assert (sub_term : forall t, tb t <= cb E -> tb (subst_tm K t v) <= Nat.max (cb E) (sb v)).
  { intros t small. pose proof (tm_subst_bound t v). lia. }
  destruct src as [j|D0 A0 r0|k0|k0 ix0 r0]; [destruct (sort_at q E j)|..]; intros [= <- <- <-].
  - rewrite forall_bound. split; [lia|].
    pose proof (comp_bound (forall_at brep E ms q j v) (var (len P + (j - q)))
      (leg_at brep E ms q j (model P q v E)) (var (len P + (n - q))) (var (len P + (d - q)))).
    rewrite forall_bound, leg_bound in *. pose proof (model_bound P q v E). simpl tm_bound in *. lia.
  - pose proof (lookup_sub_bound v j). simpl tm_bound. split; lia.
  - pose proof (sub_term (coh D0 A0 r0) src_small). cbn [subst_tm] in *. split; [lia|simpl tm_bound; lia].
  - simpl tm_bound. split; lia.
  - pose proof (sub_term (former k0 ix0 r0) src_small). cbn [subst_tm] in *. split; [lia|simpl tm_bound; lia].
Qed.

Lemma forall_le E ms q i s n : sb s <= n -> S (cb E) <= n -> tb (forall_at brep E ms q i s) <= n.
Proof. rewrite forall_bound. lia. Qed.
Lemma leg_le E ms q i s n : sb s <= n -> S (S (cb E)) <= n -> tb (leg_at brep E ms q i s) <= n.
Proof. rewrite leg_bound. lia. Qed.
Lemma comp_le (a b f c g : Tm K) n : tb a <= n -> tb b <= n -> tb f <= n -> tb c <= n -> tb g <= n ->
  tb (comp a b f c g) <= n.
Proof. pose proof (comp_bound a b f c g). lia. Qed.
Lemma whisker_le (a b f g al c h : Tm K) n : tb a <= n -> tb b <= n -> tb f <= n -> tb g <= n -> tb al <= n ->
  tb c <= n -> tb h <= n -> tb (whisker a b f g al c h) <= n.
Proof. pose proof (whisker_bound a b f g al c h). lia. Qed.
Lemma instantiate_le (P : Ctx K) q v E n : cb P <= n -> cb E <= n -> sb v <= n -> cb (instantiate P q v E) <= n.
Proof. pose proof (instantiate_bound P q v E). lia. Qed.
Lemma take_le m (E : Ctx K) n : cb E <= n -> cb (take m E) <= n.
Proof. pose proof (take_bound m E). lia. Qed.
Lemma model_le (P : Ctx K) q v E n : sb v <= n -> sb (model P q v E) <= n.
Proof. pose proof (model_bound P q v E). lia. Qed.
Lemma id_le m n : sb (id_sub_n K m) <= n.
Proof. rewrite id_sub_bound. lia. Qed.
Lemma var_le j n : tb (var j) <= n.
Proof. cbn. lia. Qed.
Lemma brep_le b ix s n : sb s <= n -> S (kind_rank (b_kind b) + db ix) <= n -> tb (former (brep b) ix s) <= n.
Proof. intros. simpl tm_bound. rewrite brep_rank. lia. Qed.

Lemma yb_star : yb star = 0. Proof. reflexivity. Qed.
Lemma yb_arr B t u : yb (arr B t u) = Nat.max (yb B) (Nat.max (tb t) (tb u)). Proof. reflexivity. Qed.
Lemma cb_empty : cb empty = 0. Proof. reflexivity. Qed.
Lemma cb_extend G A : cb (extend G A) = Nat.max (cb G) (yb A). Proof. reflexivity. Qed.
Lemma db_nil : db d_nil = 0. Proof. reflexivity. Qed.
Lemma db_ctx G ms rest : db (d_ctx G ms rest) = Nat.max (cb G) (db rest). Proof. reflexivity. Qed.
Lemma db_tm t rest : db (d_tm t rest) = Nat.max (tb t) (db rest). Proof. reflexivity. Qed.
Lemma db_sub s rest : db (d_sub s rest) = Nat.max (sb s) (db rest). Proof. reflexivity. Qed.

Ltac le_solve :=
  repeat match goal with
  | |- Nat.max _ _ <= _ => apply Nat.max_lub
  | |- tb (forall_at brep _ _ _ _ _) <= _ => apply forall_le
  | |- tb (leg_at brep _ _ _ _ _) <= _ => apply leg_le
  | |- tb (comp _ _ _ _ _) <= _ => apply comp_le
  | |- tb (whisker _ _ _ _ _ _ _) <= _ => apply whisker_le
  | |- tb (former (brep _) _ _) <= _ => apply brep_le
  | |- tb (var _) <= _ => apply var_le
  | |- cb (instantiate _ _ _ _) <= _ => apply instantiate_le
  | |- cb (take _ _) <= _ => apply take_le
  | |- sb (model _ _ _ _) <= _ => apply model_le
  | |- sb (id_sub_n K _) <= _ => apply id_le
  | |- yb (arr _ _ _) <= _ => rewrite yb_arr
  | |- yb star <= _ => apply Nat.le_0_l
  end.

Theorem brep_ranked b ix r : brep_rule brep b ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (brep b) + db ix.
Proof.
  rewrite brep_rank. destruct b as [kind p q i]. unfold brep_rule. cbn [b_kind b_p b_q b_i kind_rank].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x eqn:?
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; cbn [kind_rank].
  all: repeat match goal with H : op_parts _ _ _ _ _ _ _ = Some (_, _, _) |- _ =>
         apply op_parts_bound in H; destruct H end.
  all: intros h here; unfold plain_rule in here; cbn [premises app In] in here;
    repeat destruct here as [<-|here]; try contradiction.
  all: cbn [premise_bound]; rewrite ?yb_arr, ?yb_star; le_solve;
    repeat rewrite ?db_ctx, ?db_tm, ?db_sub, ?db_nil; cbn [b_kind kind_rank]; lia.
Qed.
End Ranks.
