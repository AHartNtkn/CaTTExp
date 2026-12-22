From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith DesHeads GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Fuel DesArity Kernel.Brep Kernel.BrepFuel Kernel.Full Kernel.FullFuel Kernel.Sub.
Import ListNotations.

(* SUB's rules are ranked (Kernel/Fuel.v). Sub has rank 0, ι and ⟨h⟩ 1,
   ε and (SUB-cons) 2, the comparison 3. *)
Definition sub_rank (k : sub_kind) : nat :=
  match k with
  | s_form => 0
  | s_iota | s_intro => 1
  | s_eps | s_cons => 2
  | s_cons_cmp => 3
  end.

Section Ranks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (sub : sub_name -> K) (is_top : Tm K -> bool) (rank : K -> nat).
Hypothesis rank_sub : forall n, rank (sub n) = sub_rank (s_kind n).

Local Notation tb := (tm_bound sig rank).
Local Notation yb := (ty_bound sig rank).
Local Notation cb := (ctx_bound sig rank).
Local Notation sb := (sub_bound sig rank).
Local Notation db := (data_bound sig rank).

Lemma sub_le k ls tl ix s n : sb s <= n -> S (sub_rank k + db ix) <= n -> tb (sub_head sub k ls tl ix s) <= n.
Proof. intros. unfold sub_head. simpl tm_bound. rewrite rank_sub. cbn [s_kind]. lia. Qed.
Lemma gen_le p i n : sb (gen_bnds (K:=K) p i) <= n.
Proof.
  unfold gen_bnds. apply subs_le. apply Forall_forall. intros t inside.
  apply in_map_iff in inside as (j & <- & _). cbn. lia.
Qed.
Lemma disk_bd_le P (D W : Tm K) p i n : cb P <= n -> tb D <= n -> tb W <= n -> cb (disk_bd P D W p i) <= n.
Proof.
  intros. induction i as [|i IH]; [assumption|]. cbn [disk_bd]. simpl ctx_bound.
  pose proof (cell_ty_le sig rank D W (gen_bnds p i) i n ltac:(assumption) ltac:(assumption) (gen_le p i n)). lia.
Qed.
Lemma disk_over_le P (D W : Tm K) j n : cb P <= n -> tb D <= n -> tb W <= n -> cb (disk_over P D W j) <= n.
Proof.
  intros. unfold disk_over. simpl ctx_bound. pose proof (disk_bd_le P D W (len P) j n).
  pose proof (cell_ty_le sig rank D W (gen_bnds (len P) j) j n ltac:(assumption) ltac:(assumption) (gen_le _ j n)). lia.
Qed.
Lemma level_premises_bound ix P ns (T W X h : Tm K) j ls n hp : In hp (level_premises P ns T W X h j ls) ->
  cb P <= n -> tb T <= n -> tb W <= n -> tb X <= n -> tb h <= n -> premise_bound sig rank ix hp <= n.
Proof.
  revert j. induction ls as [|ms ls IH]; intros j inside; [contradiction|].
  destruct inside as [<-|inside]; [|exact (IH (S j) inside)].
  intros. unfold level_premise. cbn [premise_bound]. apply Nat.max_lub; [now apply disk_over_le|].
  apply whisk_le; try assumption; [apply gen_le|apply var_le].
Qed.
Lemma tail_premises_bound ix P ns (W X h : Tm K) m tl n hp : In hp (tail_premises P ns W X h m tl) ->
  cb P <= n -> tb W <= n -> tb X <= n -> tb h <= n -> premise_bound sig rank ix hp <= n.
Proof.
  destruct tl as [|x tl]; [intros []|]. intros [<-|[]]. intros. cbn [premise_bound].
  apply Nat.max_lub; [apply disk_over_le; try assumption; [simpl ctx_bound; lia|apply var_le]|].
  apply whisk_le; try assumption; [apply var_le|apply gen_le|apply var_le].
Qed.

Ltac le_solve :=
  repeat match goal with
  | |- Nat.max _ _ <= _ => apply Nat.max_lub
  | |- tb (comp _ _ _ _ _) <= _ => apply comp_le
  | |- tb (sub_head _ _ _ _ _ _) <= _ => apply sub_le
  | |- tb (former (sub _) _ _) <= _ => apply sub_le
  | |- tb (var _) <= _ => apply var_le
  | |- tb (subst_tm K _ _) <= _ => apply subst_le
  | |- sb (id_sub_n K _) <= _ => apply id_le
  | |- yb (arr _ _ _) <= _ => rewrite yb_arr
  | |- yb star <= _ => apply Nat.le_0_l
  | |- tb (whisk _ _ _ _ _ _ _) <= _ => apply whisk_le
  | |- yb (whisk_ty _ _ _ _ _ _ _) <= _ => apply whisk_ty_le
  | |- yb (cell_ty _ _ _ _) <= _ => apply cell_ty_le
  | |- tb (sub_lookup K _ _) <= _ => apply lookup_le
  end.

Theorem sub_ranked n ix r : sub_rule sub is_top n ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (sub n) + db ix.
Proof.
  rewrite rank_sub. destruct n as [kind ls tl]. unfold sub_rule. cbn [s_kind s_levels s_tail].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x eqn:?
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; cbn [sub_rank].
  all: intros h here; unfold plain_rule in here; cbn [premises app In] in here;
    rewrite ?in_app_iff in here; cbn [In] in here;
    repeat match type of here with _ \/ _ => destruct here as [here|here] end; try contradiction;
    try subst h.
  all: try (eapply cell_premises_bound; [exact here|..]).
  all: try (eapply level_premises_bound; [exact here|..]).
  all: try (eapply tail_premises_bound; [exact here|..]).
  all: unfold sub_ix, sub_over in *.
  all: cbn [premise_bound]; rewrite ?yb_arr, ?yb_star; le_solve;
    repeat rewrite ?db_ctx, ?db_tm, ?db_sub, ?db_nil, ?db_ty; cbn [sub_rank s_kind]; try lia.
Qed.
End Ranks.
