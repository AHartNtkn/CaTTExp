From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith DesHeads GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Fuel DesArity Kernel.Brep Kernel.BrepFuel Kernel.Full.
Import ListNotations.

(* FULL's rules are ranked (Kernel/Fuel.v): each premise is bounded by the
   kind's rank plus the bound of the index. A premise mentions Full and ι
   (rank 0 and 1) at a part of the index, ⟨h⟩ (rank 1) inside ε, and the lift
   (rank 2) inside E. *)
Definition full_rank (k : full_kind) : nat :=
  match k with
  | f_form => 0
  | f_iota | f_intro => 1
  | f_eps | f_lift => 2
  | f_lift_cmp => 3
  end.

Section Ranks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (full : full_name -> K) (is_top : Tm K -> bool) (rank : K -> nat).
Hypothesis rank_full : forall n, rank (full n) = full_rank (f_kind n).

Local Notation tb := (tm_bound sig rank).
Local Notation yb := (ty_bound sig rank).
Local Notation cb := (ctx_bound sig rank).
Local Notation sb := (sub_bound sig rank).
Local Notation db := (data_bound sig rank).

Lemma full_le k ms ix s n : sb s <= n -> S (full_rank k + db ix) <= n -> tb (former (full (mk_full k ms)) ix s) <= n.
Proof. intros. simpl tm_bound. rewrite rank_full. cbn [f_kind]. lia. Qed.
Lemma subst_le t s n : tb t <= n -> sb s <= n -> tb (subst_tm K t s) <= n.
Proof. pose proof (tm_subst_bound sig rank t s). lia. Qed.
Lemma subst_ty_le A s n : yb A <= n -> sb s <= n -> yb (subst_ty A s) <= n.
Proof. pose proof (ty_subst_bound sig rank A s). lia. Qed.
Lemma ext_le s t n : sb s <= n -> tb t <= n -> sb (sub_extend s t) <= n.
Proof. intros. simpl sub_bound. lia. Qed.
Lemma extend_le G A n : cb G <= n -> yb A <= n -> cb (extend G A) <= n.
Proof. intros. simpl ctx_bound. lia. Qed.

Lemma db_ty A rest : db (d_ty A rest) = Nat.max (yb A) (db rest). Proof. reflexivity. Qed.

Ltac le_solve :=
  repeat match goal with
  | |- Nat.max _ _ <= _ => apply Nat.max_lub
  | |- tb (comp _ _ _ _ _) <= _ => apply comp_le
  | |- tb (former (full _) _ _) <= _ => apply full_le
  | |- tb (var _) <= _ => apply var_le
  | |- tb (subst_tm K _ _) <= _ => apply subst_le
  | |- yb (subst_ty _ _) <= _ => apply subst_ty_le
  | |- sb (sub_extend _ _) <= _ => apply ext_le
  | |- cb (extend _ _) <= _ => apply extend_le
  | |- sb (id_sub_n K _) <= _ => apply id_le
  | |- yb (arr _ _ _) <= _ => rewrite yb_arr
  | |- yb star <= _ => apply Nat.le_0_l
  | |- tb (whisk _ _ _ _ _ _ _) <= _ => apply whisk_le
  | |- yb (whisk_ty _ _ _ _ _ _ _) <= _ => apply whisk_ty_le
  | |- yb (cell_ty _ _ _ _) <= _ => apply cell_ty_le
  | |- tb (sub_lookup K _ _) <= _ => apply lookup_le
  end.

Theorem full_ranked n ix r : full_rule full is_top n ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (full n) + db ix.
Proof.
  rewrite rank_full. destruct n as [kind ms]. unfold full_rule. cbn [f_kind f_marks].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x eqn:?
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; cbn [full_rank].
  all: intros h here; unfold plain_rule in here; cbn [premises app In] in here;
    rewrite ?in_app_iff in here; cbn [In] in here;
    repeat match type of here with _ \/ _ => destruct here as [here|here] end; try contradiction;
    try subst h.
  all: try (eapply cell_premises_bound; [exact here|..]).
  all: unfold full_at, iota_at, at_head, point_of, full_ix, over_ix in *.
  all: cbn [premise_bound]; rewrite ?yb_arr, ?yb_star; le_solve;
    repeat rewrite ?db_ctx, ?db_tm, ?db_sub, ?db_nil, ?db_ty; cbn [full_rank f_kind]; try lia.
Qed.
End Ranks.
