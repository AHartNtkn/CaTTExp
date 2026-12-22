From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith DesHeads GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Fuel DesArity Kernel.Brep Kernel.BrepFuel Kernel.GAbs.
Import ListNotations.

(* (G-abs)'s rules are ranked (Kernel/Fuel.v). ⊤, the fibre and its leg
   cost at most [extra] above their arguments; abs and the lift are at rank
   [extra], and β and E, which mention them, one above. *)
Definition gabs_rank (k : gabs_kind) : nat :=
  match k with a_abs | a_lift => 0 | a_beta | a_lift_cmp => 1 end.

Section Ranks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (gabs : gabs_kind -> K) (top : Tm K) (fibre leg : Tm K -> Tm K -> Tm K -> Tm K -> Tm K)
  (rank : K -> nat) (extra : nat).

Local Notation tb := (tm_bound sig rank).
Local Notation yb := (ty_bound sig rank).
Local Notation cb := (ctx_bound sig rank).
Local Notation sb := (sub_bound sig rank).
Local Notation db := (data_bound sig rank).

Hypothesis rank_gabs : forall k, rank (gabs k) = extra + gabs_rank k.
Hypothesis top_le : tb top <= extra.
Hypothesis fibre_le : forall G Y q g n, tb G <= n -> tb Y <= n -> tb q <= n -> tb g <= n -> tb (fibre G Y q g) <= extra + n.
Hypothesis leg_le : forall G Y q g n, tb G <= n -> tb Y <= n -> tb q <= n -> tb g <= n -> tb (leg G Y q g) <= extra + n.

Lemma gabs_le k ix s n : sb s <= n -> S (extra + gabs_rank k + db ix) <= n -> tb (former (gabs k) ix s) <= n.
Proof. intros. simpl tm_bound. rewrite rank_gabs. lia. Qed.

Lemma ldisk_ty_bound n : yb (ldisk_ty (K:=K) n) = 0.
Proof. induction n as [|n IH]; [reflexivity|]. simpl ldisk_ty. rewrite yb_arr, IH. reflexivity. Qed.
Lemma ldisk_bound n : cb (ldisk (K:=K) n) = 0.
Proof.
  induction n as [|n IH]; [reflexivity|]. simpl ldisk. rewrite !cb_extend, IH.
  change (ldisk_ty (S n)) with (@arr K (ldisk_ty n) (var (lsrc n)) (var (n + n + 3))).
  rewrite yb_arr, !ldisk_ty_bound. reflexivity.
Qed.
Lemma llift_le m y n : tb y <= n -> sb (llift (K:=K) m y) <= n.
Proof.
  intros small. unfold llift. apply subs_le. apply Forall_app. split.
  - apply Forall_forall. intros t inside. apply in_map_iff in inside. destruct inside as [j [<- _]]. cbn. lia.
  - repeat constructor. exact small.
Qed.
Lemma lwty_bound n : yb (lwty (K:=K) n) = 0.
Proof.
  induction n as [|[|m] IH]; [reflexivity|reflexivity|].
  change (lwty (S (S m))) with (@arr K (subst_ty (lwty (S m)) (llift (S m) (var (S m + S m + 2))))
    (coh (ldisk (S m)) (lwty (S m)) (llift (S m) (var (S m + S m + 2))))
    (coh (ldisk (S m)) (lwty (S m)) (llift (S m) (var (S m + S m + 3))))).
  rewrite yb_arr, !tb_coh, ldisk_bound, IH.
  pose proof (ty_subst_bound sig rank (lwty (S m)) (llift (S m) (var (S m + S m + 2)))) as e. rewrite IH in e.
  pose proof (llift_le (S m) (var (S m + S m + 2)) 0 ltac:(cbn; lia)).
  pose proof (llift_le (S m) (var (S m + S m + 3)) 0 ltac:(cbn; lia)). lia.
Qed.
Lemma lwhisk_sub_le L (X h W U : Tm K) bnds y n : tb X <= n -> tb h <= n -> tb W <= n -> tb U <= n ->
  sb bnds <= n -> tb y <= n -> sb (lwhisk_sub L X h W U bnds y) <= n.
Proof.
  intros. unfold lwhisk_sub. apply sub_app_le; [apply sub_app_le; [|apply sub_firstn_le; assumption]|];
    apply subs_le; repeat constructor; assumption.
Qed.
Lemma lwhisk_le L (X h W U : Tm K) bnds y n : tb X <= n -> tb h <= n -> tb W <= n -> tb U <= n ->
  sb bnds <= n -> tb y <= n -> tb (lwhisk L X h W U bnds y) <= n.
Proof.
  intros. unfold lwhisk. rewrite tb_coh, ldisk_bound, lwty_bound.
  pose proof (lwhisk_sub_le L X h W U bnds y n). lia.
Qed.
Lemma lwhisk_ty_le L (X h W U : Tm K) bnds y n : tb X <= n -> tb h <= n -> tb W <= n -> tb U <= n ->
  sb bnds <= n -> tb y <= n -> yb (lwhisk_ty L X h W U bnds y) <= n.
Proof.
  intros. unfold lwhisk_ty. pose proof (ty_subst_bound sig rank (lwty L) (lwhisk_sub L X h W U bnds y)).
  rewrite lwty_bound in *. pose proof (lwhisk_sub_le L X h W U bnds y n). lia.
Qed.

Ltac le_solve :=
  repeat match goal with
  | |- Nat.max _ _ <= _ => apply Nat.max_lub
  | |- tb (comp _ _ _ _ _) <= _ => apply comp_le
  | |- tb (former (gabs _) _ _) <= _ => apply gabs_le
  | |- tb (fibre _ _ _ _) <= extra + ?r + ?D => apply (Nat.le_trans _ (extra + D)); [apply fibre_le|lia]
  | |- tb (leg _ _ _ _) <= extra + ?r + ?D => apply (Nat.le_trans _ (extra + D)); [apply leg_le|lia]
  | |- tb top <= _ => eapply Nat.le_trans; [exact top_le|lia]
  | |- tb (var _) <= _ => apply var_le
  | |- sb (id_sub_n K _) <= _ => apply id_le
  | |- cb (extend _ _) <= _ => rewrite cb_extend
  | |- yb (arr _ _ _) <= _ => rewrite yb_arr
  | |- yb star <= _ => apply Nat.le_0_l
  | |- tb (lwhisk _ _ _ _ _ _ _) <= _ => apply lwhisk_le
  | |- yb (lwhisk_ty _ _ _ _ _ _ _) <= _ => apply lwhisk_ty_le
  | |- yb (cell_ty _ _ _ _) <= _ => apply cell_ty_le
  | |- tb (sub_lookup K _ _) <= _ => apply lookup_le
  end.

Theorem gabs_ranked k ix r : gabs_rule gabs top fibre leg k ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (gabs k) + db ix.
Proof.
  rewrite rank_gabs. unfold gabs_rule.
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x eqn:?
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; cbn [gabs_rank].
  all: intros h here; unfold plain_rule, base_premises, point_ctx in here; cbn [premises app In] in here;
    rewrite ?in_app_iff in here; cbn [In] in here;
    repeat match type of here with _ \/ _ => destruct here as [here|here] end; try contradiction;
    try subst h.
  all: try (eapply cell_premises_bound; [exact here|..]).
  all: unfold at_head, point_ctx in *.
  all: cbn [premise_bound]; rewrite ?yb_arr, ?yb_star; le_solve;
    repeat rewrite ?db_ctx, ?db_tm, ?db_sub, ?db_nil; cbn [gabs_rank]; try lia.
Qed.
End Ranks.
