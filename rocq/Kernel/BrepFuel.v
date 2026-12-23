From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith DesHeads GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Fuel DesArity Kernel.Brep.
Import ListNotations.

(* BREP's rules are ranked (Kernel/Fuel.v): each premise is bounded by the
   kind's rank plus the bound of the index. *)
Definition kind_rank (k : brep_kind) : nat :=
  match k with
  | b_all => 0
  | b_leg | b_lam | b_op | b_lam_cell | b_lam_hi | b_op_fix => 1
  | b_beta | b_op_beta | b_beta_cell | b_beta_hi | b_op_fix_beta => 2
  end.

Section Ranks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (brep : brep_name -> K) (eqk : K -> K -> bool) (rank : K -> nat).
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
  unfold op_parts. destruct (negb (Nat.leb q d && target_sort q E d)); [discriminate|].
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

Lemma fix_parts_bound P q v E ms d W c T : fix_parts brep P q v E ms d = Some (W, c, T) ->
  tb W <= S (Nat.max (cb E) (sb v)) /\ tb c <= S (S (Nat.max (cb E) (sb v))) /\ tb T <= sb v.
Proof.
  unfold fix_parts. destruct (negb (Nat.leb q d)); [discriminate|].
  destruct (lookup E d) as [[|[|] [j| | |] [t| | |]]|]; try discriminate.
  destruct (sort_at q E j && Nat.ltb t q); [|discriminate]. intros [= <- <- <-].
  pose proof (lookup_sub_bound v t).
  pose proof (comp_bound (forall_at brep E ms q j v) (var (len P + (j - q)))
    (leg_at brep E ms q j (model P q v E)) (sub_lookup K v t) (var (len P + (d - q)))).
  rewrite forall_bound, leg_bound in *. pose proof (model_bound P q v E). simpl tm_bound in *. lia.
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

(* Bounds for the higher-cell rules: the whiskering coherences are built from
   variables, so only the arguments count. *)
Lemma disk_ty_bound n : yb (disk_ty n) = 0.
Proof. induction n as [|n IH]; [reflexivity|]. simpl disk_ty. rewrite yb_arr, IH. reflexivity. Qed.
Lemma disk_bound n : cb (disk n) = 0.
Proof.
  induction n as [|n IH]; [reflexivity|]. simpl disk. rewrite !cb_extend, IH. change (disk_ty (S n)) with (arr (disk_ty n) (var (n + n)) (var (S (n + n)))).
  rewrite yb_arr, !disk_ty_bound. reflexivity.
Qed.
Lemma wctx_bound n : cb (wctx n) = 0.
Proof. unfold wctx. rewrite !cb_extend, disk_bound, yb_arr. reflexivity. Qed.
Lemma fold_subs_le (ts : list (Tm K)) s n : sb s <= n -> Forall (fun t => tb t <= n) ts ->
  sb (fold_left (@sub_extend K) ts s) <= n.
Proof.
  revert s. induction ts as [|t ts IH]; intros s small all; [exact small|].
  inversion all as [|? ? first rest]; subst. cbn [fold_left]. apply IH; [|exact rest].
  simpl sub_bound. lia.
Qed.
Lemma subs_le (ts : list (Tm K)) n : Forall (fun t => tb t <= n) ts -> sb (subs ts) <= n.
Proof. apply fold_subs_le. cbn. lia. Qed.
Lemma lift_sub_le m y n : tb y <= n -> sb (lift_sub m y) <= n.
Proof.
  intros small. unfold lift_sub. apply subs_le. apply Forall_app. split.
  - apply Forall_forall. intros t inside. apply in_map_iff in inside. destruct inside as [j [<- _]]. cbn. lia.
  - repeat constructor; [exact small|cbn; lia|cbn; lia].
Qed.
Lemma tb_coh (D : Ctx K) A r : tb (coh D A r) = Nat.max (cb D) (Nat.max (yb A) (sb r)). Proof. reflexivity. Qed.
Lemma wty_bound n : yb (wty n) = 0.
Proof.
  induction n as [|[|m] IH]; [reflexivity|reflexivity|].
  change (wty (S (S m))) with (arr (K:=K) (subst_ty (wty (S m)) (lift_sub (S m) (var (S m + S m))))
    (coh (wctx (S m)) (wty (S m)) (lift_sub (S m) (var (S m + S m))))
    (coh (wctx (S m)) (wty (S m)) (lift_sub (S m) (var (S (S m + S m)))))).
  rewrite yb_arr, !tb_coh, wctx_bound, IH.
  pose proof (ty_subst_bound (wty (S m)) (lift_sub (S m) (var (S m + S m)))) as e. rewrite IH in e.
  pose proof (lift_sub_le (S m) (var (S m + S m)) 0 ltac:(cbn; lia)).
  pose proof (lift_sub_le (S m) (var (S (S m + S m))) 0 ltac:(cbn; lia)). lia.
Qed.
Lemma sub_app_le (s t : Sub K) n : sb s <= n -> sb t <= n -> sb (sub_app s t) <= n.
Proof. induction t as [|t IH u]; intros; [assumption|]. simpl sub_app. simpl sub_bound in *. lia. Qed.
Lemma sub_firstn_le m (s : Sub K) n : sb s <= n -> sb (sub_firstn m s) <= n.
Proof.
  induction s as [|s IH u]; intros small; [assumption|].
  change (sub_firstn m (sub_extend s u)) with (if Nat.leb (S (sub_len K s)) m then sub_extend s u else sub_firstn m s).
  destruct (Nat.leb (S (sub_len K s)) m); [assumption|]. apply IH. simpl sub_bound in small. lia.
Qed.
Lemma whisk_args_le L (W U : Tm K) bnds y X h n : tb W <= n -> tb U <= n -> sb bnds <= n -> tb y <= n ->
  tb X <= n -> tb h <= n ->
  sb (sub_app (sub_app (subs [W; U]) (sub_firstn (L + L - 2) bnds)) (subs [y; X; h])) <= n.
Proof.
  intros. apply sub_app_le; [apply sub_app_le; [|apply sub_firstn_le; assumption]|];
    apply subs_le; repeat constructor; assumption.
Qed.
Lemma whisk_le L (W U : Tm K) bnds y X h n : tb W <= n -> tb U <= n -> sb bnds <= n -> tb y <= n ->
  tb X <= n -> tb h <= n -> tb (whisk L W U bnds y X h) <= n.
Proof.
  intros. unfold whisk. rewrite tb_coh, wctx_bound, wty_bound.
  pose proof (whisk_args_le L W U bnds y X h n). lia.
Qed.
Lemma whisk_ty_le L (W U : Tm K) bnds y X h n : tb W <= n -> tb U <= n -> sb bnds <= n -> tb y <= n ->
  tb X <= n -> tb h <= n -> yb (whisk_ty L W U bnds y X h) <= n.
Proof.
  intros. unfold whisk_ty.
  pose proof (ty_subst_bound (wty L) (sub_app (sub_app (subs [W; U]) (sub_firstn (L + L - 2) bnds)) (subs [y; X; h]))).
  rewrite wty_bound in *. pose proof (whisk_args_le L W U bnds y X h n). lia.
Qed.
Lemma lookup_le (s : Sub K) j n : sb s <= n -> tb (sub_lookup K s j) <= n.
Proof. pose proof (lookup_sub_bound s j). lia. Qed.
Lemma cell_ty_le (W U : Tm K) bnds m n : tb W <= n -> tb U <= n -> sb bnds <= n -> yb (cell_ty W U bnds m) <= n.
Proof.
  intros. induction m as [|m IH]; simpl cell_ty; rewrite yb_arr; [cbn [ty_bound]; lia|].
  pose proof (lookup_le bnds (m + m) n). pose proof (lookup_le bnds (S (m + m)) n). lia.
Qed.
Lemma cell_premises_bound ix P ns (W U : Tm K) bnds m n h : In h (cell_premises P ns W U bnds m) ->
  cb P <= n -> tb W <= n -> tb U <= n -> sb bnds <= n -> premise_bound sig rank ix h <= n.
Proof.
  intros inside. induction m as [|m IH]; [contradiction|]. simpl cell_premises in inside.
  apply in_app_or in inside. destruct inside as [inside|inside]; [exact (IH inside)|].
  intros. pose proof (cell_ty_le W U bnds m n). pose proof (lookup_le bnds (m + m) n).
  pose proof (lookup_le bnds (S (m + m)) n).
  destruct inside as [<-|[<-|[]]]; cbn [premise_bound]; lia.
Qed.

Lemma base_part_le q E (Sx s : Tm K) : tb (base_part q E Sx s) <= tb s.
Proof.
  unfold base_part. destruct Sx as [j| | |]; try lia.
  destruct s as [|D A [|r t]| |]; try lia. destruct (sort_base q E j); [|lia].
  simpl tm_bound. lia.
Qed.
Lemma base_cell_le q E (Sx t : Tm K) : tb (base_cell q E Sx t) <= tb t.
Proof.
  unfold base_cell. destruct Sx as [j| | |]; try lia. destruct (sort_base q E j); [|lia].
  unfold last_arg. destruct t as [|D A [|r tz]| |]; try lia. simpl tm_bound. lia.
Qed.
Lemma base_premises_bound q E ms ix h : In h (base_premises q E ms) -> premise_bound sig rank ix h <= cb E.
Proof.
  unfold base_premises. intros [here|here]%in_app_or.
  2: { apply in_flat_map in here as [[i m] [_ inside]]. cbv beta iota in inside.
       destruct m; try contradiction. destruct (cell_base q E i) as [x|] eqn:cb; [|contradiction].
       destruct x as [[[[[[[Sx T] B] ia] ib] ab] bb] beta]. destruct inside as [<-|[]].
       cbn [premise_bound]. apply Nat.max_lub; [apply take_le; lia|].
       revert cb. unfold cell_base. destruct (negb _); [discriminate|].
       destruct (lookup E i) as [[|[|[|] ? ?] [| | |] [| | |]]|]; try discriminate.
       destruct (lookup E (S i)) as [C|] eqn:fc; [|discriminate].
       pose proof (lookup_ctx_bound E (S i) C fc) as cbd. destruct C as [|? ? sc]; [discriminate|].
       destruct (negb (source_ok q E _) || unbased q E _); [discriminate|].
       destruct (at_base q E _) as [[|]|]; try discriminate.
       destruct (op_base q E _) as [[[[? ?] ?] ?]|]; [|discriminate].
       destruct (op_base q E _) as [[[[? ?] ?] ?]|]; [|discriminate].
       intros [= _ _ _ _ _ _ _ <-]. rewrite !yb_arr in cbd.
       assert (tb (last_arg sc) <= tb sc).
       { unfold last_arg. destruct sc as [|D A [|r tz]| |]; try lia. simpl tm_bound. lia. }
       pose proof (base_cell_le q E t (last_arg sc)). lia. }
  revert here. intros [[i m] [_ inside]]%in_flat_map. cbv beta iota in inside.
  destruct m; try contradiction. destruct (op_base q E i) as [[[[Sx T] B] d]|] eqn:ob; [|contradiction].
  destruct (at_base q E Sx) as [[BS|]|]; try contradiction. destruct inside as [<-|[]].
  cbn [premise_bound]. apply Nat.max_lub; [apply take_le; lia|].
  revert ob. unfold op_base. destruct (_ || _); [discriminate|].
  destruct (lookup E i) as [[|[|] ? ?]|]; try discriminate.
  destruct (lookup E (S i)) as [C|] eqn:fc; [|discriminate].
  pose proof (lookup_ctx_bound E (S i) C fc) as cbd.
  destruct C as [|[|[|] ? ?] ? sc]; try discriminate.
  destruct (at_base q E _) as [[|]|]; try discriminate. intros [= _ _ _ <-].
  match goal with |- tb (base_part _ _ ?X _) <= _ => pose proof (base_part_le q E X sc) end. rewrite !yb_arr in cbd. lia.
Qed.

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
  | |- tb (whisk _ _ _ _ _ _ _) <= _ => apply whisk_le
  | |- yb (whisk_ty _ _ _ _ _ _ _) <= _ => apply whisk_ty_le
  | |- yb (cell_ty _ _ _ _) <= _ => apply cell_ty_le
  | |- tb (sub_lookup K _ _) <= _ => apply lookup_le
  end.

Theorem brep_ranked b ix r : brep_rule brep eqk b ix = Some r ->
  forall h, In h (premises r) -> premise_bound sig rank ix h <= rank (brep b) + db ix.
Proof.
  rewrite brep_rank. destruct b as [kind p q i]. unfold brep_rule. cbn [b_kind b_p b_q b_i kind_rank].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x eqn:?
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; cbn [kind_rank].
  all: repeat match goal with H : op_parts _ _ _ _ _ _ _ = Some (_, _, _) |- _ =>
         apply op_parts_bound in H; destruct H end.
  all: repeat match goal with H : fix_parts _ _ _ _ _ _ _ = Some (_, _, _) |- _ =>
         apply fix_parts_bound in H; destruct H as [? [? ?]] end.
  all: intros h here; unfold plain_rule in here; cbn [premises app In] in here;
    rewrite ?in_app_iff in here; cbn [In] in here;
    repeat match type of here with _ \/ _ => destruct here as [here|here] end; try contradiction;
    try subst h.
  all: try (eapply cell_premises_bound; [exact here|..]).
  all: try (pose proof (base_premises_bound _ _ _ (d_ctx c m d_nil) _ here); rewrite db_ctx; lia).
  all: cbn [premise_bound]; rewrite ?yb_arr, ?yb_star; le_solve;
    repeat rewrite ?db_ctx, ?db_tm, ?db_sub, ?db_nil; cbn [b_kind kind_rank]; lia.
Qed.
End Ranks.
