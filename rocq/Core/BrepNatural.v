(* BREP does not see definitions: a row of Core/Brep.v computed from mapped
   data is the mapped row (Core/Definitions.v, [natural]), for a map that
   keeps coherences, the direction of arrows, and BREP's own formers. This is
   all that replaces Kernel/BrepNatural.v, since substitution is admissible for
   every table (Core/Subst.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Registry Core.Contract Core.ContractNatural Core.ContractTable Core.Brep.
Import ListNotations.

Section Natural.
Context {K : Type} (brep : brep_name -> K) (m : @table_map K K).
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis brep_image : forall b ix0 ix r, brep_rows brep b ix = Some r ->
  tm_image m (brep b) ix0 ix = Some (len (arity r), former (brep b) ix (ids (len (arity r)))).
Local Notation rows := (brep_rows brep).

Lemma m_arr A t u : map_ty m (arr A t u) = arr (map_ty m A) (map_tm m t) (map_tm m u).
Proof. cbn [map_ty]. now rewrite kept. Qed.
Lemma m_ext G A : map_ctx m (extend G A) = extend (map_ctx m G) (map_ty m A). Proof. reflexivity. Qed.
Lemma m_coh D A s : map_tm m (coh D A s) = coh (map_ctx m D) (map_ty m A) (map_sub m s).
Proof. apply to_coherence. Qed.

(* Variables and coherences, all the way down, go to themselves. *)
Lemma deep_fixed :
  (forall A, deep_ty A = true -> map_ty m A = A) /\ (forall t, deep_tm t = true -> map_tm m t = t) /\
  (forall G, deep_ctx G = true -> map_ctx m G = G) /\ (forall s, deep_sub s = true -> map_sub m s = s).
Proof.
  pose proof (syntax_data_ind K (fun A => deep_ty A = true -> map_ty m A = A) (fun t => deep_tm t = true -> map_tm m t = t)
    (fun G => deep_ctx G = true -> map_ctx m G = G) (fun s => deep_sub s = true -> map_sub m s = s) (fun _ => True)) as all.
  destruct all as [a [b [c [d _]]]]; [..|repeat split; assumption]; intros; gap_cases; cbn [deep_ty deep_tm deep_ctx deep_sub] in *;
    try discriminate; try exact I; parts; rewrite ?m_arr, ?m_coh; cbn [map_ctx map_sub map_tm map_ty]; f_equal; auto.
Qed.
Lemma deep_subst_all : (forall A : Ty K, True) /\
  (forall (t : Tm K) s, deep_tm t = true -> deep_sub s = true -> deep_tm (subst_tm t s) = true) /\
  (forall (r : Sub K) s, deep_sub r = true -> deep_sub s = true -> deep_sub (compose r s) = true).
Proof.
  apply syntax_ind; intros; cbn [deep_tm deep_sub subst_tm compose] in *; try discriminate; parts; rewrite ?andb_true_iff; auto.
  - revert H0. clear. induction s as [|s IH t]; cbn; [reflexivity|]. intros h. parts. destruct (Nat.eqb i (sub_len s)); auto.
Qed.
Lemma deep_subst_tm t s : deep_tm t = true -> deep_sub s = true -> @deep_tm K (subst_tm t s) = true.
Proof. apply deep_subst_all. Qed.
Lemma deep_subst_ty A s : deep_ty A = true -> deep_sub s = true -> @deep_ty K (subst_ty A s) = true.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn; intros; try discriminate; auto. parts.
  rewrite IH, !deep_subst_tm by auto. reflexivity.
Qed.

(* What positivity reads is kept. *)
Lemma uses_vars q : (forall A : Ty K, True) /\ (forall t : Tm K, uses_from q t = existsb (Nat.leb q) (tm_vars t)) /\
  (forall s : Sub K, sub_uses q s = existsb (Nat.leb q) (sub_vars s)).
Proof.
  apply syntax_ind; intros; cbn [uses_from sub_uses tm_vars sub_vars existsb]; auto.
  - now rewrite orb_false_r.
  - now rewrite existsb_app, H, H0.
Qed.
Lemma map_uses q t : uses_from q t = false -> uses_from q (map_tm m t) = false.
Proof.
  rewrite !(proj1 (proj2 (uses_vars q))). intros no. apply not_true_iff_false. intros yes. apply not_true_iff_false in no. apply no.
  apply existsb_exists in yes as [x [here e]]. apply existsb_exists. exists x. split; [exact (proj1 (map_vars m to_coherence) t x here)|exact e].
Qed.
Lemma map_lookup_star E i : lookup E i = Some star -> lookup (map_ctx m E) i = Some star.
Proof. intros e. now rewrite (map_lookup m E i star e). Qed.
Lemma map_sort_at q E i : sort_at q E i = true -> sort_at q (map_ctx m E) i = true.
Proof.
  unfold sort_at. intros h. parts. rewrite H. cbn. destruct (lookup E i) as [[]|] eqn:e; try discriminate. now rewrite (map_lookup_star E i e).
Qed.
Lemma map_sort_var q E t : sort_var q E t = true -> sort_var q (map_ctx m E) (map_tm m t) = true.
Proof. destruct t; cbn; try discriminate. apply map_sort_at. Qed.
Lemma map_source q E t : source_ok q E t = true -> source_ok q (map_ctx m E) (map_tm m t) = true.
Proof.
  unfold source_ok. intros h. apply orb_true_iff in h as [h|h]; [now rewrite map_sort_var|].
  apply negb_true_iff, map_uses in h. now rewrite h, orb_true_r.
Qed.
Lemma map_bottom A s t : bottom A = Some (s, t) -> bottom (map_ty m A) = Some (map_tm m s, map_tm m t).
Proof.
  induction A as [|B IH u v [|g]|B IH u v]; cbn [bottom]; try discriminate; [|destruct B; discriminate]. rewrite m_arr.
  destruct B as [|B' a b [|g']|B' a b]; cbn [bottom map_ty]; [now intros [= <- <-]|..]; try discriminate; try (intros e; destruct B'; discriminate e).
  rewrite kept. cbn [bottom]. intros e. specialize (IH e). rewrite m_arr in IH. exact IH.
Qed.
Lemma map_entry q E A : entry_ok q E A = true -> entry_ok q (map_ctx m E) (map_ty m A) = true.
Proof.
  unfold entry_ok. destruct A as [|B u v [|g]|]; try discriminate; [reflexivity|]. rewrite m_arr.
  destruct (bottom (arr B u v)) as [[s t]|] eqn:e; [|discriminate]. rewrite <- m_arr, (map_bottom _ _ _ e). intros h. parts.
  now rewrite map_source, map_sort_var.
Qed.
Lemma map_entries q E0 E : entries_ok q E0 E = true -> entries_ok q (map_ctx m E0) (map_ctx m E) = true.
Proof.
  induction E as [|E IH A]; [reflexivity|]. rewrite m_ext. cbn [entries_ok len]. rewrite map_len. destruct (Nat.leb (S (len E)) q); [reflexivity|].
  intros h. parts. now rewrite IH, map_entry.
Qed.
Lemma map_positive q E : positive q E = true -> positive q (map_ctx m E) = true.
Proof. unfold positive. intros h. parts. now rewrite map_len, H, map_entries. Qed.
Lemma map_declaration q i E : declaration q i E = true -> declaration q i (map_ctx m E) = true.
Proof. unfold declaration. intros h. parts. now rewrite map_positive, map_sort_at. Qed.

(* The index computations commute with the map. *)
Lemma map_extend_sub s n k : map_sub m (extend_sub s n k) = extend_sub (map_sub m s) n k.
Proof. induction k; cbn; congruence. Qed.
Lemma extend_sub_len (s : Sub K) n k : sub_len (extend_sub s n k) = sub_len s + k.
Proof. induction k; cbn; lia. Qed.
Lemma map_instantiate P q v E : map_ctx m (instantiate P q v E) = instantiate (map_ctx m P) q (map_sub m v) (map_ctx m E).
Proof.
  induction E as [|E IH A]; [reflexivity|]. rewrite m_ext. cbn [instantiate len]. rewrite !map_len. destruct (Nat.leb (S (len E)) q); [reflexivity|].
  rewrite m_ext, IH. f_equal. now rewrite map_subst, map_extend_sub.
Qed.
Lemma map_take n G : map_ctx m (take n G) = take n (map_ctx m G).
Proof. induction G as [|G IH A]; [reflexivity|]. rewrite m_ext. cbn [take len]. rewrite map_len. now destruct (Nat.leb (S (len G)) n). Qed.
Lemma take_len n (G : Ctx K) : n <= len G -> len (take n G) = n.
Proof.
  induction G as [|G IH A]; cbn [take len]; [lia|]. intros le. destruct (Nat.leb_spec (S (len G)) n); [cbn; lia|]. apply IH. lia.
Qed.
Lemma map_model P q v E : map_sub m (model P q v E) = model (map_ctx m P) q (map_sub m v) (map_ctx m E).
Proof. unfold model. now rewrite map_extend_sub, !map_len. Qed.
Lemma instantiate_len P q (v : Sub K) E : q <= len E -> len (instantiate P q v E) = len P + (len E - q).
Proof.
  induction E as [|E IH A]; cbn [instantiate len]; [lia|]. intros le. destruct (Nat.leb_spec (S (len E)) q); [lia|]. cbn [len].
  destruct (Nat.leb_spec q (len E)); [rewrite IH by lia; lia|lia].
Qed.

(* A former of BREP whose row exists goes to itself. *)
Lemma map_former b ix s r : rows b (map_data m ix) = Some r -> sub_len s = len (arity r) ->
  map_tm m (former (brep b) ix s) = former (brep b) (map_data m ix) (map_sub m s).
Proof.
  intros found length. change (map_tm m (former (brep b) ix s)) with (put_tm (tm_image m (brep b) ix (map_data m ix)) (map_sub m s)).
  rewrite (brep_image _ _ _ _ found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.
Lemma map_forall E q i s : declaration q i E = true -> sub_len s = q ->
  map_tm m (forall_at brep E q i s) = forall_at brep (map_ctx m E) q i (map_sub m s).
Proof.
  intros d l. unfold forall_at. erewrite map_former; [reflexivity|..].
  - change (map_data m (d_ctx E [] d_nil)) with (d_ctx (map_ctx m E) [] (@d_nil K)).
    unfold brep_rows. cbn [b_kind b_q b_i b_p]. rewrite (map_declaration _ _ _ d). reflexivity.
  - cbn [arity mk_row]. rewrite take_len; [lia|]. rewrite map_len. unfold declaration, positive in d. parts. now apply Nat.leb_le.
Qed.
Lemma map_leg E q i s : declaration q i E = true -> sub_len s = len E ->
  map_tm m (leg_at brep E q i s) = leg_at brep (map_ctx m E) q i (map_sub m s).
Proof.
  intros d l. unfold leg_at. erewrite map_former; [reflexivity|..].
  - change (map_data m (d_ctx E [] d_nil)) with (d_ctx (map_ctx m E) [] (@d_nil K)).
    unfold brep_rows. cbn [b_kind b_q b_i b_p]. rewrite (map_declaration _ _ _ d). reflexivity.
  - cbn [arity mk_row]. now rewrite map_len.
Qed.

(* The coherences go to themselves. *)
Lemma deep_disk_ty n : @deep_ty K (disk_ty n) = true. Proof. induction n; cbn; auto. now rewrite IHn. Qed.
Lemma deep_disk n : @deep_ctx K (disk n) = true. Proof. induction n; [reflexivity|]. cbn [disk deep_ctx]. now rewrite IHn, deep_disk_ty, (deep_disk_ty (S n)). Qed.
Lemma deep_subs ts : forallb (@deep_tm K) ts = true -> deep_sub (subs ts) = true.
Proof.
  unfold subs. intros all. enough (h : forall s, deep_sub s = true -> deep_sub (fold_left (@sub_extend K) ts s) = true) by (apply h; reflexivity).
  induction ts as [|t ts IH]; cbn in *; auto. intros s d. parts. apply IH; auto. cbn. now rewrite d, H.
Qed.
Lemma map_subs ts : map_sub m (subs ts) = subs (map (map_tm m) ts).
Proof.
  unfold subs. enough (h : forall s, map_sub m (fold_left (@sub_extend K) ts s) = fold_left (@sub_extend K) (map (map_tm m) ts) (map_sub m s)) by apply h.
  induction ts as [|t ts IH]; intros s; [reflexivity|]. cbn [fold_left map]. now rewrite IH.
Qed.
Lemma deep_lift_sub k y : deep_tm y = true -> @deep_sub K (lift_sub k y) = true.
Proof.
  intros d. unfold lift_sub. apply deep_subs. apply forallb_forall. intros x h. apply in_app_iff in h as [h|h].
  - apply in_map_iff in h as [i [<- _]]. reflexivity.
  - destruct h as [<-|[<-|[<-|[]]]]; auto.
Qed.
Lemma deep_wty n : @deep_ty K (wty n) = true /\ @deep_ctx K (wctx n) = true.
Proof.
  split; [|unfold wctx; cbn [deep_ctx deep_ty deep_tm]; now rewrite deep_disk].
  induction n as [|[|k] IH]; [reflexivity|reflexivity|].
  assert (e : @wty K (S (S k)) = arr (subst_ty (wty (S k)) (lift_sub (S k) (var (S k + S k))))
    (coh (wctx (S k)) (wty (S k)) (lift_sub (S k) (var (S k + S k)))) (coh (wctx (S k)) (wty (S k)) (lift_sub (S k) (var (S (S k + S k)))))) by reflexivity.
  assert (c : @deep_ctx K (wctx (S k)) = true) by (unfold wctx; cbn [deep_ctx deep_ty deep_tm]; now rewrite deep_disk).
  rewrite e. cbn [deep_ty deep_tm]. rewrite deep_subst_ty, c, IH, !deep_lift_sub by (try apply deep_lift_sub; auto). reflexivity.
Qed.
Lemma map_comp a b f c g : map_tm m (comp a b f c g) = comp (map_tm m a) (map_tm m b) (map_tm m f) (map_tm m c) (map_tm m g).
Proof.
  unfold comp, composition. rewrite m_coh. rewrite (proj1 (proj2 (proj2 deep_fixed))) by apply (deep_disk 1).
  rewrite (proj1 deep_fixed) by reflexivity. reflexivity.
Qed.
Lemma map_whisker a b f g al c h : map_tm m (whisker a b f g al c h) =
  whisker (map_tm m a) (map_tm m b) (map_tm m f) (map_tm m g) (map_tm m al) (map_tm m c) (map_tm m h).
Proof.
  unfold whisker. rewrite m_coh, map_subs. rewrite (proj1 (proj2 (proj2 deep_fixed))) by reflexivity.
  rewrite (proj1 deep_fixed) by reflexivity. reflexivity.
Qed.
Lemma map_sub_app s t : map_sub m (sub_app s t) = sub_app (map_sub m s) (map_sub m t).
Proof. induction t; cbn; congruence. Qed.
Lemma map_sub_firstn n s : map_sub m (sub_firstn n s) = sub_firstn n (map_sub m s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_firstn map_sub sub_len]. rewrite map_sub_len. destruct (Nat.leb (S (sub_len s)) n); [reflexivity|exact IH]. Qed.
Lemma map_whisk L W U bnds y X h : map_tm m (whisk L W U bnds y X h) =
  whisk L (map_tm m W) (map_tm m U) (map_sub m bnds) (map_tm m y) (map_tm m X) (map_tm m h).
Proof.
  unfold whisk. rewrite m_coh, !map_sub_app, !map_subs, map_sub_firstn. destruct (deep_wty L) as [a b].
  rewrite (proj1 (proj2 (proj2 deep_fixed))) by exact b. rewrite (proj1 deep_fixed) by exact a. reflexivity.
Qed.
Lemma map_whisk_ty L W U bnds y X h : map_ty m (whisk_ty L W U bnds y X h) =
  whisk_ty L (map_tm m W) (map_tm m U) (map_sub m bnds) (map_tm m y) (map_tm m X) (map_tm m h).
Proof.
  unfold whisk_ty. rewrite map_subst, !map_sub_app, !map_subs, map_sub_firstn. rewrite (proj1 deep_fixed) by exact (proj1 (deep_wty L)). reflexivity.
Qed.
Lemma map_cell_ty W U bnds k : map_ty m (cell_ty W U bnds k) = cell_ty (map_tm m W) (map_tm m U) (map_sub m bnds) k.
Proof. induction k; cbn [cell_ty]; rewrite m_arr; [reflexivity|]. now rewrite IHk, !map_at. Qed.
Lemma map_cell_premises P W U bnds k : map (map_premise m) (cell_premises P W U bnds k) = cell_premises (map_ctx m P) (map_tm m W) (map_tm m U) (map_sub m bnds) k.
Proof. induction k; cbn [cell_premises]; [reflexivity|]. rewrite map_app, IHk. cbn. now rewrite !map_cell_ty, !map_at. Qed.

(* One step of the map on data *)
Lemma d1 : map_data m d_nil = d_nil. Proof. reflexivity. Qed.
Lemma d2 G ms d : map_data m (d_ctx G ms d) = d_ctx (map_ctx m G) ms (map_data m d). Proof. reflexivity. Qed.
Lemma d3 t d : map_data m (d_tm t d) = d_tm (map_tm m t) (map_data m d). Proof. reflexivity. Qed.
Lemma d4 s d : map_data m (d_sub s d) = d_sub (map_sub m s) (map_data m d). Proof. reflexivity. Qed.
Lemma m_star : map_ty m star = star. Proof. reflexivity. Qed.
Lemma m_var i : map_tm m (var i) = var i. Proof. reflexivity. Qed.
Lemma entry_at q (E0 E : Ctx K) d A : entries_ok q E0 E = true -> q <= d -> lookup E d = Some A -> entry_ok q E0 A = true.
Proof.
  induction E as [|E IH B]; [discriminate|]. intros all le look. pose proof (lookup_below _ _ _ look) as lt.
  cbn [entries_ok lookup len] in all, look, lt. destruct (Nat.leb_spec (S (len E)) q); [lia|]. parts.
  destruct (Nat.eqb_spec d (len E)); [injection look as <-; assumption|]. apply IH; assumption.
Qed.
Lemma map_op_parts P q v E d W c k : positive q E = true -> sub_len v = q -> op_parts brep P q v E d = Some (W, c, k) ->
  op_parts brep (map_ctx m P) q (map_sub m v) (map_ctx m E) d = Some (map_tm m W, map_tm m c, k).
Proof.
  intros pos len_v. unfold op_parts. rewrite map_len. destruct (Nat.leb_spec q d) as [le|]; [|discriminate]. cbn [negb].
  destruct (lookup E d) as [A|] eqn:look; [|discriminate]. rewrite (map_lookup m E d A look).
  assert (ok : entry_ok q E A = true) by (unfold positive in pos; parts; exact (entry_at q E E d A H0 le look)).
  destruct A as [|B src t [|g]|]; try discriminate; try (destruct B; discriminate). destruct B; try discriminate. destruct t as [k'| |]; try discriminate.
  rewrite m_arr, m_star, m_var. destruct (sort_at q E k') eqn:sk; [|discriminate]. rewrite (map_sort_at _ _ _ sk). cbn [negb].
  assert (dE : forall j, sort_at q E j = true -> declaration q j E = true) by (intros j h; unfold declaration; now rewrite pos, h).
  assert (lE : q <= len E) by (unfold positive in pos; parts; now apply Nat.leb_le).
  destruct src as [j|D A0 s0|k0 ix0 s0].
  - rewrite m_var. destruct (sort_at q E j) eqn:sj.
    + rewrite (map_sort_at _ _ _ sj). intros [= <- <- <-]. rewrite map_comp, map_forall, map_leg, map_model by (auto; unfold model; rewrite extend_sub_len; lia).
      now rewrite !m_var.
    + destruct (sort_at q (map_ctx m E) j) eqn:sj'.
      * exfalso. unfold entry_ok in ok. cbn [bottom] in ok. parts. unfold source_ok in H. cbn [sort_var] in H. rewrite sj in H.
        cbn [orb negb uses_from] in H. apply negb_true_iff, Nat.leb_gt in H. unfold sort_at in sj'. parts. apply Nat.leb_le in H1. lia.
      * intros [= <- <- <-]. cbn [subst_tm]. now rewrite map_at.
  - unfold entry_ok in ok. cbn [bottom] in ok. parts. unfold source_ok in H. cbn [sort_var orb negb] in H.
    apply negb_true_iff, map_uses in H. intros [= <- <- <-]. pose proof (map_subst_tm m (coh D A0 s0) v) as e.
    destruct (map_tm m (coh D A0 s0)) as [j|D' A' s'|k1 ix1 s1] eqn:ms; cbn [subst_tm] in e |- *; rewrite e, ?m_var; [|reflexivity|reflexivity].
    cbn [uses_from] in H. apply Nat.leb_gt in H. unfold sort_at. destruct (Nat.leb_spec q j); [lia|]. reflexivity.
  - unfold entry_ok in ok. cbn [bottom] in ok. parts. unfold source_ok in H. cbn [sort_var orb negb] in H.
    apply negb_true_iff, map_uses in H. intros [= <- <- <-]. pose proof (map_subst_tm m (former k0 ix0 s0) v) as e.
    destruct (map_tm m (former k0 ix0 s0)) as [j|D' A' s'|k1 ix1 s1] eqn:ms; cbn [subst_tm] in e |- *; rewrite e, ?m_var; [|reflexivity|reflexivity].
    cbn [uses_from] in H. apply Nat.leb_gt in H. unfold sort_at. destruct (Nat.leb_spec q j); [lia|]. reflexivity.
Qed.

Ltac step := repeat progress rewrite ?d1, ?d2, ?d3, ?d4, ?m_star, ?m_var, ?m_arr.
Ltac peel h := repeat match type of h with
  | match ?x with _ => _ end = Some _ => let e := fresh "e" in destruct x eqn:e; try discriminate
  | (if ?x then _ else _) = Some _ => let e := fresh "g" in destruct x eqn:e; try discriminate
  end.

Lemma decl_len q i (E : Ctx K) : declaration q i E = true -> q <= len E.
Proof. unfold declaration, positive. intros h. parts. now apply Nat.leb_le. Qed.
Lemma model_len P q i (v : Sub K) E : declaration q i E = true -> sub_len v = q -> sub_len (model P q v E) = len E.
Proof. intros d l. unfold model. rewrite extend_sub_len. pose proof (decl_len _ _ _ d). lia. Qed.
Lemma op_parts_decl P q (v : Sub K) E d W c k : positive q E = true ->
  op_parts brep P q v E d = Some (W, c, k) -> declaration q k E = true.
Proof.
  intros pos. unfold op_parts. destruct (negb (Nat.leb q d)); [discriminate|].
  destruct (lookup E d) as [T|]; [|discriminate].
  destruct T as [|A src tg [|g]|]; try discriminate; try (destruct A, tg; discriminate). destruct A; try discriminate.
  destruct tg as [k'| |]; try discriminate.
  destruct (sort_at q E k') eqn:so; cbn [negb]; [|discriminate].
  intros h. assert (k' = k) as <-.
  { destruct src as [j| |]; [destruct (sort_at q E j)|..]; injection h; auto. }
  unfold declaration. now rewrite pos, so.
Qed.
Ltac hyp := match goal with H : _ |- _ => exact H end.
Ltac decl := first [ hyp | (eapply op_parts_decl; [hyp | hyp]) ].
Ltac side := first [ decl | (apply Nat.eqb_eq; hyp) | (rewrite ids_len; reflexivity)
  | (eapply model_len; [decl | first [hyp | apply Nat.eqb_eq; hyp]]) ].
Ltac guards := repeat match goal with
  | H : declaration ?q ?i ?E = true |- context [declaration ?q ?i (map_ctx m ?E)] => rewrite (map_declaration q i E H)
  | H : positive ?q ?E = true |- context [positive ?q (map_ctx m ?E)] => rewrite (map_positive q E H)
  | |- context [len (map_ctx m _)] => rewrite map_len
  | |- context [sub_len (map_sub m _)] => rewrite map_sub_len
  | H : Nat.eqb ?a ?b = true |- context [Nat.eqb ?a ?b] => rewrite H
  | H : ?b = true |- context [if ?b then _ else _] => rewrite H
  | H : op_parts brep ?P ?q ?v ?E ?d = Some (?W, ?c, ?k), P1 : positive ?q ?E = true, L : Nat.eqb (sub_len ?v) ?q = true
    |- context [op_parts brep (map_ctx m ?P) ?q (map_sub m ?v) (map_ctx m ?E) ?d] =>
      rewrite (map_op_parts P q v E d W c k P1 (proj1 (Nat.eqb_eq _ _) L) H)
  end.
Ltac rowsolve := step; unfold brep_rows; cbn [b_kind b_p b_q b_i]; guards; cbn [andb]; reflexivity.
Ltac lensolve := cbn [arity mk_row]; rewrite ids_len, ?map_len; first [apply Nat.eqb_eq; assumption | symmetry; apply Nat.eqb_eq; assumption].
Ltac fin := repeat first [ rewrite map_app | progress cbn [map map_premise app] | rewrite d1 | rewrite d2 | rewrite d3 | rewrite d4 | rewrite m_arr | rewrite map_ids | rewrite map_instantiate | rewrite map_take | rewrite map_model
  | rewrite map_comp | rewrite map_whisker | rewrite map_whisk | rewrite map_whisk_ty | rewrite map_cell_ty
  | rewrite map_cell_premises | rewrite map_at | rewrite m_var | rewrite m_star
  | match goal with
    | |- context [map_tm m (forall_at brep ?E ?q ?i ?s)] => rewrite (map_forall E q i s) by side
    | |- context [map_tm m (leg_at brep ?E ?q ?i ?s)] => rewrite (map_leg E q i s) by side
    | |- context [map_tm m (former (brep ?b) ?ix (ids ?n))] => erewrite (map_former b ix (ids n)); [|rowsolve|lensolve]
    end ].
Theorem brep_natural b ix r : rows b ix = Some r -> rows b (map_data m ix) = Some (map_row m r).
Proof.
  intros found. destruct b as [kind p q i]. destruct kind; unfold brep_rows in found |- *; cbn [b_kind b_p b_q b_i] in found |- *; peel found;
    injection found as <-; step; parts; guards; cbn [andb].
  all: f_equal; unfold map_row, mk_row; cbn [premises arity result]; fin; reflexivity.
Qed.
End Natural.

(* The table of the kernel's coherence rule and BREP, with definitions on top.
   Definitions are conservative over it (Core/Registry.v). *)
Inductive named {N : Type} := rule (c : coh_name) | rep (b : brep_name) | defined (n : N).
Arguments named : clear implicits.
Section Table.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Definition same_named (a b : named N) : bool := match a, b with
  | rule c, rule d => coh_name_eqb c d | rep p, rep q => brep_eqb p q | defined n, defined l => eq_name n l | _, _ => false end.
Lemma same_named_sound a b : same_named a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, brep_eqb_sound. Qed.
Lemma same_named_refl a : same_named a a = true.
Proof.
  destruct a as [c|[k p q i]|n]; cbn; auto; [now destruct c as [|[]|[]]|].
  unfold brep_eqb; cbn [b_kind b_p b_q b_i]. now rewrite !Nat.eqb_refl.
Qed.
Definition brep_table : table (named N) := {|
  term_rows := fun k ix => match k with rule c => coh_rows rule same_named c ix | rep b => brep_rows rep b ix | defined _ => None end;
  same_name := same_named; same_name_sound := same_named_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.
Definition is_rule (k : named N) : bool := match k with defined _ => false | _ => true end.

Lemma some_row : { ix & { r | term_rows (named N) brep_table (rule plain_name) ix = Some r } }.
Proof. exists (index (extend empty star) (eqv star (var 0) (var 0)) (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty (var 0))). eexists. reflexivity. Qed.
Theorem brep_table_natural : natural brep_table.
Proof.
  constructor.
  - intros defs apart [c|b|n] ix r found all; [| |discriminate]; cbn [term_rows brep_table] in *.
    + apply (coh_natural rule same_named same_named_refl same_named_sound globular_accept (unfold brep_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) with (T := with_definitions brep_table defs).
      * intros c' ix0 ix' r' here. exact (separate_itself brep_table defs (rule c') ix0 ix' r' apart here).
      * intros k ix0 iy n t. now apply unfold_solid_image.
      * intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
      * exact found.
      * exact all.
    + apply (brep_natural rep (unfold brep_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)); [|exact found].
      intros b' ix0 ix' r' here. exact (separate_itself brep_table defs (rep b') ix0 ix' r' apart here).
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
  - intros. apply le_n.
Qed.
Lemma only_rules k ix : is_rule k = false -> term_rows (named N) brep_table k ix = None.
Proof. now destruct k. Qed.
Definition brep_definitions_conservative := registry_conservative brep_table brep_table_natural is_rule only_rules.
End Table.
