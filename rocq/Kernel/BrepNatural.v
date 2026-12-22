From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Weakening Subst DesArity DesHeads GrayMarks
  Kernel.Rules Kernel.Definitions Kernel.Brep.
Import ListNotations.

(* BREP's rules commute with unfolding opaque definitions (the obligation
   `natural` of Kernel/Definitions.v), for any table whose bodies mention only
   their arity and that defines no BREP name which has a rule at some index
   (what `plain` gives). Every BREP name a result mentions has a rule. *)
Section Natural.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (brep : brep_name -> K) (defs : definitions sig).
Hypothesis separate : forall b ix r, brep_rule brep b ix = Some r -> defs (brep b) = None.
Hypothesis bodies : scoped_bodies sig defs.

Local Notation uty := (unfold_ty sig defs).
Local Notation utm := (unfold_tm sig defs).
Local Notation uctx := (unfold_ctx sig defs).
Local Notation usub := (unfold_sub sig defs).
Local Notation udata := (unfold_data sig defs).

Lemma u_len G : len (uctx G) = len G.
Proof. induction G; cbn [unfold_ctx len]; congruence. Qed.
Lemma u_sub_len s : sub_len K (usub s) = sub_len K s.
Proof. induction s; cbn [unfold_sub sub_len]; congruence. Qed.
Lemma u_lookup G i : lookup (uctx G) i = option_map uty (lookup G i).
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [unfold_ctx lookup]. rewrite u_len.
  now destruct (Nat.eqb i (len G)).
Qed.
Lemma u_sub_lookup s i : sub_lookup K (usub s) i = utm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; [reflexivity|]. cbn [unfold_sub sub_lookup]. rewrite u_sub_len.
  now destruct (Nat.eqb i (sub_len K s)).
Qed.

Lemma u_subst :
  (forall A s, uty (subst_ty A s) = subst_ty (uty A) (usub s)) /\
  (forall t s, utm (subst_tm K t s) = subst_tm K (utm t) (usub s)) /\
  (forall G : Ctx K, True) /\
  (forall r s, usub (compose K r s) = compose K (usub r) (usub s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose unfold_ty unfold_tm unfold_sub];
    try exact I; try (f_equal; auto; fail).
  - symmetry. apply u_sub_lookup.
  - rewrite compose_length. destruct (defs k) as [d|] eqn:found; [|cbn [subst_tm]; now rewrite H].
    destruct (Nat.eqb (sub_len K s) (len (def_arity sig d))) eqn:size; [|cbn [subst_tm]; now rewrite H].
    apply Nat.eqb_eq in size. rewrite H. symmetry. apply subst_tm_assoc.
    rewrite u_sub_len, size. exact (bodies k d found).
Qed.
Lemma u_subst_ty A s : uty (subst_ty A s) = subst_ty (uty A) (usub s).
Proof. apply u_subst. Qed.
Lemma u_subst_tm t s : utm (subst_tm K t s) = subst_tm K (utm t) (usub s).
Proof. apply u_subst. Qed.

(* Unfolding commutes with the constructions of Brep.v *)
Lemma u_extend_sub v n m : usub (extend_sub v n m) = extend_sub (usub v) n m.
Proof. induction m; cbn [extend_sub unfold_sub unfold_tm]; congruence. Qed.
Lemma u_id_sub n : usub (id_sub_n K n) = id_sub_n K n.
Proof. induction n; cbn [id_sub_n unfold_sub unfold_tm]; congruence. Qed.
Lemma u_instantiate P q v E :
  uctx (instantiate P q v E) = instantiate (uctx P) q (usub v) (uctx E).
Proof.
  induction E as [|E IH A]; [reflexivity|]. cbn [instantiate unfold_ctx len]. rewrite u_len.
  destruct (Nat.leb (S (len E)) q); [reflexivity|]. cbn [unfold_ctx].
  now rewrite IH, u_subst_ty, u_extend_sub, u_len.
Qed.
Lemma u_model P q v E : usub (model P q v E) = model (uctx P) q (usub v) (uctx E).
Proof. unfold model. now rewrite u_extend_sub, !u_len. Qed.
Lemma u_take n G : uctx (take n G) = take n (uctx G).
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [take unfold_ctx len]. rewrite u_len.
  now destruct (Nat.leb (S (len G)) n).
Qed.

Lemma u_disk_ty n : uty (disk_ty n) = disk_ty n.
Proof. induction n; [reflexivity|]. cbn [disk_ty unfold_ty unfold_tm]. now rewrite IHn. Qed.
Lemma u_disk n : uctx (disk n) = disk n.
Proof. induction n; [reflexivity|]. cbn [disk unfold_ctx]. now rewrite IHn, !u_disk_ty. Qed.
Lemma u_comp a b f c g : utm (comp a b f c g) = comp (utm a) (utm b) (utm f) (utm c) (utm g).
Proof.
  unfold comp, composition, composition_context. cbn [unfold_tm unfold_ty unfold_sub unfold_ctx].
  now rewrite u_disk, !u_disk_ty.
Qed.
Lemma u_whisker a b f g al c h :
  utm (whisker a b f g al c h) = whisker (utm a) (utm b) (utm f) (utm g) (utm al) (utm c) (utm h).
Proof. reflexivity. Qed.
Lemma u_brep b ix s : defs (brep b) = None -> utm (former (brep b) ix s) = former (brep b) (udata ix) (usub s).
Proof. intros free. cbn [unfold_tm]. now rewrite free. Qed.
Lemma u_forall E ms q i s : declaration q i E ms = true ->
  utm (forall_at brep E ms q i s) = forall_at brep (uctx E) ms q i (usub s).
Proof.
  intros ok. apply u_brep.
  apply (separate _ (d_ctx E ms d_nil) (plain_rule q (take q E) (below q ms) star [has_ctx E ms] no_verdict false)).
  unfold brep_rule. cbn [b_kind b_q b_i]. now rewrite ok.
Qed.
Lemma u_leg E ms q i s : declaration q i E ms = true ->
  utm (leg_at brep E ms q i s) = leg_at brep (uctx E) ms q i (usub s).
Proof.
  intros ok. apply u_brep.
  apply (separate _ (d_ctx E ms d_nil) (plain_rule q E ms
    (arr star (forall_at brep E ms q i (id_sub_n K q)) (var i)) [has_ctx E ms] no_verdict false)).
  unfold brep_rule. cbn [b_kind b_q b_i]. now rewrite ok.
Qed.

(* Unfolding never adds a variable *)
Lemma uses_lookup q s i : i < sub_len K s -> uses_from q (sub_lookup K s i) = true -> sub_uses q s = true.
Proof.
  induction s as [|s IH t]; cbn [sub_len sub_lookup sub_uses]; [lia|].
  intros bound used. destruct (Nat.eqb i (sub_len K s)) eqn:test; [now rewrite used, orb_true_r|].
  apply Nat.eqb_neq in test. now rewrite (IH ltac:(lia) used).
Qed.

Lemma uses_subst q s :
  (forall A : Ty K, True) /\
  (forall t, scoped_tm (sub_len K s) t -> uses_from q (subst_tm K t s) = true -> sub_uses q s = true) /\
  (forall G : Ctx K, True) /\
  (forall r, scoped_sub (sub_len K s) r -> sub_uses q (compose K r s) = true -> sub_uses q s = true).
Proof.
  apply syntax_ind; intros; try exact I; cbn [subst_tm compose uses_from sub_uses scoped_tm scoped_sub] in *.
  - now apply (uses_lookup q s i).
  - now apply H1.
  - discriminate.
  - now apply H.
  - discriminate.
  - destruct H1 as [ok_s ok_t]. apply orb_true_iff in H2 as [used|used]; [now apply H|now apply H0].
Qed.

Lemma uses_unfold q :
  (forall A : Ty K, True) /\
  (forall t, uses_from q (utm t) = true -> uses_from q t = true) /\
  (forall G : Ctx K, True) /\
  (forall s, sub_uses q (usub s) = true -> sub_uses q s = true).
Proof.
  apply syntax_ind; intros; try exact I; cbn [unfold_tm unfold_sub uses_from sub_uses] in *; try assumption.
  - now apply H1.
  - destruct (defs k) as [d|] eqn:found; [|now apply H].
    destruct (Nat.eqb (sub_len K s) (len (def_arity sig d))) eqn:size; [|now apply H].
    apply Nat.eqb_eq in size. apply H.
    apply (proj1 (proj2 (uses_subst q (usub s))) (def_body sig d)); [|exact H0].
    rewrite u_sub_len, size. exact (bodies k d found).
  - apply orb_true_iff in H1 as [used|used]; apply orb_true_iff; [left; now apply H|right; now apply H0].
Qed.
Lemma free_unfold q t : uses_from q t = false -> uses_from q (utm t) = false.
Proof.
  intros free. destruct (uses_from q (utm t)) eqn:used; [|reflexivity].
  rewrite (proj1 (proj2 (uses_unfold q)) t used) in free. discriminate.
Qed.
Lemma ty_free_unfold q A : ty_uses q A = false -> ty_uses q (uty A) = false.
Proof.
  induction A as [|A IH t u]; [reflexivity|]. cbn [ty_uses unfold_ty].
  rewrite !orb_false_iff. intros (a & b & c). now rewrite IH, !free_unfold.
Qed.

(* The tests of the rules hold after unfolding *)
Lemma u_sort_at q E i : sort_at q (uctx E) i = sort_at q E i.
Proof. unfold sort_at. rewrite u_lookup. now destruct (lookup E i) as [[|]|]. Qed.
Lemma u_sort_var q E t : sort_var q E t = true -> sort_var q (uctx E) (utm t) = true.
Proof. destruct t; try discriminate. cbn [sort_var unfold_tm]. now rewrite u_sort_at. Qed.
Lemma u_mark_ok q E i m : mark_ok q E i m = true -> mark_ok q (uctx E) i m = true.
Proof.
  unfold mark_ok. rewrite u_lookup. destruct m; try discriminate.
  destruct (lookup E i) as [[|[|B t0 u0] src tgt]|]; try discriminate; [|reflexivity].
  cbn [unfold_ty]. apply u_sort_var.
Qed.
Lemma u_marks_ok q E ms : marks_ok q E ms = true -> marks_ok q (uctx E) ms = true.
Proof.
  unfold marks_ok. induction ms as [|[i m] ms IH]; [reflexivity|]. cbn [forallb].
  rewrite !andb_true_iff. intros [here rest]. split; [|now apply IH].
  destruct (Nat.ltb i q); [reflexivity|]. now apply u_mark_ok.
Qed.
Lemma u_bottom A : bottom (uty A) = option_map (fun '(s, t) => (utm s, utm t)) (bottom A).
Proof.
  induction A as [|B IH t u]; [reflexivity|]. destruct B as [|B' t' u']; [reflexivity|].
  change (bottom (uty (arr (arr B' t' u') t u))) with (bottom (uty (arr B' t' u'))).
  now rewrite IH.
Qed.
Lemma u_entry_ok q E A : entry_ok q E A = true -> entry_ok q (uctx E) (uty A) = true.
Proof.
  destruct A as [|B src tgt]; [reflexivity|].
  change (entry_ok q (uctx E) (uty (arr B src tgt))) with
    (match bottom (uty (arr B src tgt)) with Some (s, t) => op_ok q (uctx E) s t | None => false end).
  unfold entry_ok. rewrite u_bottom. destruct (bottom (arr B src tgt)) as [[s t]|]; [|discriminate].
  cbn [option_map]. unfold op_ok.
  rewrite !andb_true_iff, !orb_true_iff. intros [[sort|free] target]; split; try now apply u_sort_var.
  - left. now apply u_sort_var.
  - right. apply negb_true_iff in free. apply negb_true_iff. now apply free_unfold.
Qed.
Lemma u_entries_ok q E0 E : entries_ok q E0 E = true -> entries_ok q (uctx E0) (uctx E) = true.
Proof.
  induction E as [|E IH A]; [reflexivity|]. cbn [entries_ok unfold_ctx len]. rewrite ?u_len.
  destruct (Nat.leb (S (len E)) q); [reflexivity|].
  rewrite !andb_true_iff. intros [rest last]. split; [now apply IH|now apply u_entry_ok].
Qed.
Lemma u_positive q E ms : positive q E ms = true -> positive q (uctx E) ms = true.
Proof.
  unfold positive. rewrite !andb_true_iff, u_len. intros [[a b] d].
  repeat split; auto using u_entries_ok, u_marks_ok.
Qed.
Lemma u_declaration q i E ms : declaration q i E ms = true -> declaration q i (uctx E) ms = true.
Proof.
  unfold declaration. rewrite !andb_true_iff, u_sort_at. intros [a b]. split; [now apply u_positive|exact b].
Qed.

(* An entry of a positive declaration is one of its entry forms *)
Lemma entries_lookup q (E0 E : Ctx K) d A : entries_ok q E0 E = true -> q <= d -> lookup E d = Some A ->
  entry_ok q E0 A = true.
Proof.
  induction E as [|E IH B]; [discriminate|]. cbn [entries_ok lookup len].
  intros ok bound found. destruct (Nat.eqb d (len E)) eqn:test.
  - apply Nat.eqb_eq in test. subst d. injection found as <-.
    destruct (Nat.leb (S (len E)) q) eqn:small; [apply Nat.leb_le in small; lia|].
    now apply andb_true_iff in ok as [_ ok].
  - destruct (Nat.leb (S (len E)) q) eqn:small.
    + apply Nat.leb_le in small. apply lookup_bound in found. lia.
    + apply andb_true_iff in ok as [ok _]. now apply IH.
Qed.

Lemma u_op_parts P q v E ms d W c k : positive q E ms = true ->
  op_parts brep P q v E ms d = Some (W, c, k) ->
  op_parts brep (uctx P) q (usub v) (uctx E) ms d = Some (utm W, utm c, k).
Proof.
  intros pos. unfold op_parts. rewrite u_len.
  destruct (negb (Nat.leb q d)) eqn:guard; [discriminate|].
  rewrite u_lookup. destruct (lookup E d) as [A|] eqn:found; [|discriminate]. cbn [option_map].
  destruct A as [|B src tgt]; [discriminate|]. destruct B as [|]; [|discriminate].
  destruct tgt as [n| | |]; try (destruct src; discriminate).
  change (unfold_ty sig defs (arr star src (var n))) with (arr star (utm src) (@var K n)).
  assert (entry : entry_ok q E (arr star src (var n)) = true).
  { unfold positive in pos. rewrite !andb_true_iff in pos. destruct pos as [[_ ok] _].
    apply negb_false_iff, Nat.leb_le in guard. exact (entries_lookup q E E d _ ok guard found). }
  destruct src as [j|D0 A0 r0|k0|k0 ix0 r0].
  - cbn [unfold_tm]. rewrite u_sort_at. destruct (sort_at q E j) eqn:sj; intros [= <- <- <-].
    + assert (dj : declaration q j E ms = true) by (unfold declaration; now rewrite pos, sj).
      assert (dn : declaration q n E ms = true).
      { unfold declaration. rewrite pos. cbn [entry_ok bottom op_ok sort_var] in entry.
        now apply andb_true_iff in entry as [_ e]. }
      rewrite (u_forall _ _ _ _ _ dj), u_comp, (u_forall _ _ _ _ _ dj), (u_leg _ _ _ _ _ dj), u_model.
      reflexivity.
    + cbn [subst_tm]. now rewrite u_sub_lookup.
  - intros [= <- <- <-].
    cbn [entry_ok bottom op_ok sort_var] in entry. apply andb_true_iff in entry as [free _].
    cbn [orb] in free. apply negb_true_iff in free.
    pose proof (free_unfold q _ free) as free'.
    pose proof (u_subst_tm (coh D0 A0 r0) v) as e. cbn [subst_tm] in e. rewrite e.
    destruct (utm (coh D0 A0 r0)) as [j'| | |] eqn:us; try reflexivity.
    cbn [uses_from] in free'. unfold sort_at. rewrite free'. reflexivity.
  - intros [= <- <- <-]. reflexivity.
  - intros [= <- <- <-].
    cbn [entry_ok bottom op_ok sort_var] in entry. apply andb_true_iff in entry as [free _].
    cbn [orb] in free. apply negb_true_iff in free.
    pose proof (free_unfold q _ free) as free'.
    pose proof (u_subst_tm (former k0 ix0 r0) v) as e. cbn [subst_tm] in e. rewrite e.
    destruct (utm (former k0 ix0 r0)) as [j'| | |] eqn:us; try reflexivity.
    cbn [uses_from] in free'. unfold sort_at. rewrite free'. reflexivity.
Qed.

Lemma op_parts_target P q v E ms d W c k : positive q E ms = true ->
  op_parts brep P q v E ms d = Some (W, c, k) -> declaration q k E ms = true.
Proof.
  intros pos. unfold op_parts.
  destruct (negb (Nat.leb q d)) eqn:guard; [discriminate|].
  destruct (lookup E d) as [A|] eqn:found; [|discriminate].
  destruct A as [|B src tgt]; [discriminate|]. destruct B as [|]; [|discriminate].
  destruct tgt as [n| | |]; try (destruct src; discriminate).
  assert (entry : entry_ok q E (arr star src (var n)) = true).
  { unfold positive in pos. rewrite !andb_true_iff in pos. destruct pos as [[_ ok] _].
    apply negb_false_iff, Nat.leb_le in guard. exact (entries_lookup q E E d _ ok guard found). }
  cbn [entry_ok bottom op_ok] in entry. apply andb_true_iff in entry as [_ sn].
  assert (goal : declaration q n E ms = true) by (unfold declaration; cbn [sort_var] in sn; now rewrite pos, sn).
  destruct src as [j| | |]; [destruct (sort_at q E j)|..]; intros [= _ _ <-]; exact goal.
Qed.

(* Higher cells *)
Lemma u_wctx n : uctx (wctx n) = wctx n.
Proof. unfold wctx. cbn [unfold_ctx unfold_ty unfold_tm]. now rewrite u_disk. Qed.
Lemma u_fold ts acc : usub (fold_left (@sub_extend K) ts acc) = fold_left (@sub_extend K) (map utm ts) (usub acc).
Proof. revert acc. induction ts as [|t ts IH]; intros acc; [reflexivity|]. cbn [fold_left map]. now rewrite IH. Qed.
Lemma u_subs ts : usub (subs ts) = subs (map utm ts).
Proof. unfold subs. now rewrite u_fold. Qed.
Lemma u_lift_sub m y : usub (lift_sub m y) = lift_sub m (utm y).
Proof. unfold lift_sub. rewrite u_subs, map_app, map_map. reflexivity. Qed.
Lemma u_coh D A s : utm (coh D A s) = coh (uctx D) (uty A) (usub s). Proof. reflexivity. Qed.
Lemma u_arr0 A t u : uty (arr A t u) = arr (uty A) (utm t) (utm u). Proof. reflexivity. Qed.
Lemma u_wty n : uty (wty n) = wty n.
Proof.
  induction n as [|[|m] IH]; [reflexivity|reflexivity|].
  change (wty (S (S m))) with (@arr K (subst_ty (wty (S m)) (lift_sub (S m) (var (S m + S m))))
               (coh (wctx (S m)) (wty (S m)) (lift_sub (S m) (@var K (S m + S m))))
               (coh (wctx (S m)) (wty (S m)) (lift_sub (S m) (var (S (S m + S m)))))).
  rewrite u_arr0, !u_coh, u_subst_ty, IH, u_wctx, !u_lift_sub. reflexivity.
Qed.
Lemma u_sub_app s t : usub (sub_app s t) = sub_app (usub s) (usub t).
Proof. induction t as [|t IH u]; [reflexivity|]. cbn [sub_app unfold_sub]. now rewrite IH. Qed.
Lemma sub_firstn_extend n (s : Sub K) t :
  sub_firstn n (sub_extend s t) = if Nat.leb (S (sub_len K s)) n then sub_extend s t else sub_firstn n s.
Proof. reflexivity. Qed.
Lemma u_sub_ext s t : usub (sub_extend s t) = sub_extend (usub s) (utm t). Proof. reflexivity. Qed.
Lemma u_sub_firstn n s : usub (sub_firstn n s) = sub_firstn n (usub s).
Proof.
  induction s as [|s IH t]; [reflexivity|]. rewrite u_sub_ext, !sub_firstn_extend, u_sub_len.
  destruct (Nat.leb (S (sub_len K s)) n); [reflexivity|exact IH].
Qed.
Lemma u_cell_ty W U bnds m : uty (cell_ty W U bnds m) = cell_ty (utm W) (utm U) (usub bnds) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [cell_ty unfold_ty]. now rewrite IH, !u_sub_lookup. Qed.
Lemma u_cell_premises P ns W U bnds m :
  map (unfold_premise sig defs) (cell_premises P ns W U bnds m) = cell_premises (uctx P) ns (utm W) (utm U) (usub bnds) m.
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [cell_premises]. rewrite map_app, IH.
  cbn [map unfold_premise]. now rewrite !u_cell_ty, !u_sub_lookup.
Qed.
Lemma u_whisk L W U bnds y X h :
  utm (whisk L W U bnds y X h) = whisk L (utm W) (utm U) (usub bnds) (utm y) (utm X) (utm h).
Proof. unfold whisk. rewrite u_coh. now rewrite u_wctx, u_wty, !u_sub_app, u_sub_firstn, !u_subs. Qed.
Lemma u_whisk_ty L W U bnds y X h :
  uty (whisk_ty L W U bnds y X h) = whisk_ty L (utm W) (utm U) (usub bnds) (utm y) (utm X) (utm h).
Proof. unfold whisk_ty. now rewrite u_subst_ty, u_wty, !u_sub_app, u_sub_firstn, !u_subs. Qed.

Lemma u_data_nil : udata d_nil = d_nil. Proof. reflexivity. Qed.
Lemma u_data_ctx G ms rest : udata (d_ctx G ms rest) = d_ctx (uctx G) ms (udata rest). Proof. reflexivity. Qed.
Lemma u_data_tm t rest : udata (d_tm t rest) = d_tm (utm t) (udata rest). Proof. reflexivity. Qed.
Lemma u_data_sub s rest : udata (d_sub s rest) = d_sub (usub s) (udata rest). Proof. reflexivity. Qed.

Lemma u_arr A t u : uty (arr A t u) = arr (uty A) (utm t) (utm u). Proof. reflexivity. Qed.
Lemma u_star : uty star = star. Proof. reflexivity. Qed.
Lemma u_var n : utm (var n) = var n. Proof. reflexivity. Qed.
Lemma u_extend G A : uctx (extend G A) = extend (uctx G) (uty A). Proof. reflexivity. Qed.

Ltac finish :=
  unfold plain_rule, unfold_rule;
  cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise];
  repeat (first [rewrite u_forall by assumption | rewrite u_leg by assumption | rewrite u_brep by assumption
                | progress rewrite ?u_arr, ?u_star, ?u_var, ?u_comp, ?u_whisker, ?u_model,
                  ?u_instantiate, ?u_take, ?u_id_sub, ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil]);
  reflexivity.

Lemma u_premises_app (hs ks : list (premise K)) :
  map (unfold_premise sig defs) (hs ++ ks) = map (unfold_premise sig defs) hs ++ map (unfold_premise sig defs) ks.
Proof. apply map_app. Qed.

Ltac shape :=
  repeat match goal with
  | |- (match ?d with d_nil => _ | d_ctx _ _ _ => _ | d_ty _ _ => _ | d_tm _ _ => _ | d_sub _ _ => _ end
        = Some _ -> _) => destruct d; try (intros no; discriminate no)
  end.

Ltac free_name ix :=
  eapply (separate _ ix); unfold brep_rule; cbn [b_kind b_p b_q b_i];
  repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity.

Theorem brep_natural b ix r : brep_rule brep b ix = Some r ->
  brep_rule brep b (udata ix) = Some (unfold_rule sig defs r).
Proof.
  destruct b as [kind p q i]. unfold brep_rule. cbn [b_kind b_p b_q b_i].
  destruct kind; shape; rewrite ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil.
  - destruct (declaration q i c m) eqn:ok; [|discriminate]. intros [= <-].
    rewrite (u_declaration _ _ _ _ ok). finish.
  - destruct (declaration q i c m) eqn:ok; [|discriminate]. intros [= <-].
    rewrite (u_declaration _ _ _ _ ok). finish.
  - destruct (declaration q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    assert (lam_free : defs (brep (mk_brep b_lam p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s (d_tm t (d_tm t0 d_nil))))).
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (op_parts brep c q s c0 m0 i) as [[[W c'] k]|] eqn:parts; [|discriminate].
    destruct (positive q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    pose proof (op_parts_target _ _ _ _ _ _ _ _ _ d1 parts) as dk.
    rewrite (u_op_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (op_parts brep c q s c0 m0 i) as [[[W c'] k]|] eqn:parts; [|discriminate].
    destruct (positive q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    pose proof (op_parts_target _ _ _ _ _ _ _ _ _ d1 parts) as dk.
    assert (op_free : defs (brep (mk_brep b_op p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s d_nil))).
    rewrite (u_op_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    assert (cell_free : defs (brep (mk_brep b_lam_cell p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s (d_tm t (d_tm t0 (d_tm t1 (d_tm t2 d_nil))))))).
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - repeat rewrite ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil. cbv beta iota zeta.
    match goal with |- (if ?c then _ else _) = Some _ -> _ => destruct c eqn:ok; [|discriminate] end.
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[[[d1 d2] d3] d4] d5].
    rewrite (u_declaration _ _ _ _ d1), !u_len, !u_sub_len, d2, d3, d4, d5. cbn [andb].
    unfold plain_rule, unfold_rule. cbn [parameters premises arity arity_marks result declared is_lift shape].
    cbn [map app]. rewrite !u_premises_app, u_cell_premises. cbn [map app unfold_premise].
    rewrite u_cell_ty, !u_arr, !u_whisk_ty, !u_whisk, !u_sub_lookup, u_instantiate, (u_forall _ _ _ _ _ d1),
      (u_leg _ _ _ _ _ d1), u_model. reflexivity.
  - repeat rewrite ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil. cbv beta iota zeta.
    match goal with |- (if ?c then _ else _) = Some _ -> _ => destruct c eqn:ok; [|discriminate] end.
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[[[d1 d2] d3] d4] d5].
    assert (hi_free : defs (brep (mk_brep b_lam_hi p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s (d_tm t (d_sub s0 (d_tm t0 d_nil)))))).
    rewrite (u_declaration _ _ _ _ d1), !u_len, !u_sub_len, d2, d3, d4, d5. cbn [andb].
    unfold plain_rule, unfold_rule. cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise].
    rewrite u_cell_ty, !u_arr, !u_whisk_ty, !u_whisk, !u_sub_lookup, u_instantiate, (u_forall _ _ _ _ _ d1),
      (u_leg _ _ _ _ _ d1), u_model, (u_brep _ _ _ hi_free), u_id_sub. reflexivity.
Qed.

End Natural.
