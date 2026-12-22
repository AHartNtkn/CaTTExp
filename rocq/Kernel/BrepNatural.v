From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Weakening Subst DesArity DesHeads GrayMarks
  Kernel.Rules Kernel.Definitions Kernel.Brep.
Import ListNotations.

(* BREP's rules commute with unfolding opaque definitions (the obligation
   `natural` of Kernel/Definitions.v), for any table that defines no BREP
   name and whose bodies mention only their arity. *)
Section Natural.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (brep : brep_name -> K) (defs : definitions sig).
Hypothesis separate : forall b, defs (brep b) = None.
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
Lemma u_forall E ms q i s : utm (forall_at brep E ms q i s) = forall_at brep (uctx E) ms q i (usub s).
Proof. cbn [forall_at unfold_tm unfold_data]. now rewrite separate. Qed.
Lemma u_leg E ms q i s : utm (leg_at brep E ms q i s) = leg_at brep (uctx E) ms q i (usub s).
Proof. cbn [leg_at unfold_tm unfold_data]. now rewrite separate. Qed.
Lemma u_brep b ix s : utm (former (brep b) ix s) = former (brep b) (udata ix) (usub s).
Proof. cbn [unfold_tm]. now rewrite separate. Qed.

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
Lemma u_is_op q E i : is_op q (uctx E) i = is_op q E i.
Proof. unfold is_op. rewrite u_lookup. now destruct (lookup E i) as [[|[|] t u]|]. Qed.
Lemma u_marks_ok q E ms : marks_ok q (uctx E) ms = marks_ok q E ms.
Proof.
  unfold marks_ok. induction ms as [|[i m] ms IH]; [reflexivity|]. cbn [forallb].
  rewrite IH. destruct (Nat.ltb i q); [reflexivity|]. destruct m; try reflexivity. now rewrite u_is_op.
Qed.
Lemma u_entry_ok q E A : entry_ok q E A = true -> entry_ok q (uctx E) (uty A) = true.
Proof.
  destruct A as [|B src tgt]; [reflexivity|]. destruct B; [|discriminate]. cbn [entry_ok unfold_ty].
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
Lemma u_params_free q E : params_free q E = true -> params_free q (uctx E) = true.
Proof.
  induction E as [|E IH A]; [reflexivity|]. cbn [params_free unfold_ctx len]. rewrite ?u_len.
  rewrite !andb_true_iff. intros [rest last]. split; [now apply IH|].
  destruct (Nat.leb (S (len E)) q); [|reflexivity].
  apply negb_true_iff in last. apply negb_true_iff. now apply ty_free_unfold.
Qed.
Lemma u_positive q E ms : positive q E ms = true -> positive q (uctx E) ms = true.
Proof.
  unfold positive. rewrite !andb_true_iff, u_len, u_marks_ok. intros [[[a b] c] d].
  repeat split; auto using u_entries_ok, u_params_free.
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
  { unfold positive in pos. rewrite !andb_true_iff in pos. destruct pos as [[[_ ok] _] _].
    apply negb_false_iff, Nat.leb_le in guard. exact (entries_lookup q E E d _ ok guard found). }
  destruct src as [j|D0 A0 r0|k0|k0 ix0 r0].
  - cbn [unfold_tm]. rewrite u_sort_at. destruct (sort_at q E j); intros [= <- <- <-].
    + now rewrite u_forall, u_comp, u_forall, u_leg, u_model.
    + cbn [subst_tm]. now rewrite u_sub_lookup.
  - intros [= <- <- <-].
    cbn [entry_ok sort_var] in entry. apply andb_true_iff in entry as [free _].
    cbn [orb] in free. apply negb_true_iff in free.
    pose proof (free_unfold q _ free) as free'.
    pose proof (u_subst_tm (coh D0 A0 r0) v) as e. cbn [subst_tm] in e. rewrite e.
    destruct (utm (coh D0 A0 r0)) as [j'| | |] eqn:us; try reflexivity.
    cbn [uses_from] in free'. unfold sort_at. rewrite free'. reflexivity.
  - intros [= <- <- <-]. reflexivity.
  - intros [= <- <- <-].
    cbn [entry_ok sort_var] in entry. apply andb_true_iff in entry as [free _].
    cbn [orb] in free. apply negb_true_iff in free.
    pose proof (free_unfold q _ free) as free'.
    pose proof (u_subst_tm (former k0 ix0 r0) v) as e. cbn [subst_tm] in e. rewrite e.
    destruct (utm (former k0 ix0 r0)) as [j'| | |] eqn:us; try reflexivity.
    cbn [uses_from] in free'. unfold sort_at. rewrite free'. reflexivity.
Qed.

Lemma u_shift p q ms : shift_marks p q ms = shift_marks p q ms.
Proof. reflexivity. Qed.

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
  cbn [parameters premises arity arity_marks result declared is_lift shape map unfold_premise];
  repeat (rewrite ?u_arr, ?u_star, ?u_var, ?u_forall, ?u_leg, ?u_comp, ?u_whisker, ?u_brep, ?u_model,
                  ?u_instantiate, ?u_take, ?u_id_sub, ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil);
  reflexivity.

Ltac shape :=
  repeat match goal with
  | |- (match ?d with d_nil => _ | d_ctx _ _ _ => _ | d_ty _ _ => _ | d_tm _ _ => _ | d_sub _ _ => _ end
        = Some _ -> _) => destruct d; try (intros no; discriminate no)
  end.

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
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (op_parts brep c q s c0 m0 i) as [[[W c'] k]|] eqn:parts; [|discriminate].
    destruct (positive q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_op_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (op_parts brep c q s c0 m0 i) as [[[W c'] k]|] eqn:parts; [|discriminate].
    destruct (positive q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_op_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
Qed.

End Natural.
