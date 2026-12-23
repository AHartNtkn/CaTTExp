(* The duality D on coherences: D reverses every cell of dimension 2 and above
   (Duality.v). The theorem for pure CaTT with the Gray side condition is
   GrayDual.v's. Here it is moved to the kernel without marks: a typed
   coherence is pure all the way down, so it is one of the pure theory. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax TypingWith Subst Pasting PastingCheck GraySupport Duality PasteDual GrayDual Pure.
Module Old := CaTTExp.Syntax.
Module W := CaTTExp.TypingWith.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps.
Import ListNotations.
Local Notation theory := CaTTExp.Pure.pure.
Local Notation gray := GraySupport.gray_side.

(* From the pure theory into the kernel *)
Section Up.
Context {K : Type}.
Fixpoint up_ty (A : Old.Ty Empty_set) : Ty K := match A with Old.star => star | Old.arr B t u => arr (up_ty B) (up_tm t) (up_tm u) end
with up_tm (t : Old.Tm Empty_set) : Tm K := match t with
  | Old.var i => var i | Old.coh D A s => coh (up_ctx D) (up_ty A) (up_sub s) | Old.cst k => match k with end | Old.former k _ _ => match k with end end
with up_ctx (G : Old.Ctx Empty_set) : Ctx K := match G with Old.empty => empty | Old.extend G A => extend (up_ctx G) (up_ty A) end
with up_sub (s : Old.Sub Empty_set) : Sub K := match s with Old.sub_empty => sub_empty | Old.sub_extend s t => sub_extend (up_sub s) (up_tm t) end.
Lemma up_len G : len (up_ctx G) = Old.len G. Proof. induction G; cbn; auto. Qed.
Lemma up_sub_len s : sub_len (up_sub s) = Old.sub_len _ s. Proof. induction s; cbn; auto. Qed.
Lemma up_lookup G i A : Old.lookup G i = Some A -> lookup (up_ctx G) i = Some (up_ty A).
Proof. induction G as [|G IH B]; cbn; [discriminate|]. rewrite up_len. destruct (Nat.eqb i (Old.len G)); [now intros [= <-]|exact IH]. Qed.
Lemma up_at s i : up_tm (Old.sub_lookup _ s i) = sub_lookup (up_sub s) i.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. rewrite up_sub_len. now destruct (Nat.eqb i (Old.sub_len _ s)). Qed.
Fixpoint up_subst_tm t s {struct t} : up_tm (Old.subst_tm _ t s) = subst_tm (up_tm t) (up_sub s)
with up_compose r s {struct r} : up_sub (Old.compose _ r s) = compose (up_sub r) (up_sub s).
Proof.
  - destruct t as [i|D A r|[]|[]]; cbn; [apply up_at|now rewrite up_compose].
  - destruct r as [|r t]; cbn; [reflexivity|]. now rewrite up_subst_tm, up_compose.
Qed.
Lemma up_subst A s : up_ty (Old.subst_ty A s) = subst_ty (up_ty A) (up_sub s).
Proof. induction A as [|B IH t u]; cbn; [reflexivity|]. now rewrite IH, !up_subst_tm. Qed.
Lemma up_dim A : dim (up_ty A) = Old.dim _ A. Proof. induction A; cbn; auto. Qed.

(* There and back *)
Lemma plain_up : (forall A, plain_ty (up_ty A) = A) /\ (forall t, plain_tm (up_tm t) = t) /\ (forall G, plain_ctx (up_ctx G) = G) /\
  (forall s, plain_sub (up_sub s) = s).
Proof. apply Old.syntax_ind; intros; try (now destruct k); cbn; try congruence; try (destruct c); try reflexivity. Qed.
Lemma up_plain : (forall A : Ty K, deep_ty A = true -> up_ty (plain_ty A) = A) /\ (forall t : Tm K, deep_tm t = true -> up_tm (plain_tm t) = t) /\
  (forall G : Ctx K, deep_ctx G = true -> up_ctx (plain_ctx G) = G) /\ (forall s : Sub K, deep_sub s = true -> up_sub (plain_sub s) = s) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; simpl;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => rewrite (H h); clear H end; reflexivity.
Qed.
Lemma up_pure : (forall A, pure_ty (up_ty A) = true) /\ (forall t, pure_tm (up_tm t) = true) /\ (forall G, pure_ctx (up_ctx G) = true) /\ (forall s, pure_sub (up_sub s) = true).
Proof. apply Old.syntax_ind; intros; try (now destruct k); cbn; rewrite ?andb_true_iff; auto. Qed.

(* Typing goes both ways. *)
Context (T : table K).
Hypothesis T_pasting : pasting K T = is_pasting.
Hypothesis T_coherence : coherence_case K T = gray_coherence.
Hypothesis T_operation : operation_case K T = gray_operation.
Fixpoint up_ok_ctx G (d : W.wf_ctx theory gray G) {struct d} : ok_ctx K T (up_ctx G)
with up_ok_ty G A (d : W.wf_ty theory gray G A) {struct d} : ok_ctx K T (up_ctx G) -> ok_ty K T (up_ctx G) (up_ty A)
with up_ok_tm G t A (d : W.wf_tm theory gray G t A) {struct d} : ok_ctx K T (up_ctx G) -> ok_tm K T (up_ctx G) (up_tm t) (up_ty A)
with up_ok_sub G s D (d : W.wf_sub theory gray G s D) {struct d} : ok_ctx K T (up_ctx G) -> ok_sub K T (up_ctx G) (up_sub s) (up_ctx D).
Proof.
  - destruct d; cbn [up_ctx]; constructor; auto.
  - intros wf. destruct d as [G w|G A t u a b]; cbn [up_ty]; [constructor|].
    pose proof (up_ok_tm _ _ _ a wf) as a'. constructor; auto; [now destruct A|exact (typed_type K T _ _ _ wf a')].
  - intros wf. destruct d as [G i A w found|G D A t u s ps wd ty side args|G [] w v].
    + constructor. now apply up_lookup.
    + rewrite up_subst. cbn [up_tm up_ty]. pose proof (up_ok_ctx _ wd) as wd'. apply ok_coh.
      * rewrite T_pasting. unfold is_pasting. rewrite (proj1 (proj2 (proj2 plain_up))). now apply PastingCheck.check_pasting_complete.
      * apply up_pure.
      * exact (proj1 up_pure (Old.arr A t u)).
      * rewrite T_coherence, T_operation. unfold gray_coherence, gray_operation. destruct plain_up as [a [b [c _]]]. rewrite c, a, !b. exact side.
      * exact wd'.
      * exact (up_ok_ty _ _ ty wd').
      * auto.
  - intros wf. destruct d as [G w|G s D t A a b]; cbn [up_sub up_ctx]; constructor; auto. rewrite <- up_subst. auto.
Defined.

Lemma plain_len (G : Ctx K) : Old.len (plain_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Lemma plain_sub_len (s : Sub K) : Old.sub_len _ (plain_sub s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma plain_lookup (G : Ctx K) i A : lookup G i = Some A -> Old.lookup (plain_ctx G) i = Some (plain_ty A).
Proof. induction G as [|G IH B]; cbn; [discriminate|]. rewrite plain_len. destruct (Nat.eqb i (len G)); [now intros [= <-]|exact IH]. Qed.
Lemma plain_at (s : Sub K) i : plain_tm (sub_lookup s i) = Old.sub_lookup _ (plain_sub s) i.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. rewrite plain_sub_len. now destruct (Nat.eqb i (sub_len s)). Qed.
Fixpoint plain_subst_tm (t : Tm K) s {struct t} : pure_tm t = true -> plain_tm (subst_tm t s) = Old.subst_tm _ (plain_tm t) (plain_sub s)
with plain_compose (r : Sub K) s {struct r} : pure_sub r = true -> plain_sub (compose r s) = Old.compose _ (plain_sub r) (plain_sub s).
Proof.
  - destruct t as [i|D A r|k ix r]; cbn; [intros _; apply plain_at| |discriminate]. intros p. now rewrite plain_compose.
  - destruct r as [|r t]; cbn; [reflexivity|]. intros p. apply andb_true_iff in p as [p q]. now rewrite plain_subst_tm, plain_compose.
Qed.
Lemma plain_subst (A : Ty K) s : pure_ty A = true -> plain_ty (subst_ty A s) = Old.subst_ty (plain_ty A) (plain_sub s).
Proof. induction A as [|B IH t u| |]; cbn; try discriminate; [reflexivity|]. intros h. parts. now rewrite IH, !plain_subst_tm. Qed.

Lemma pure_lookup (G : Ctx K) i A : pure_ctx G = true -> lookup G i = Some A -> pure_ty A = true.
Proof. induction G as [|G IH B]; cbn; [discriminate|]. intros p. apply andb_true_iff in p as [p q]. destruct (Nat.eqb i (len G)); [now intros [= <-]|now apply IH]. Qed.
Fixpoint plain_ok_ctx G (d : ok_ctx K T G) {struct d} : pure_ctx G = true -> W.wf_ctx theory gray (plain_ctx G)
with plain_ok_ty G A (d : ok_ty K T G A) {struct d} : pure_ty A = true -> W.wf_ctx theory gray (plain_ctx G) -> W.wf_ty theory gray (plain_ctx G) (plain_ty A)
with plain_ok_tm G t A (d : ok_tm K T G t A) {struct d} : pure_tm t = true -> W.wf_ctx theory gray (plain_ctx G) ->
  W.wf_tm theory gray (plain_ctx G) (plain_tm t) (plain_ty A)
with plain_ok_sub G s D (d : ok_sub K T G s D) {struct d} : pure_sub s = true -> pure_ctx D = true -> W.wf_ctx theory gray (plain_ctx G) ->
  W.wf_sub theory gray (plain_ctx G) (plain_sub s) (plain_ctx D).
Proof.
  - destruct d as [|G A a b]; cbn; [constructor|]. intros p. apply andb_true_iff in p as [p q]. constructor; auto.
  - destruct d as [G|G A t u shape a b c| |]; cbn; try discriminate; [now constructor|]. intros p wf.
    apply andb_true_iff in p as [p q]. apply andb_true_iff in q as [q r]. constructor; auto.
  - destruct d as [G i A found|G D A t u s ps pc pt side wd ty args|]; try discriminate; intros p wf.
    + constructor; [exact wf|now apply plain_lookup].
    + rewrite plain_subst by exact pt. pose proof (plain_ok_ctx _ wd pc) as wd'. apply W.wf_coh.
      * rewrite T_pasting in ps. unfold is_pasting in ps. apply PastingCheck.check_pasting_sound in ps; [exact ps|intros []].
      * exact wd'.
      * exact (plain_ok_ty _ _ ty pt wd').
      * rewrite T_coherence, T_operation in side. exact side.
      * exact (plain_ok_sub _ _ _ args p pc wf).
  - destruct d as [G|G s D t A a b]; [now constructor|]. intros p q wf. cbn in p, q. apply andb_true_iff in p as [p1 p2]. apply andb_true_iff in q as [q1 q2].
    cbn. constructor; auto. rewrite <- plain_subst by exact q2. auto.
Defined.
End Up.

(* The action of D on a coherence: the dual pasting context, the dual type moved to it, and the arguments in the order of its entries *)
Section Dual.
Context {K L : Type}.
Fixpoint reorder_upto (q : nat -> nat) (r : Sub L) (n : nat) : Sub L := match n with
  | 0 => sub_empty
  | S n => sub_extend (reorder_upto q r n) (if Nat.ltb (q n) (sub_len r) then sub_lookup r (q n) else sub_lookup r n) end.
Definition reorder q (r : Sub L) : Sub L := reorder_upto q r (sub_len r).
Lemma reorder_compose q r s : compose (reorder q r) s = reorder q (compose r s).
Proof.
  unfold reorder. rewrite compose_len. enough (all : forall n, n <= sub_len r -> compose (reorder_upto q r n) s = reorder_upto q (compose r s) n) by (now apply all).
  induction n as [|n IH]; intros le; cbn [reorder_upto compose]; [reflexivity|]. rewrite IH, compose_len by lia. f_equal.
  destruct (Nat.ltb_spec (q n) (sub_len r)); symmetry; apply lookup_compose; lia.
Qed.
Notation same := (fun k : Empty_set => k).
Notation dty := (Duality.dual_ty same (@PasteDual.pcd _) (@PasteDual.pct _) (@PasteDual.pcq _)).
Notation dtm := (Duality.dual_tm same (@PasteDual.pcd _) (@PasteDual.pct _) (@PasteDual.pcq _)).
Notation dctx := (Duality.dual_ctx same (@PasteDual.pcd _) (@PasteDual.pct _) (@PasteDual.pcq _)).
Notation dsub := (Duality.dual_sub same (@PasteDual.pcd _) (@PasteDual.pct _) (@PasteDual.pcq _)).
Definition coh_dual (D : Ctx K) (A : Ty K) (s : Sub L) : Tm L :=
  coh (up_ctx (PasteDual.pcd (plain_ctx D))) (up_ty (PasteDual.pct (plain_ctx D) (dty (plain_ty A)))) (reorder (PasteDual.pcq (plain_ctx D)) s).
(* D as a map of tables, for any images of the formers *)
Definition dual_map (tms : K -> Data K -> Data L -> option (nat * Tm L)) (tys : K -> Data L -> option (nat * Ty L)) : table_map := {|
  tm_image := tms; ty_image := tys; reverse := fun n => negb (Nat.eqb n 0); coh_image := fun D A _ _ => coh_dual D A;
  coh_image_subst := fun D A _ _ r s => f_equal (coh _ _) (reorder_compose _ r s) |}.

Lemma up_reorder q s : up_sub (Duality.reorder q s) = reorder q (up_sub s).
Proof.
  unfold Duality.reorder, reorder. rewrite up_sub_len. generalize (Old.sub_len _ s) as n.
  induction n as [|n IH]; cbn [Duality.reorder_upto reorder_upto up_sub]; [reflexivity|]. rewrite IH, up_sub_len, <- !up_at.
  now destruct (Nat.ltb (q n) (Old.sub_len _ s)).
Qed.
Context (tms : K -> Data K -> Data L -> option (nat * Tm L)) (tys : K -> Data L -> option (nat * Ty L)).
Local Notation m := (dual_map tms tys).
(* On what the pure theory has, it is the duality of the pure theory. *)
Lemma dual_deep : (forall A : Ty K, deep_ty A = true -> map_ty m A = up_ty (dty (plain_ty A))) /\ (forall t : Tm K, deep_tm t = true -> map_tm m t = up_tm (dtm (plain_tm t))) /\
  (forall G : Ctx K, deep_ctx G = true -> map_ctx m G = up_ctx (dctx (plain_ctx G))) /\ (forall s : Sub K, deep_sub s = true -> map_sub m s = up_sub (dsub (plain_sub s))) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; intros; cbn [deep_ty deep_tm deep_ctx deep_sub] in *; try discriminate; try exact I; try reflexivity; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with H : ?b = true -> _ = _, h : ?b = true |- _ => specialize (H h) end.
  - simpl. rewrite <- (up_dim (K := K)), (proj1 up_plain) by assumption. destruct (Nat.eqb (dim t) 0); cbn; congruence.
  - simpl. unfold coh_dual. rewrite up_reorder. congruence.
  - simpl. congruence.
  - simpl. congruence.
Qed.

Context (S : table K) (T : table L).
Hypothesis S_side : (pasting K S = is_pasting) /\ (coherence_case K S = gray_coherence) /\ (operation_case K S = gray_operation).
Hypothesis T_side : (pasting L T = is_pasting) /\ (coherence_case L T = gray_coherence) /\ (operation_case L T = gray_operation).
(* The dual of a typed coherence is typed: the condition that Core/Maps.v asks for. *)
Theorem dual_coherences D A t u : pasting K S D = true -> pure_ctx D = true -> pure_ty (arr A t u) = true ->
  coherence_case K S D A t u || operation_case K S D A t u = true -> ok_ctx K S D -> ok_ty K S D (arr A t u) ->
  ok_ctx L T (map_ctx m D) -> ok_ty L T (map_ctx m D) (map_ty m (arr A t u)) -> forall G s, ok_sub L T G s (map_ctx m D) ->
  ok_tm L T G (coh_image m D (arr A t u) (map_ctx m D) (map_ty m (arr A t u)) s) (subst_ty (map_ty m (arr A t u)) s).
Proof.
  intros ps pc pt side wd ty wd' ty' G s args. destruct S_side as [s1 [s2 s3]], T_side as [t1 [t2 t3]].
  pose proof (deep_ok_ctx S D wd pc) as dc. pose proof (deep_ok_ty S D _ ty pt) as dt.
  assert (here : ok_tm K S D (coh D (arr A t u) (ids (len D))) (arr A t u)).
  { rewrite <- (proj1 (subst_ids (len D)) (arr A t u)) at 2. apply ok_coh; auto. now apply ids_into. }
  assert (pure_ids : forall n, pure_sub (K := K) (ids n) = true) by (induction n; cbn; auto; now rewrite IHn).
  pose proof (plain_ok_tm S s1 s2 s3 _ _ _ here (pure_ids _) (plain_ok_ctx S s1 s2 s3 _ wd pc)) as plain.
  apply GrayDual.pure_gray_dual in plain. destruct dual_deep as [tys_ [_ [ctxs _]]].
  assert (back : ok_tm L T (map_ctx m D) (up_tm (dtm (plain_tm (coh D (arr A t u) (ids (len D)))))) (map_ty m (arr A t u))).
  { rewrite (ctxs D dc), (tys_ _ dt) in *. exact (up_ok_tm (K := L) T t1 t2 t3 _ _ _ plain wd'). }
  pose proof (tm_subst L T _ _ _ args (ctx_scope L T _ wd') _ _ back) as moved.
  match type of moved with ok_tm _ _ _ ?x _ => replace (coh_image m D (arr A t u) (map_ctx m D) (map_ty m (arr A t u)) s) with x; [exact moved|] end.
  cbn [plain_tm Duality.dual_tm up_tm subst_tm coh_image dual_map]. unfold coh_dual. f_equal.
  rewrite up_reorder, reorder_compose. f_equal.
  assert (all : forall n, up_sub (K := L) (dsub (plain_sub (ids (K := K) n))) = ids n) by (induction n; cbn; congruence).
  rewrite all. pose proof (proj2 (sub_scope L T _ _ _ args)) as length. rewrite map_len in length. rewrite <- length. apply compose_ids.
Qed.
End Dual.
