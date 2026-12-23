From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst DerivedWithBase Pasting PasteTree Duality PasteDual
  GraySupport GrayDual Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Dual Kernel.DualCoh Kernel.DualMarks.
Import ListNotations.

(* The coherence case of Kernel/Dual.v for tables whose heads may have a shape,
   so for (DES)'s destructors too. Kernel/DualCoh.v has it for tables without
   shapes, where the side condition reads only pure syntax. Here the side
   condition reads the shape of a coherence's type, which need not be typed (the
   shape of an inverse of t is t). The Gray test does not need it to be: DualMarks.v's
   gray_cases_dual asks only that coherences have their arguments. What is needed
   is that shapes commute with D and with substitution. For the latter a former must
   have as many arguments as its rule asks for ([fits_tm]), which typing gives. *)

(* A shape reads arguments of its rule only. *)
Definition shapes_scoped {K} (ro : K -> Data K -> option (rule K)) := forall k ix r u,
  ro k ix = Some r -> shape r = Some u -> scoped_tm (len (arity r)) u.
Definition shapes_args {K} (ro : K -> Data K -> option (rule K)) := forall k ix r u,
  ro k ix = Some r -> shape r = Some u -> coh_args_tm u.

Section OneTable.
Context {K : Type} (ro : K -> Data K -> option (rule K)).
Hypothesis scoped : shapes_scoped ro.
Local Notation sty := (shape_ty ro).
Local Notation stm := (shape_tm ro).
Local Notation ssub := (shape_sub ro).

(* Every former outside contexts and indices has the arguments that its rule asks for. *)
Fixpoint fits_ty (A : Ty K) : Prop :=
  match A with star => True | arr B t u => fits_ty B /\ fits_tm t /\ fits_tm u end
with fits_tm (t : Tm K) : Prop :=
  match t with
  | var _ | cst _ => True
  | coh D A s => fits_ty A /\ fits_sub s
  | former k ix s => (exists r, head ro k ix = Some r /\ sub_len K s = len (arity r)) /\ fits_sub s
  end
with fits_sub (s : Sub K) : Prop :=
  match s with sub_empty => True | sub_extend s t => fits_sub s /\ fits_tm t end.

Lemma fits_lookup s i : fits_sub s -> fits_tm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; intros h; [exact I|]. cbn [sub_lookup]. destruct h as [hs ht].
  destruct (Nat.eqb i (sub_len K s)); auto.
Qed.

Lemma fits_subst :
  (forall A s, fits_ty A -> fits_sub s -> fits_ty (subst_ty A s)) /\
  (forall t s, fits_tm t -> fits_sub s -> fits_tm (subst_tm K t s)) /\
  (forall G : Ctx K, True) /\
  (forall r s, fits_sub r -> fits_sub s -> fits_sub (compose K r s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose fits_ty fits_tm fits_sub] in *; try exact I;
    try (intuition eauto using fits_lookup; fail).
  destruct H0 as [[r [found size]] hs]. split; [|auto]. exists r. split; [exact found|]. now rewrite compose_length.
Qed.

Lemma fits_vars s : (forall i, exists j, sub_lookup K s i = var j) -> fits_sub s.
Proof.
  induction s as [|s IH t]; intros each; [exact I|]. split.
  - apply IH. intros i. destruct (Nat.eqb_spec i (sub_len K s)) as [->|other].
    + exists (sub_len K s). apply lookup_beyond. lia.
    + destruct (each i) as [j e]. cbn [sub_lookup] in e. rewrite (proj2 (Nat.eqb_neq _ _) other) in e. eauto.
  - destruct (each (sub_len K s)) as [j e]. cbn [sub_lookup] in e. rewrite Nat.eqb_refl in e. now rewrite e.
Qed.

Lemma fits_reorder_upto q s n : fits_sub s -> fits_sub (reorder_upto q s n).
Proof.
  intros h. induction n as [|n IH]; [exact I|]. cbn [reorder_upto fits_sub].
  split; [exact IH|]. destruct (Nat.ltb (q n) (sub_len K s)); now apply fits_lookup.
Qed.

(* Shapes and substitution *)
Lemma shape_len s : forall s', ssub s = Some s' -> sub_len K s' = sub_len K s.
Proof.
  induction s as [|s IH t]; intros s'; simpl; [now intros [= <-]|].
  destruct (ssub s) as [r|] eqn:e; [|discriminate]. destruct (stm t); [|discriminate].
  intros [= <-]. cbn [sub_len]. now rewrite (IH r eq_refl).
Qed.
Lemma shape_lookup s i : forall s', ssub s = Some s' -> stm (sub_lookup K s i) = Some (sub_lookup K s' i).
Proof.
  induction s as [|s IH t]; intros s'; simpl; [now intros [= <-]|].
  destruct (ssub s) as [r|] eqn:e; [|discriminate]. destruct (stm t) as [u|] eqn:et; [|discriminate].
  intros [= <-]. cbn [sub_lookup]. rewrite (shape_len s r e).
  destruct (Nat.eqb i (sub_len K s)); [exact et|now apply IH].
Qed.
Lemma shape_reorder_upto q s s' n : ssub s = Some s' -> ssub (reorder_upto q s n) = Some (reorder_upto q s' n).
Proof.
  intros h. induction n as [|n IH]; [reflexivity|]. simpl. rewrite IH, (shape_len s s' h).
  destruct (Nat.ltb (q n) (sub_len K s)); now rewrite (shape_lookup s _ s' h).
Qed.
Lemma shape_reorder q s s' : ssub s = Some s' -> ssub (reorder q s) = Some (reorder q s').
Proof. intros h. unfold reorder. rewrite (shape_len s s' h). now apply shape_reorder_upto. Qed.
Lemma shape_id n : ssub (id_sub_n K n) = Some (id_sub_n K n).
Proof. induction n as [|n IH]; [reflexivity|]. simpl. now rewrite IH. Qed.

Lemma shape_subst :
  (forall A s A' s', fits_ty A -> sty A = Some A' -> ssub s = Some s' -> sty (subst_ty A s) = Some (subst_ty A' s')) /\
  (forall t s t' s', fits_tm t -> stm t = Some t' -> ssub s = Some s' -> stm (subst_tm K t s) = Some (subst_tm K t' s')) /\
  (forall G : Ctx K, True) /\
  (forall r s r' s', fits_sub r -> ssub r = Some r' -> ssub s = Some s' -> ssub (compose K r s) = Some (compose K r' s')).
Proof.
  apply syntax_ind.
  - intros s A' s' _ [= <-] _. reflexivity.
  - intros B IB t It u Iu s A' s' [hB [ht hu]] e es. simpl in e.
    destruct (sty B) as [B'|] eqn:eB; [|discriminate]. destruct (stm t) as [t'|] eqn:et; [|discriminate].
    destruct (stm u) as [u'|] eqn:eu; [|discriminate]. injection e as <-. simpl.
    now rewrite (IB s B' s' hB eq_refl es), (It s t' s' ht eq_refl es), (Iu s u' s' hu eq_refl es).
  - intros i s t' s' _ [= <-] es. exact (shape_lookup s i s' es).
  - intros G _ A _ r Ir s t' s' [_ hr] e es. simpl in e.
    destruct (shape_ctx ro G) as [G'|] eqn:eG; [|discriminate]. destruct (sty A) as [A'|] eqn:eA; [|discriminate].
    destruct (ssub r) as [r'|] eqn:er; [|discriminate]. injection e as <-. simpl.
    now rewrite eG, eA, (Ir s r' s' hr eq_refl es).
  - discriminate.
  - intros k ix r Ir s t' s' [[h [found size]] hr] e es. simpl in e. rewrite found in e.
    destruct (shape h) as [u|] eqn:eh; [|discriminate]. destruct (ssub r) as [r'|] eqn:er; [|discriminate].
    injection e as <-. simpl. rewrite found, eh, (Ir s r' s' hr eq_refl es). f_equal. symmetry.
    apply subst_tm_assoc. rewrite (shape_len r r' er), size.
    exact (scoped k ix h u (head_rule ro k ix h found) eh).
  - exact I.
  - intros; exact I.
  - intros s r' s' _ [= <-] _. reflexivity.
  - intros r Ir t It s r' s' [hr ht] e es. simpl in e.
    destruct (ssub r) as [r1|] eqn:er; [|discriminate]. destruct (stm t) as [t1|] eqn:et; [|discriminate].
    injection e as <-. simpl. now rewrite (Ir s r1 s' hr eq_refl es), (It s t1 s' ht eq_refl es).
Qed.
Lemma shape_arr B t u B' t' u' : sty B = Some B' -> stm t = Some t' -> stm u = Some u' ->
  sty (arr B t u) = Some (arr B' t' u').
Proof. intros a b c. simpl. now rewrite a, b, c. Qed.
Lemma shape_coh D A s A' s' : pure_ctx D -> sty A = Some A' -> ssub s = Some s' ->
  stm (coh D A s) = Some (coh D A' s').
Proof. intros a b c. simpl. now rewrite (proj1 (proj2 (proj2 (shape_pure ro))) D a), b, c. Qed.
Lemma shape_former k ix s r u s' : head ro k ix = Some r -> shape r = Some u -> ssub s = Some s' ->
  stm (former k ix s) = Some (subst_tm K u s').
Proof. intros a b c. simpl. now rewrite a, b, c. Qed.
Lemma shape_snoc s t s' t' : ssub s = Some s' -> stm t = Some t' -> ssub (sub_extend s t) = Some (sub_extend s' t').
Proof. intros a b. simpl. now rewrite a, b. Qed.
End OneTable.

(* Shapes and D *)
Section Dual.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (dk : K -> K) (ro ro' : K -> Data K -> option (rule K)).
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation ddata := (dual_data dk (@pcd K) (@pct K) (@pcq K)).
Local Notation drule := (dual_rule sig dk (@pcd K) (@pct K) (@pcq K)).
Hypothesis head_dual : forall k ix r, coh_args_data ix ->
  head ro k ix = Some r -> head ro' (dk k) (ddata ix) = Some (drule r).
Hypothesis scoped' : shapes_scoped ro'.
Hypothesis args : shapes_args ro.

Lemma pasting_pure (D : Ctx K) : inhabited (pasting D) -> pure_ctx D.
Proof.
  intros [p]. apply pure_ctx_lookups. intros i A found. apply vo_pure.
  rewrite <- (pasting_parse D p) in found. exact (ctx_of_vo _ _ _ found).
Qed.

Lemma renaming_vars q n : forall i, exists j, sub_lookup K (reorder q (id_sub_n K n)) i = var j.
Proof.
  intros i. destruct (Nat.lt_ge_cases i n) as [b|b].
  - destruct (reorder_vars sig q n i b) as [j e]. eauto.
  - exists i. apply lookup_beyond. rewrite reorder_len, id_sub_len. exact b.
Qed.

Lemma fits_dual :
  (forall A, coh_args_ty A -> fits_ty ro A -> fits_ty ro' (dty A)) /\
  (forall t, coh_args_tm t -> fits_tm ro t -> fits_tm ro' (dtm t)) /\
  (forall G : Ctx K, True) /\
  (forall s, coh_args_sub s -> fits_sub ro s -> fits_sub ro' (dsub s)).
Proof.
  apply syntax_ind; try (intros; exact I).
  - intros B IB t It u Iu [aB [a_t au]] [hB [ht hu]]. cbn [dual_ty]. destruct (Nat.eqb (dim K B) 0); cbn [fits_ty]; intuition auto.
  - intros G _ A IA s Is [_ [aA [_ a_s]]] [hA hs]. cbn [dual_tm fits_tm]. split.
    + unfold pct. apply (proj1 (fits_subst ro')); [exact (IA aA hA)|]. apply fits_vars, renaming_vars.
    + apply fits_reorder_upto. exact (Is a_s hs).
  - intros k ix s Is [aix a_s] [[r [found size]] hs]. cbn [dual_tm fits_tm]. split; [|exact (Is a_s hs)].
    exists (drule r). split; [now apply head_dual|]. refine (eq_trans (dual_sub_len _ _ _ _ s) (eq_trans size (eq_sym _))). apply dual_ctx_len.
  - intros s Is t It [a_s a_t] [hs ht]. cbn [dual_sub fits_sub]. intuition auto.
Qed.

Lemma shape_renaming q n X X' : fits_ty ro' X -> shape_ty ro' X = Some X' ->
  shape_ty ro' (subst_ty X (reorder q (id_sub_n K n))) = Some (subst_ty X' (reorder q (id_sub_n K n))).
Proof. intros h e. apply (proj1 (shape_subst ro' scoped')); [exact h|exact e|]. apply shape_reorder, shape_id. Qed.

Lemma shape_dim A : forall A', shape_ty ro A = Some A' -> dim K A' = dim K A.
Proof.
  induction A as [|B IH t u]; intros A'; simpl; [now intros [= <-]|].
  destruct (shape_ty ro B) as [B'|]; [|discriminate]. destruct (shape_tm ro t); [|discriminate].
  destruct (shape_tm ro u); [|discriminate]. intros [= <-]. cbn [dim]. now rewrite (IH B' eq_refl).
Qed.

Lemma lookup_args (s : Sub K) i : coh_args_sub s -> coh_args_tm (sub_lookup K s i).
Proof. apply (args_lookup sig). Qed.

Lemma shape_dual :
  (forall A A', coh_args_ty A -> fits_ty ro A -> shape_ty ro A = Some A' ->
     shape_ty ro' (dty A) = Some (dty A') /\ coh_args_ty A') /\
  (forall t t', coh_args_tm t -> fits_tm ro t -> shape_tm ro t = Some t' ->
     shape_tm ro' (dtm t) = Some (dtm t') /\ coh_args_tm t') /\
  (forall G : Ctx K, True) /\
  (forall s s', coh_args_sub s -> fits_sub ro s -> shape_sub ro s = Some s' ->
     shape_sub ro' (dsub s) = Some (dsub s') /\ coh_args_sub s').
Proof.
  apply syntax_ind.
  - intros A' _ _ [= <-]. split; [reflexivity|exact I].
  - intros B IB t It u Iu A' [aB [a_t au]] [hB [ht hu]] e. pose proof (shape_dim (arr B t u) A' e) as d. simpl in e.
    destruct (shape_ty ro B) as [B1|] eqn:eB; [|discriminate]. destruct (shape_tm ro t) as [t1|] eqn:et; [|discriminate].
    destruct (shape_tm ro u) as [u1|] eqn:eu; [|discriminate]. injection e as <-.
    destruct (IB B1 aB hB eq_refl) as [sB cB]. destruct (It t1 a_t ht eq_refl) as [st ct].
    destruct (Iu u1 au hu eq_refl) as [su cu]. split; [|exact (conj cB (conj ct cu))].
    cbn [dim] in d. injection d as d. cbn [dual_ty]. rewrite d.
    destruct (Nat.eqb (dim K B) 0); now apply shape_arr.
  - intros i t' _ _ [= <-]. split; [reflexivity|exact I].
  - intros G _ A IA s Is t' [pG [aA [size a_s]]] [hA hs] e. simpl in e.
    rewrite (proj1 (proj2 (proj2 (shape_pure ro))) G (pasting_pure G pG)) in e.
    destruct (shape_ty ro A) as [A1|] eqn:eA; [|discriminate]. destruct (shape_sub ro s) as [s1|] eqn:es; [|discriminate].
    injection e as <-. destruct (IA A1 aA hA eq_refl) as [sA cA]. destruct (Is s1 a_s hs eq_refl) as [ss cs].
    split; [|split; [exact pG|split; [exact cA|split; [now rewrite (shape_len ro s s1 es)|exact cs]]]].
    cbn [dual_tm]. apply shape_coh; [exact (pure_pcd G)| |exact (shape_reorder ro' _ _ _ ss)].
    exact (shape_renaming _ _ _ _ (proj1 fits_dual A aA hA) sA).
  - discriminate.
  - intros k ix s Is t' [aix a_s] [[r [found size]] hs] e. simpl in e. rewrite found in e.
    destruct (shape r) as [u|] eqn:eu; [|discriminate]. destruct (shape_sub ro s) as [s1|] eqn:es; [|discriminate].
    injection e as <-. destruct (Is s1 a_s hs eq_refl) as [ss cs].
    split.
    + cbn [dual_tm]. rewrite dual_subst_tm. apply (shape_former ro' _ _ _ (drule r)); [now apply head_dual| |exact ss].
      cbn [dual_rule shape]. now rewrite eu.
    + apply (args_subst sig); [exact (args k ix r u (head_rule ro k ix r found) eu)|exact cs].
  - exact I.
  - intros; exact I.
  - intros s' _ _ [= <-]. split; [reflexivity|exact I].
  - intros s Is t It s' [a_s a_t] [hs ht] e. simpl in e.
    destruct (shape_sub ro s) as [s1|] eqn:es; [|discriminate]. destruct (shape_tm ro t) as [t1|] eqn:et; [|discriminate].
    injection e as <-. destruct (Is s1 a_s hs eq_refl) as [ss cs]. destruct (It t1 a_t ht eq_refl) as [st ct].
    split; [|exact (conj cs ct)]. cbn [dual_sub]. now apply shape_snoc.
Qed.

Theorem shaped_cases_dual D A t u A' t' u' : pasting D -> coh_args_ty (arr A t u) -> fits_ty ro (arr A t u) ->
  kernel_side ro D A t u = true -> pct D (dty (arr A t u)) = arr A' t' u' ->
  Kernel.Rules.coherence_case ro' (pcd D) A' t' u' = Kernel.Rules.coherence_case ro D A t u /\
  operation_case ro' (pcd D) A' t' u' = operation_case ro D A t u /\ dim K A' = dim K A.
Proof.
  intros p a h side e. pose proof (inhabits p) as ip.
  assert (dims : dim K A' = dim K A).
  { pose proof (f_equal (dim K) e) as same. unfold pct in same. rewrite subst_ty_dim, dual_ty_dim in same.
    cbn [dim] in same. now injection same. }
  unfold kernel_side, Kernel.Rules.coherence_case, operation_case, shape_side in side |- *.
  rewrite (proj1 (proj2 (proj2 (shape_pure ro))) D (pasting_pure D ip)) in side |- *.
  destruct (shape_ty ro A) as [A1|] eqn:eA; [|discriminate]. destruct (shape_tm ro t) as [t1|] eqn:et; [|discriminate].
  destruct (shape_tm ro u) as [u1|] eqn:eu; [|discriminate].
  assert (whole : shape_ty ro (arr A t u) = Some (arr A1 t1 u1)) by (simpl; now rewrite eA, et, eu).
  destruct (proj1 shape_dual _ _ a h whole) as [dual a1].
  pose proof (shape_renaming (pcq (pcd D)) (len D) _ _ (proj1 fits_dual _ a h) dual) as moved.
  change (subst_ty (dty (arr A t u)) (reorder (pcq (pcd D)) (id_sub_n K (len D)))) with (pct D (dty (arr A t u))) in moved.
  change (subst_ty (dty (arr A1 t1 u1)) (reorder (pcq (pcd D)) (id_sub_n K (len D)))) with (pct D (dty (arr A1 t1 u1))) in moved.
  rewrite e in moved. simpl in moved.
  rewrite (proj1 (proj2 (proj2 (shape_pure ro'))) (pcd D) (pure_pcd D)).
  destruct (shape_ty ro' A') as [A2|]; [|discriminate]. destruct (shape_tm ro' t') as [t2|]; [|discriminate].
  destruct (shape_tm ro' u') as [u2|]; [|discriminate]. injection moved as moved.
  destruct (gray_cases_dual sig dk D A1 t1 u1 A2 t2 u2 ip a1 (eq_sym moved)) as (ec & eo & _).
  split; [exact ec|]. split; [exact eo|exact dims].
Qed.

Corollary kernel_side_dual D A t u A' t' u' : pasting D -> coh_args_ty (arr A t u) -> fits_ty ro (arr A t u) ->
  kernel_side ro D A t u = true -> pct D (dty (arr A t u)) = arr A' t' u' ->
  kernel_side ro' (pcd D) A' t' u' = true.
Proof.
  intros p a h side e. destruct (shaped_cases_dual D A t u A' t' u' p a h side e) as (ec & eo & _).
  unfold kernel_side in *. now rewrite ec, eo.
Qed.
End Dual.

(* The renamings between the dual of a pasting context and its pasting form *)
Section Renamings.
Context (sig : Signature).
Local Notation K := (constants sig).
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).
Hypothesis const_ty_wf : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k).
Context (dk : K -> K).
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).

(* A reordering q : pcd D -> D, seen as a substitution, over contexts whose types
   correspond by flip and renaming *)
Lemma renaming_wf (G D : Ctx K) q : wf_ctx sig gray_side G -> wf_ctx sig gray_side D -> len G = len D ->
  (forall i, i < len D -> q i < len D) ->
  (forall i T, lookup D i = Some T -> { T' | lookup G (q i) = Some T' /\ subst_ty T (reorder q (id_sub_n K (len D))) = T' }) ->
  wf_sub sig gray_side G (reorder q (id_sub_n K (len D))) D.
Proof.
  intros wG wD size range each. apply (wf_sub_pointwise sig gray_side closed); [exact wG|exact wD| |].
  - now rewrite reorder_len, id_sub_len.
  - intros i T found. pose proof (lookup_bound D i T found) as b.
    rewrite (reorder_id_lookup q (len D) i b (range i b)). destruct (each i T found) as [T' [there same]].
    rewrite same. now apply wf_var.
Qed.

Section One.
Variable D : Ctx K.
Hypothesis p : pasting D.
Hypothesis wdD : wf_ctx sig gray_side (dctx D).
Let ip := inhabits p.
Let ipp := inhabits (pcd_pasting D).

Lemma pcd_wf : wf_ctx sig gray_side (pcd D).
Proof. exact (pasting_wf sig gray_side closed const_ty_wf _ (pcd_pasting D)). Qed.
Lemma types_vo i T : lookup D i = Some T -> vo T.
Proof. rewrite <- (pasting_parse D p). apply ctx_of_vo. Qed.
Lemma pcq_back_range i : i < len D -> pcq (pcd D) i < len D.
Proof. intros b. rewrite <- (pcd_len D ip). apply pcq_range; [exact ipp|now rewrite (pcd_len D ip)]. Qed.
Lemma pcq_there k : k < len D -> pcq (pcd D) (pcq D k) = k.
Proof.
  intros b. pose proof (pcq_invol (pcd D) k ipp) as e. rewrite (pcd_invol D ip) in e.
  apply e. now rewrite (pcd_len D ip).
Qed.

(* pcd D -> dctx D *)
Lemma to_pasting : wf_sub sig gray_side (pcd D) (reorder (pcq (pcd D)) (id_sub_n K (len D))) (dctx D).
Proof.
  pose proof (renaming_wf (pcd D) (dctx D) (pcq (pcd D)) pcd_wf wdD) as h. rewrite !dual_ctx_len in h.
  apply h; [exact (pcd_len D ip)|exact pcq_back_range|]. clear h.
  intros i Y found. rewrite dual_ctx_lookup in found.
  destruct (lookup D i) as [T|] eqn:fT; [|discriminate]. injection found as <-.
  pose proof (lookup_bound D i T fT) as b.
  assert (bj : pcq (pcd D) i < len (pcd D)) by (rewrite (pcd_len D ip); now apply pcq_back_range).
  destruct (lookup (pcd D) (pcq (pcd D) i)) as [T'|] eqn:fT';
    [|exfalso; destruct (lookup_exists _ _ bj) as [T'' e]; congruence].
  exists T'. split; [reflexivity|].
  destruct (pcd_entry D _ T' ip fT') as [T0 [e0 f0]]. rewrite (pcq_invol D i ip b), fT in e0. injection e0 as <-.
  rewrite (dual_vo sig dk T (types_vo i T fT)), f0.
  rewrite (subst_vren sig T' (len D) (pcq D) _ (id_sub_n K (len D)) (ctx_of_vo _ _ _ fT')).
  - apply (proj1 (subst_identity (len D))).
  - rewrite <- (pcd_len D ip). exact (ctx_lookup_scoped sig gray_side closed _ pcd_wf _ T' fT').
  - intros k bk. rewrite lookup_id_sub.
    rewrite (reorder_id_lookup _ _ _ (pcq_range D k ip bk)); [now rewrite pcq_there|].
    rewrite pcq_there; [exact bk|exact bk].
Qed.

(* dctx D -> pcd D *)
Lemma from_pasting : wf_sub sig gray_side (dctx D) (reorder (pcq D) (id_sub_n K (len D))) (pcd D).
Proof.
  pose proof (renaming_wf (dctx D) (pcd D) (pcq D) wdD pcd_wf) as h. rewrite dual_ctx_len, (pcd_len D ip) in h.
  apply h; [reflexivity|intros i; apply pcq_range; exact ip|]. clear h.
  intros j T' fT'. destruct (lookup D (pcq D j)) as [T|] eqn:e;
    [|exfalso; destruct (pcd_entry D j T' ip fT') as [T0 [e0 _]]; congruence].
  assert (f : flip T = vren (pcq D) T').
  { destruct (pcd_entry D j T' ip fT') as [T0 [e0 f0]]. rewrite e in e0. now injection e0 as <-. }
  pose proof (lookup_bound _ j T' fT') as b. rewrite (pcd_len D ip) in b.
  exists (dty T). split; [now rewrite dual_ctx_lookup, e|].
  rewrite (dual_vo sig dk T (types_vo _ T e)), f.
  rewrite <- (subst_vren sig T' (len D) (pcq D) (id_sub_n K (len D)) _ (ctx_of_vo _ _ _ fT')).
  - apply (proj1 (subst_identity (len D))).
  - rewrite <- (pcd_len D ip). exact (ctx_lookup_scoped sig gray_side closed _ pcd_wf _ T' fT').
  - intros k bk. rewrite lookup_id_sub. symmetry. rewrite (reorder_id_lookup _ _ _ bk (pcq_range D k ip bk)). reflexivity.
Qed.
End One.
End Renamings.

Section CohCase.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit kit' : formers K).
(* About the constants of the signature, as in Kernel/DualCoh.v *)
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).
Hypothesis const_ty_wf : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k).
Context (dk : K -> K).
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation ddata := (dual_data dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation drule := (dual_rule sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation alone D := (top sig [] (len D)).
Hypothesis head_dual : forall k ix r, coh_args_data ix ->
  head (rule_of kit) k ix = Some r -> head (rule_of kit') (dk k) (ddata ix) = Some (drule r).
Hypothesis scoped' : shapes_scoped (rule_of kit').
Hypothesis args : shapes_args (rule_of kit).
Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args sig ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).
Hypothesis stable : hook_stable (hook kit').
Hypothesis good_evidence : evidence_good sig kit'.

(* Types of typed terms are types (for the kernel, [kernel_type] of Kernel/Names.v) *)
Hypothesis types_typed : forall D t A, ok_tm sig kit (alone D) D t A -> ok_ty sig kit (alone D) D A.

(* A typed former has the arguments of its rule. *)
Lemma typed_fits :
  (forall A D, ok_ty sig kit (alone D) D A -> fits_ty (rule_of kit) A) /\
  (forall t w G A, ok_tm sig kit w G t A -> fits_tm (rule_of kit) t) /\
  (forall G : Ctx K, True) /\
  (forall s w G D ns, ok_sub sig kit w G s D ns -> fits_sub (rule_of kit) s).
Proof.
  apply syntax_ind.
  - intros; exact I.
  - intros B IB t It u Iu D d. inversion d as [|G' B' t' u' dt du]; subst.
    split; [exact (IB D (types_typed D t B dt))|]. split; [exact (It _ _ _ dt)|exact (Iu _ _ _ du)].
  - intros; exact I.
  - intros G _ A IA s Is w H T d. inversion d as [|H' D A' t u s' past wf a test ds|]; subst.
    split; [exact (IA G a)|exact (Is _ _ _ _ ds)].
  - intros; exact I.
  - intros k ix s Is w G T d. inversion d as [| |G' k' ix' r s' found ds hs]; subst.
    split; [|exact (Is _ _ _ _ ds)]. exists r. split; [exact found|].
    exact (proj2 (Kernel.Substitution.ok_sub_scope sig kit _ _ _ _ _ ds)).
  - exact I.
  - intros; exact I.
  - intros; exact I.
  - intros s Is t It w G D ns d. inversion d as [|G' s' D' t' A ns' ds dt marked]; subst.
    split; [exact (Is _ _ _ _ ds)|exact (It _ _ _ dt)].
Qed.

Theorem shaped_coh_dual : forall w G D A t u s,
  pasting D -> ok_ctx sig kit (alone D) D -> ok_ty sig kit (alone D) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> ok_sub sig kit w G s D [] ->
  ok_ctx sig kit' (alone D) (dctx D) -> ok_ty sig kit' (alone D) (dctx D) (dty (arr A t u)) ->
  ok_sub sig kit' (dworld w) (dctx G) (dsub s) (dctx D) [] ->
  ok_tm sig kit' (dworld w) (dctx G) (dtm (coh D (arr A t u) s)) (dty (subst_ty (arr A t u) s)).
Proof.
  intros w G D A t u s past wf a test ds wf' a' ds'.
  pose proof (inhabits past) as ip.
  pose proof (pcd_pasting D) as pp. pose proof (pcd_len D ip) as size.
  (* the contexts are pure, and the renamings between them typed *)
  assert (pdD : pure_ctx (dctx D)).
  { apply pure_ctx_lookups. intros i T found. rewrite dual_ctx_lookup in found.
    destruct (lookup D i) as [T0|] eqn:e; [|discriminate]. injection found as <-.
    apply vo_pure. rewrite (dual_vo sig dk T0 (types_vo sig D past i T0 e)). apply (flip_vo sig). exact (types_vo sig D past i T0 e). }
  pose proof (ok_wf_ctx sig kit' _ _ wf' pdD) as wdD.
  pose proof (pcd_wf sig closed const_ty_wf D) as wcd.
  pose proof (to_pasting sig closed const_ty_wf dk D past wdD) as there.
  pose proof (from_pasting sig closed const_ty_wf dk D past wdD) as back.
  set (rg := reorder (pcq (pcd D)) (id_sub_n K (len D))) in there.
  set (rho := reorder (pcq D) (id_sub_n K (len D))) in back.
  (* the dual type over the dual pasting context *)
  assert (typed : ok_ty sig kit' (alone (pcd D)) (pcd D) (pct D (dty (arr A t u)))).
  { change (pct D (dty (arr A t u))) with (subst_ty (dty (arr A t u)) rg).
    assert (start : ok_ty sig kit' (top sig [] (len (dctx D))) (dctx D) (dty (arr A t u))) by (rewrite dual_ctx_len; exact a').
    refine (ok_ty_subst sig kit' kit' (good_grows _ _ good_evidence) stable [] _ _ start _ _ _ (fitting_top sig [] (pcd D)) _ _).
    - apply (good_moves _ _ good_evidence). apply (substitution_carries sig kit' _ _ _ _ _ (fitting_top sig [] (pcd D))).
      exact (wf_ok_sub sig kit' _ _ _ _ there (pure_pcd D) (pure_reorder _ _ (pure_id_sub _))).
    - exact (wf_ok_sub sig kit' _ _ _ _ there (pure_pcd D) (pure_reorder _ _ (pure_id_sub _))). }
  assert (shown : { X & { y & { z | pct D (dty (arr A t u)) = arr X y z } } }).
  { destruct (pct D (dty (arr A t u))) as [|X y z] eqn:e; [|now exists X, y, z].
    exfalso. destruct (subst_dty_arr dk A t u rg) as (X & y & z & other).
    change (subst_ty (dty (arr A t u)) rg) with (pct D (dty (arr A t u))) in other. congruence. }
  destruct shown as (A' & t' & u' & eX).
  pose proof (kernel_side_dual sig dk (rule_of kit) (rule_of kit') head_dual scoped' args D A t u A' t' u'
    past (ok_ty_args sig kit index_args _ _ _ a) (proj1 typed_fits _ D a) test eX) as side.
  (* the arguments *)
  destruct (Kernel.Substitution.ok_sub_scope sig kit' _ _ _ _ _ ds') as [_ ls]. rewrite dual_ctx_len in ls.
  assert (lrho : sub_len K rho = len D) by (unfold rho; now rewrite reorder_len, id_sub_len).
  assert (r_eq : reorder (pcq D) (dsub s) = compose K rho (dsub s)).
  { unfold rho. rewrite <- reorder_compose. now rewrite (compose_id_left sig). }
  pose proof (wf_ok_ctx sig kit' (alone (pcd D)) _ wcd (pure_pcd D)) as kcd.
  pose proof (ok_ctx_closed sig kit' _ _ kcd) as closed_pcd.
  pose proof (ok_ctx_closed sig kit' _ _ wf') as closed_dD.
  assert (sX : scoped_ty (len D) (dty (arr A t u))).
  { pose proof (ok_ty_scope sig kit' _ _ _ a') as h. now rewrite dual_ctx_len in h. }
  assert (round : subst_ty (pct D (dty (arr A t u))) rho = dty (arr A t u)).
  { change (pct D (dty (arr A t u))) with (subst_ty (dty (arr A t u)) rg).
    apply (subst_twice rg rho (len D)); [unfold rg; now rewrite reorder_len, id_sub_len|exact lrho|].
    intros i b. exists (pcq (pcd D) i). pose proof (pcq_back_range sig D past i b) as bi.
    split; [exact (reorder_id_lookup _ _ _ b bi)|]. split; [exact bi|].
    unfold rho. rewrite (reorder_id_lookup _ _ _ bi); rewrite (pcq_invol D i ip b); [reflexivity|exact b]. }
  assert (sX' : scoped_ty (len D) (pct D (dty (arr A t u)))).
  { pose proof (ok_ty_scope sig kit' _ _ _ typed) as h. now rewrite size in h. }
  assert (result : dty (subst_ty (arr A t u) s) = subst_ty (arr A' t' u') (compose K rho (dsub s))).
  { rewrite dual_subst_ty, <- eX. rewrite <- subst_ty_assoc by (now rewrite lrho). now rewrite round. }
  rewrite result.
  change (dtm (coh D (arr A t u) s)) with (coh (pcd D) (pct D (dty (arr A t u))) (reorder (pcq D) (dsub s))).
  rewrite r_eq, eX. rewrite eX in typed.
  apply ok_coh; [exact pp|exact kcd|exact typed|exact side|].
  apply ok_sub_pointwise; [exact (ok_sub_ambient sig kit' _ _ _ _ _ ds')|exact closed_pcd| |].
  - now rewrite compose_length, lrho, size.
  - intros j T' fT'. pose proof (lookup_bound _ j T' fT') as bj. rewrite size in bj.
    destruct (reorder_vars sig (pcq D) (len D) j bj) as [i ei]. fold rho in ei.
    pose proof (typed_sub_lookup sig gray_side closed _ _ _ back wcd j T' fT') as h.
    rewrite ei in h. apply var_inversion in h.
    pose proof (ok_lookup_sub sig kit' _ _ _ _ _ ds' closed_dD i _ h) as k.
    rewrite lookup_compose by lia. rewrite ei. cbn [subst_tm].
    rewrite subst_ty_assoc in k; [exact k|].
    rewrite lrho. apply (proj1 (scoped_mono j (len D))); [exact (closed_pcd j T' fT')|lia].
Qed.
End CohCase.
