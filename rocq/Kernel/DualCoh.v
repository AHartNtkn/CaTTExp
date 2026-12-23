From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst DerivedWithBase Pasting PasteTree Duality PasteDual
  GraySupport GrayDual Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Dual.
Import ListNotations.

(* The coherence case of Kernel/Dual.v ([coh_dual_case]) for the pasting
   instance of D (pcd, pct, pcq of PasteDual.v), for tables of formers in which
   no head has a shape. Then the side condition of the kernel reads only pure
   syntax (variables and coherences), so the context and type of a coherence
   are pure, and the kernel judgment on them is Gray typing (TypingWith.v with
   gray_side). The pure part is GrayDual.v's theorem, applied to the
   coherence on its own variables; the arguments are then moved by the kernel
   lookup lemma. Only (DES)'s destructors have a shape, so this covers every
   table without (DES), BREP, FULL and SUB included. Kernel/DualShapes.v covers
   the tables with shapes. *)

Section Pure.
Context {K : Type}.

Fixpoint pure_ty (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B t u => pure_ty B /\ pure_tm t /\ pure_tm u
  end
with pure_tm (t : Tm K) : Prop :=
  match t with
  | var _ => True
  | coh D A s => pure_ctx D /\ pure_ty A /\ pure_sub s
  | cst _ => False
  | former _ _ _ => False
  end
with pure_ctx (G : Ctx K) : Prop :=
  match G with
  | empty => True
  | extend G A => pure_ctx G /\ pure_ty A
  end
with pure_sub (s : Sub K) : Prop :=
  match s with
  | sub_empty => True
  | sub_extend s t => pure_sub s /\ pure_tm t
  end.

Lemma pure_lookup s i : pure_sub s -> pure_tm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; intros p; [exact I|]. cbn [sub_lookup].
  destruct p as [ps pt]. destruct (Nat.eqb i (sub_len K s)); auto.
Qed.

Lemma pure_reorder_upto q s n : pure_sub s -> pure_sub (reorder_upto q s n).
Proof.
  intros p. induction n as [|n IH]; [exact I|]. cbn [reorder_upto pure_sub].
  split; [exact IH|]. destruct (Nat.ltb (q n) (sub_len K s)); apply pure_lookup, p.
Qed.

Lemma pure_reorder q s : pure_sub s -> pure_sub (reorder q s).
Proof. apply pure_reorder_upto. Qed.

Lemma pure_subst :
  (forall A s, pure_ty A -> pure_sub s -> pure_ty (subst_ty A s)) /\
  (forall t s, pure_tm t -> pure_sub s -> pure_tm (subst_tm K t s)) /\
  (forall G : Ctx K, True) /\
  (forall r s, pure_sub r -> pure_sub s -> pure_sub (compose K r s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose pure_ty pure_tm pure_sub] in *;
    try exact I; intuition eauto using pure_lookup.
Qed.

Lemma pure_id_sub n : pure_sub (id_sub_n K n).
Proof. induction n; cbn [id_sub_n pure_sub pure_tm]; tauto. Qed.

Lemma vo_pure (A : Ty K) : vo A -> pure_ty A.
Proof.
  induction A as [|B IH t u]; [exact (fun _ => I)|]. intros [hB [[i ->] [j ->]]].
  cbn [pure_ty pure_tm]. auto.
Qed.

Lemma pure_ctx_lookups (G : Ctx K) : (forall i A, lookup G i = Some A -> pure_ty A) -> pure_ctx G.
Proof.
  induction G as [|G IH A]; intros each; [exact I|]. cbn [pure_ctx]. split.
  - apply IH. intros i B found. apply (each i). cbn [lookup].
    destruct (Nat.eqb_spec i (len G)); [subst; pose proof (lookup_bound G _ B found); lia|exact found].
  - apply (each (len G)). apply last_lookup.
Qed.

Lemma pure_pcd (G : Ctx K) : pure_ctx (pcd G).
Proof. apply pure_ctx_lookups. intros i A found. apply vo_pure. unfold pcd in found. exact (ctx_of_vo _ _ _ found). Qed.

Lemma pure_pct G X : pure_ty X -> pure_ty (pct G X).
Proof. intros p. unfold pct. apply pure_subst; [exact p|]. apply pure_reorder, pure_id_sub. Qed.

Context (dk : K -> K).
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).

Lemma pure_dual :
  (forall A, pure_ty A -> pure_ty (dty A)) /\
  (forall t, pure_tm t -> pure_tm (dtm t)) /\
  (forall G : Ctx K, True) /\
  (forall s, pure_sub s -> pure_sub (dsub s)).
Proof.
  apply syntax_ind; intros; cbn [dual_ty dual_tm dual_sub pure_ty pure_tm pure_sub] in *; try exact I; try tauto.
  - destruct (Nat.eqb (dim K A) 0); cbn [pure_ty]; tauto.
  - split; [apply pure_pcd|]. split; [apply pure_pct; tauto|]. apply pure_reorder. tauto.
Qed.

(* Without shaped heads, shapes are exactly the pure terms. *)
Context (ro : K -> Data K -> option (rule K)).
Hypothesis no_shapes : forall k ix r, head ro k ix = Some r -> shape r = None.

Lemma shape_pure :
  (forall A, pure_ty A -> shape_ty ro A = Some A) /\
  (forall t, pure_tm t -> shape_tm ro t = Some t) /\
  (forall G, pure_ctx G -> shape_ctx ro G = Some G) /\
  (forall s, pure_sub s -> shape_sub ro s = Some s).
Proof.
  apply syntax_ind; intros; simpl in *;
    try reflexivity; try contradiction.
  - destruct H2 as (a & b & c). now rewrite (H a), (H0 b), (H1 c).
  - destruct H2 as (a & b & c). now rewrite (H a), (H0 b), (H1 c).
  - destruct H1 as [a b]. now rewrite (H a), (H0 b).
  - destruct H1 as [a b]. now rewrite (H a), (H0 b).
Qed.

Lemma pure_shape :
  (forall A A', shape_ty ro A = Some A' -> pure_ty A) /\
  (forall t t', shape_tm ro t = Some t' -> pure_tm t) /\
  (forall G G', shape_ctx ro G = Some G' -> pure_ctx G) /\
  (forall s s', shape_sub ro s = Some s' -> pure_sub s).
Proof.
  apply syntax_ind; intros; simpl in *;
    try exact I; try discriminate.
  - destruct (shape_ty ro A) eqn:ea, (shape_tm ro t) eqn:eb, (shape_tm ro u) eqn:ec; try discriminate. repeat split; eauto.
  - destruct (shape_ctx ro G) eqn:ea, (shape_ty ro A) eqn:eb, (shape_sub ro s) eqn:ec; try discriminate. repeat split; eauto.
  - destruct (head ro k ix) as [h|] eqn:found; [|discriminate].
    rewrite (no_shapes k ix h found) in H0. discriminate.
  - destruct (shape_ctx ro G) eqn:ea, (shape_ty ro A) eqn:eb; try discriminate. repeat split; eauto.
  - destruct (shape_sub ro s) eqn:ea, (shape_tm ro t) eqn:eb; try discriminate. repeat split; eauto.
Qed.

Lemma side_pure D A t u : kernel_side ro D A t u = true ->
  pure_ctx D /\ pure_ty A /\ pure_tm t /\ pure_tm u /\ gray_side D A t u = true.
Proof.
  unfold kernel_side, Kernel.Rules.coherence_case, operation_case, shape_side.
  destruct (shape_ctx ro D) eqn:ea, (shape_ty ro A) eqn:eb, (shape_tm ro t) eqn:ec, (shape_tm ro u) eqn:ed;
    try discriminate.
  pose proof (proj1 (proj2 (proj2 pure_shape)) _ _ ea) as pD.
  pose proof (proj1 pure_shape _ _ eb) as pA.
  pose proof (proj1 (proj2 pure_shape) _ _ ec) as pt.
  pose proof (proj1 (proj2 pure_shape) _ _ ed) as pu.
  rewrite (proj1 (proj2 (proj2 shape_pure)) D pD) in ea.
  rewrite (proj1 shape_pure A pA) in eb.
  rewrite (proj1 (proj2 shape_pure) t pt) in ec.
  rewrite (proj1 (proj2 shape_pure) u pu) in ed.
  injection ea as <-. injection eb as <-. injection ec as <-. injection ed as <-.
  intros side. unfold gray_side. auto.
Qed.

Lemma side_of_pure D A t u : pure_ctx D -> pure_ty A -> pure_tm t -> pure_tm u ->
  kernel_side ro D A t u = gray_side D A t u.
Proof.
  intros pD pA pt pu. unfold kernel_side, Kernel.Rules.coherence_case, operation_case, shape_side.
  rewrite (proj1 (proj2 (proj2 shape_pure)) D pD), (proj1 shape_pure A pA),
    (proj1 (proj2 shape_pure) t pt), (proj1 (proj2 shape_pure) u pu).
  reflexivity.
Qed.
End Pure.

(* On pure syntax the kernel judgment is Gray typing, in any world, for any table. *)
Section Transport.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).
Local Notation wfctx := (wf_ctx sig gray_side).
Local Notation wfty := (wf_ty sig gray_side).
Local Notation wftm := (wf_tm sig gray_side).
Local Notation wfsub := (wf_sub sig gray_side).

Fixpoint ok_wf_ctx w G (d : ok_ctx sig kit w G) {struct d} : pure_ctx G -> wfctx G
with ok_wf_ty w G A (d : ok_ty sig kit w G A) {struct d} : pure_ctx G -> pure_ty A -> wfty G A
with ok_wf_tm w G t A (d : ok_tm sig kit w G t A) {struct d} : pure_ctx G -> pure_tm t -> wftm G t A
with ok_wf_sub w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} : pure_ctx G -> pure_sub s -> wfsub G s D.
Proof.
  - destruct d as [|G A wf a]; intros p; [constructor|]. destruct p as [pG pA].
    constructor; [exact (ok_wf_ctx _ _ wf pG)|exact (ok_wf_ty _ _ _ a pG pA)].
  - destruct d as [G wf|G A t u dt du]; intros pG pA.
    + constructor. exact (ok_wf_ctx _ _ wf pG).
    + destruct pA as (_ & pt & pu). constructor; [exact (ok_wf_tm _ _ _ _ dt pG pt)|exact (ok_wf_tm _ _ _ _ du pG pu)].
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs]; intros pG pt.
    + constructor; [exact (ok_wf_ctx _ _ wf pG)|exact found].
    + destruct pt as (pD & pA & ps).
      constructor; [exact past|exact (ok_wf_ctx _ _ wf pD)|exact (ok_wf_ty _ _ _ a pD pA)| |exact (ok_wf_sub _ _ _ _ _ args pG ps)].
      destruct pA as (pA & pt & pu). now rewrite <- (side_of_pure (rule_of kit) D A t u pD pA pt pu).
    + destruct pt.
  - destruct d as [G ns wf marked|G s D t A ns ds dt marked]; intros pG ps.
    + constructor. exact (ok_wf_ctx _ _ wf pG).
    + destruct ps as [ps pt]. constructor; [exact (ok_wf_sub _ _ _ _ _ ds pG ps)|exact (ok_wf_tm _ _ _ _ dt pG pt)].
Qed.

Fixpoint wf_ok_ctx w G (d : wfctx G) {struct d} : pure_ctx G -> ok_ctx sig kit w G
with wf_ok_ty w G A (d : wfty G A) {struct d} : pure_ctx G -> pure_ty A -> ok_ty sig kit w G A
with wf_ok_tm w G t A (d : wftm G t A) {struct d} : pure_ctx G -> pure_tm t -> ok_tm sig kit w G t A
with wf_ok_sub w G s D (d : wfsub G s D) {struct d} : pure_ctx G -> pure_sub s -> ok_sub sig kit w G s D [].
Proof.
  - destruct d as [|G A wf a]; intros p; [constructor|]. destruct p as [pG pA].
    constructor; [exact (wf_ok_ctx w _ wf pG)|exact (wf_ok_ty w _ _ a pG pA)].
  - destruct d as [G wf|G A t u dt du]; intros pG pA.
    + constructor. exact (wf_ok_ctx w _ wf pG).
    + destruct pA as (_ & pt & pu). constructor; [exact (wf_ok_tm w _ _ _ dt pG pt)|exact (wf_ok_tm w _ _ _ du pG pu)].
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k wf v]; intros pG pt.
    + constructor; [exact (wf_ok_ctx w _ wf pG)|exact found].
    + destruct pt as (pD & pA & ps).
      constructor; [exact past|exact (wf_ok_ctx _ _ wf pD)|exact (wf_ok_ty _ _ _ a pD pA)| |exact (wf_ok_sub w _ _ _ args pG ps)].
      destruct pA as (pA & pt & pu). now rewrite (side_of_pure (rule_of kit) D A t u pD pA pt pu).
    + destruct pt.
  - destruct d as [G wf|G s D t A ds dt]; intros pG ps.
    + constructor; [exact (wf_ok_ctx w _ wf pG)|reflexivity].
    + destruct ps as [ps pt]. constructor; [exact (wf_ok_sub w _ _ _ ds pG ps)|exact (wf_ok_tm w _ _ _ dt pG pt)|reflexivity].
Qed.

(* A substitution without marks is checked entry by entry. *)
Fixpoint ok_sub_pointwise w (D : Ctx K) {struct D} : forall G s,
  ok_ctx sig kit w G -> closed_context D -> sub_len K s = len D ->
  (forall i A, lookup D i = Some A -> ok_tm sig kit w G (sub_lookup K s i) (subst_ty A s)) ->
  ok_sub sig kit w G s D [].
Proof.
  destruct D as [|D B]; intros G s wG closed ls at_i.
  - destruct s; [|discriminate]. constructor; [exact wG|reflexivity].
  - destruct s as [|s t]; [discriminate|]. injection ls as ls.
    pose proof (closed_context_prefix D B closed) as closed'.
    constructor; [|  |reflexivity].
    + apply (ok_sub_pointwise w D G s wG closed' ls). intros i A found.
      pose proof (lookup_bound D i A found) as bi.
      pose proof (at_i i A (lookup_extend D i A B found)) as h. cbn [sub_lookup] in h.
      destruct (Nat.eqb_spec i (sub_len K s)); [lia|].
      rewrite subst_ty_extend in h; [exact h|].
      apply (proj1 (scoped_mono i _)); [exact (closed' i A found)|lia].
    + pose proof (at_i (len D) B (last_lookup D B)) as h. cbn [sub_lookup] in h.
      rewrite ls, Nat.eqb_refl in h. rewrite subst_ty_extend in h; [exact h|].
      rewrite ls. exact (closed_context_last D B closed).
Qed.
End Transport.

Section CohCase.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit kit' : formers K).
Hypothesis no_shapes : forall k ix r, head (rule_of kit) k ix = Some r -> shape r = None.
(* About the constants of the signature, which the kernel judgment never types;
   all hold for Kernel/Names.v's signature (every constant is ⋆ and none is valid). *)
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).
Hypothesis const_ty_wf : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k).
Hypothesis const_args : forall k, coh_args_ty (const_ty sig k).
Context (dk : K -> K).
Hypothesis dk_ty : forall k, const_ty sig (dk k) = dual_ty dk (@pcd K) (@pct K) (@pcq K) (const_ty sig k).
Hypothesis dk_valid : forall k, valid sig k -> valid sig (dk k).

Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation alone D := (top sig [] (len D)).

Lemma coh_inversion G D X r T : wf_tm sig gray_side G (coh D X r) T ->
  { A : Ty K & { t : Tm K & { u : Tm K &
    ((X = arr A t u) * pasting D * wf_ctx sig gray_side D * wf_ty sig gray_side D X *
     (gray_side D A t u = true) * wf_sub sig gray_side G r D * (T = subst_ty X r))%type } } }.
Proof.
  intros d. remember (coh D X r) as c eqn:e. destruct d; try discriminate.
  injection e as e1 e2 e3. subst. exists A, t, u. repeat split; first [assumption|reflexivity].
Qed.

Lemma var_inversion G i T : wf_tm sig gray_side G (var i) T -> lookup G i = Some T.
Proof. intros d. remember (var i) as c eqn:e. destruct d; try discriminate. now injection e as ->. Qed.

Lemma reorder_vars q n j : j < n -> { i : nat | sub_lookup K (reorder q (id_sub_n K n)) j = var i }.
Proof.
  intros bj. unfold reorder. rewrite id_sub_len, reorder_upto_lookup by exact bj.
  rewrite id_sub_len. destruct (Nat.ltb (q j) n); rewrite lookup_id_sub; eexists; reflexivity.
Qed.

Lemma compose_id_left n (s : Sub K) : sub_len K s = n -> compose K (id_sub_n K n) s = s.
Proof.
  intros ls. apply sub_eq_lookup.
  - now rewrite compose_length, id_sub_len.
  - rewrite compose_length, id_sub_len. intros j bj.
    rewrite lookup_compose by (now rewrite id_sub_len). now rewrite lookup_id_sub.
Qed.

Theorem kernel_coh_dual : forall w G D A t u s,
  pasting D -> ok_ctx sig kit (alone D) D -> ok_ty sig kit (alone D) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> ok_sub sig kit w G s D [] ->
  ok_ctx sig kit' (alone D) (dctx D) -> ok_ty sig kit' (alone D) (dctx D) (dty (arr A t u)) ->
  ok_sub sig kit' (dworld w) (dctx G) (dsub s) (dctx D) [] ->
  ok_tm sig kit' (dworld w) (dctx G) (dtm (coh D (arr A t u) s)) (dty (subst_ty (arr A t u) s)).
Proof.
  intros w G D A t u s past wf a test args wf' a' args'.
  destruct (side_pure (rule_of kit) no_shapes D A t u test) as (pD & pA & pt & pu & side).
  set (n := len D).
  assert (pX : pure_ty (arr A t u)) by (cbn [pure_ty]; tauto).
  pose proof (ok_wf_ctx sig kit _ _ wf pD) as wD.
  pose proof (ok_wf_ty sig kit _ _ _ a pD pX) as wA.
  (* the coherence on its own variables, and its dual *)
  pose proof (id_sub_wf sig gray_side D wD) as wid.
  pose proof (wf_coh sig gray_side D D A t u (id_sub K D) past wD wA side wid) as c.
  pose proof (gray_dual_wf_tm sig closed const_ty_wf const_args dk dk_ty dk_valid _ _ _ c) as dc.
  change (dtm (coh D (arr A t u) (id_sub K D))) with
    (coh (pcd D) (pct D (dty (arr A t u))) (reorder (pcq D) (dsub (id_sub_n K n)))) in dc.
  change (id_sub K D) with (id_sub_n K n) in dc.
  rewrite dual_id_sub, (proj1 (subst_identity n)) in dc.
  set (rho := reorder (pcq D) (id_sub_n K n)) in dc.
  destruct (coh_inversion _ _ _ _ _ dc) as (A' & t' & u' & [[[[[[eX pcdp] wcd] wX] side'] wrho] eT]).
  (* the reordered arguments are rho followed by the dual arguments *)
  destruct (Kernel.Substitution.ok_sub_scope sig kit' _ _ _ _ _ args') as [_ ls].
  rewrite dual_ctx_len in ls. fold n in ls.
  assert (r_eq : reorder (pcq D) (dsub s) = compose K rho (dsub s)).
  { unfold rho. rewrite <- reorder_compose. now rewrite compose_id_left. }
  assert (lrho : sub_len K rho = n) by (unfold rho; now rewrite reorder_len, id_sub_len).
  assert (lpcd : len (pcd D) = n) by exact (pcd_len D (inhabits past)).
  pose proof (wf_ok_ctx sig kit' (alone (pcd D)) _ wcd (pure_pcd D)) as kcd.
  pose proof (ok_ctx_closed sig kit' _ _ kcd) as closed_pcd.
  pose proof (ok_ctx_closed sig kit' _ _ wf') as closed_dD.
  assert (pX' : pure_ty (arr A' t' u')).
  { rewrite <- eX. apply pure_pct. exact (proj1 (pure_dual dk) _ pX). }
  assert (sX' : scoped_ty n (arr A' t' u')).
  { pose proof (ok_ty_scope sig kit' _ _ _ (wf_ok_ty sig kit' (alone (pcd D)) _ _ (eq_rect _ _ wX _ eX) (pure_pcd D) pX')) as h.
    now rewrite lpcd in h. }
  (* the result *)
  change (dtm (coh D (arr A t u) s)) with (coh (pcd D) (pct D (dty (arr A t u))) (reorder (pcq D) (dsub s))).
  rewrite eX, r_eq.
  replace (dty (subst_ty (arr A t u) s)) with (subst_ty (arr A' t' u') (compose K rho (dsub s))).
  2:{ rewrite dual_subst_ty, eT, <- eX. rewrite eX. symmetry. apply subst_ty_assoc. now rewrite lrho. }
  apply ok_coh.
  - exact pcdp.
  - exact kcd.
  - rewrite <- eX. exact (wf_ok_ty sig kit' _ _ _ wX (pure_pcd D) (eq_rect_r pure_ty pX' eX)).
  - destruct pX' as (pA' & pt' & pu').
    now rewrite (side_of_pure (rule_of kit') (pcd D) A' t' u' (pure_pcd D) pA' pt' pu').
  - apply ok_sub_pointwise; [exact (ok_sub_ambient sig kit' _ _ _ _ _ args')|exact closed_pcd| |].
    + now rewrite compose_length, lrho, lpcd.
    + intros j T' fT'.
      pose proof (lookup_bound _ j T' fT') as bj. rewrite lpcd in bj.
      destruct (reorder_vars (pcq D) n j bj) as [i ei]. fold rho in ei.
      pose proof (typed_sub_lookup sig gray_side closed _ _ _ wrho wcd j T' fT') as h.
      rewrite ei in h. apply var_inversion in h.
      pose proof (ok_lookup_sub sig kit' _ _ _ _ _ args' closed_dD i _ h) as k.
      rewrite lookup_compose by lia. rewrite ei. cbn [subst_tm].
      rewrite subst_ty_assoc in k; [exact k|].
      rewrite lrho. apply (proj1 (scoped_mono j n)); [exact (closed_pcd j T' fT')|lia].
Qed.
End CohCase.

(* The transfer theorem for the pasting instance and the dual table, for any
   table without shaped heads. Left as premises: the index condition (local,
   one per former; Kernel/DualIndex.v) and the invariance of the marks
   (Kernel/DualMarks.v). Kernel/Names.v's table has (DES) and so has shaped
   heads: Kernel/DualTable.v is the theorem for it. *)
Section Instance.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).
Hypothesis no_shapes : forall k ix r, head (rule_of kit) k ix = Some r -> shape r = None.
Hypothesis closed : forall k, scoped_ty 0 (const_ty sig k).
Hypothesis const_ty_wf : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k).
Hypothesis const_args : forall k, coh_args_ty (const_ty sig k).
Context (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Hypothesis dk_ty : forall k, const_ty sig (dk k) = dual_ty dk (@pcd K) (@pct K) (@pcq K) (const_ty sig k).
Hypothesis dk_valid : forall k, valid sig k -> valid sig (dk k).

Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation ddata := (dual_data dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) kit).

Lemma pasting_data_invol ix : coh_args_data ix -> ddata (ddata ix) = ix.
Proof.
  destruct (dual_invol dk (@pcd K) (@pct K) (@pcq K) dk_invol
    (fun G _ => inhabits (pcd_pasting G)) pcd_invol pcd_len
    (fun G A p _ => pct_invol G A p) (fun G A _ => pct_dual dk G A) pcq_range pcq_invol)
    as (_ & _ & _ & _ & hd).
  apply hd.
Qed.

Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args sig ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).
Hypothesis judge_dual : forall w G t A, good sig w -> ok_tm sig kit w G t A ->
  kernel_judge sig dkit (dworld w) (dctx G) (dtm t) = kernel_judge sig kit w G t.
Hypothesis object_dual : forall w G t A h, good sig w -> ok_tm sig kit w G t A ->
  object_ok sig dkit (dworld w) h (dtm t) = object_ok sig kit w h t.

Theorem kernel_dual_tm w G t A : good sig w -> ok_tm sig kit w G t A ->
  ok_tm sig dkit (dworld w) (dctx G) (dtm t) (dty A).
Proof.
  intros gw d.
  refine (dual_ok_tm sig kit dkit dk (@pcd K) (@pct K) (@pcq K) _ index_args judge_dual object_dual
            (kernel_coh_dual sig kit dkit no_shapes closed const_ty_wf const_args dk dk_ty dk_valid)
            w G t A d gw).
  intros k ix r env found hs.
  exact (dual_kit_head sig dk (@pcd K) (@pct K) (@pcq K) dk_invol pasting_data_invol kit k ix r
           (proj1 (index_args k ix r found (ok_premises_args sig kit index_args _ _ _ _ hs))) found).
Qed.

(* At the starting worlds, where [good] holds. *)
Corollary kernel_dual_top ms G t A : ok_tm sig kit (top sig ms (len G)) G t A ->
  ok_tm sig dkit (top sig ms (len G)) (dctx G) (dtm t) (dty A).
Proof.
  intros d. pose proof (kernel_dual_tm _ G t A (good_top sig ms (len G)) d) as e.
  now rewrite dual_top in e.
Qed.
End Instance.
