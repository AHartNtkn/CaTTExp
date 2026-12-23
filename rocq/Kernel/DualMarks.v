From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst DerivedWithBase Pasting PasteTree Duality PasteDual
  GraySupport GrayDual GrayMarks Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution
  Kernel.Dual Kernel.DualCoh.
Import ListNotations.

(* Invariance of the marks that the kernel finds (the premises [judge_dual]
   and [object_dual] of Kernel/Dual.v) for the pasting instance of D and the
   dual table [dual_kit kit]. The dual table reads hooks and evidence through
   D, so every clause except the coherence clause is invariant because D is an
   involution on syntax with its coherences' arguments ([good] worlds, typed
   terms). [object_dual] needs no typing at all. *)

Section Raw.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).

Lemma pinvol :
  (forall A, coh_args_ty A -> dty (dty A) = A) /\
  (forall t, coh_args_tm t -> dtm (dtm t) = t) /\
  (forall G, coh_args_ctx G -> dctx (dctx G) = G) /\
  (forall s, coh_args_sub s -> dsub (dsub s) = s) /\
  (forall d, coh_args_data d -> dual_data dk (@pcd K) (@pct K) (@pcq K) (dual_data dk (@pcd K) (@pct K) (@pcq K) d) = d).
Proof.
  exact (dual_invol dk (@pcd K) (@pct K) (@pcq K) dk_invol
    (fun G _ => inhabits (pcd_pasting G)) pcd_invol pcd_len
    (fun G A p _ => pct_invol G A p) (fun G A _ => pct_dual dk G A) pcq_range pcq_invol).
Qed.

Lemma args_reorder q (s : Sub K) : coh_args_sub s -> coh_args_sub (reorder q s).
Proof.
  intros h. unfold reorder. generalize (sub_len K s). intros n. induction n as [|n IH]; [exact I|].
  cbn [reorder_upto coh_args_sub]. split; [exact IH|].
  destruct (Nat.ltb (q n) (sub_len K s)); apply (args_lookup sig); exact h.
Qed.

Lemma dual_args :
  (forall A, coh_args_ty A -> coh_args_ty (dty A)) /\
  (forall t, coh_args_tm t -> coh_args_tm (dtm t)) /\
  (forall G, coh_args_ctx G -> coh_args_ctx (dctx G)) /\
  (forall s, coh_args_sub s -> coh_args_sub (dsub s)) /\
  (forall d, coh_args_data d -> coh_args_data (dual_data dk (@pcd K) (@pct K) (@pcq K) d)).
Proof.
  apply syntax_data_ind; intros; simpl dual_ty in *; simpl dual_tm in *; simpl dual_ctx in *;
    simpl dual_sub in *; simpl dual_data in *; simpl coh_args_ty in *; simpl coh_args_tm in *;
    simpl coh_args_ctx in *; simpl coh_args_sub in *; simpl coh_args_data in *; try exact I.
  - match goal with |- context [Nat.eqb (dim K ?B) 0] => destruct (Nat.eqb (dim K B) 0) end; simpl coh_args_ty; tauto.
  - match goal with H : inhabited (pasting ?G0) /\ _ /\ sub_len _ ?s0 = _ /\ _ |- _ =>
      rename G0 into G, s0 into s; destruct H as (p & a & l & r) end.
    split; [exact (inhabits (pcd_pasting G))|].
    split; [unfold pct; apply (args_subst sig); [auto|apply args_reorder, args_id]|].
    split; [rewrite reorder_len; transitivity (len G); [rewrite <- l; exact (dual_sub_len dk (@pcd K) (@pct K) (@pcq K) s)|symmetry; exact (pcd_len G p)]|apply args_reorder; auto].
  - tauto.
  - tauto.
  - tauto.
  - tauto.
  - tauto.
  - tauto.
  - tauto.
Qed.

Lemma good_dual w : good sig w -> good sig (dworld w).
Proof. unfold good, dual_world. cbn [values]. apply dual_args. Qed.

Lemma dworld_invol w : good sig w -> dworld (dworld w) = w.
Proof.
  intros g. destruct w as [gv am sz vs]. unfold dual_world. cbn [given ambient size values].
  unfold good in g. cbn [values] in g. now rewrite (proj1 (proj2 (proj2 (proj2 pinvol))) vs g).
Qed.

Lemma scoped_iff_tm n t : coh_args_tm t -> tm_scoped n (dtm t) = tm_scoped n t.
Proof.
  intros h. apply eq_true_iff_eq. rewrite !(proj1 (proj2 (scope_test n))). split.
  - intros s. rewrite <- (proj1 (proj2 pinvol) t h). now apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K) n).
  - apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K) n).
Qed.

Lemma scoped_iff_ty n A : coh_args_ty A -> ty_scoped n (dty A) = ty_scoped n A.
Proof.
  intros h. apply eq_true_iff_eq. rewrite !(proj1 (scope_test n)). split.
  - intros s. rewrite <- (proj1 pinvol A h). now apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K) n).
  - apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K) n).
Qed.

Lemma scoped_iff_sub n s : coh_args_sub s -> sub_scoped n (dsub s) = sub_scoped n s.
Proof.
  intros h. apply eq_true_iff_eq. rewrite !(proj2 (proj2 (proj2 (scope_test n)))). split.
  - intros e. rewrite <- (proj1 (proj2 (proj2 (proj2 pinvol))) s h). now apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K) n).
  - apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K) n).
Qed.

Lemma declared_dual ms t : declared_grades ms (dtm t) = declared_grades ms t.
Proof. destruct t; reflexivity. Qed.

Lemma endpoints_dual A : endpoints (dty A) = option_map (fun '(a, b) => (dtm a, dtm b)) (endpoints A).
Proof.
  induction A as [|B IH t u]; [reflexivity|].
  destruct B as [|B' a b]; [reflexivity|].
  assert (e : exists Y x y, dty (arr B' a b) = arr Y x y).
  { change (dty (arr B' a b)) with (if Nat.eqb (dim K B') 0 then arr (dty B') (dtm a) (dtm b)
      else arr (dty B') (dtm b) (dtm a)). destruct (Nat.eqb _ 0); eauto. }
  destruct e as (Y & x & y & e).
  transitivity (endpoints (dty (arr B' a b))); [|exact IH].
  change (dty (arr (arr B' a b) t u)) with (if Nat.eqb (dim K (arr B' a b)) 0
    then arr (dty (arr B' a b)) (dtm t) (dtm u) else arr (dty (arr B' a b)) (dtm u) (dtm t)).
  rewrite e. destruct (Nat.eqb _ 0); reflexivity.
Qed.
End Raw.

Section Table.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) kit).

(* object_dual: for every world with its arguments and every term with them. *)
Theorem object_dual_args w h t : good sig w -> coh_args_tm t ->
  object_ok sig dkit (dworld w) h (dtm t) = object_ok sig kit w h t.
Proof.
  intros g a. unfold object_ok, grades. rewrite dual_room, (scoped_iff_tm sig dk dk_invol _ t a).
  destruct (tm_scoped (room sig w) t); [|reflexivity]. unfold dual_world. cbn [ambient values].
  rewrite <- dual_subst_tm. unfold object_grades. rewrite declared_dual.
  cbn [hook dual_kit]. destruct (hook kit) as [hk|]; [|reflexivity]. cbn [option_map dual_hooks object_hook].
  rewrite (proj1 (proj2 (pinvol sig dk dk_invol))); [reflexivity|].
  apply (args_subst sig); [exact a|exact g].
Qed.

Lemma object_rule_dual w A : good sig w -> coh_args_ty A ->
  object_rule sig dkit (dworld w) (dty A) = object_rule sig kit w A.
Proof.
  intros g a. unfold object_rule. rewrite endpoints_dual, dual_ty_dim.
  assert (ea : forall x y, endpoints A = Some (x, y) -> coh_args_tm y).
  { clear -a. induction A as [|B IH t u]; [discriminate|]. destruct a as [aB [at' au]].
    destruct B as [|B' b c]; [intros x y e; cbn [endpoints] in e; injection e as -> ->; exact au|exact (IH aB)]. }
  destruct (endpoints A) as [[x y]|] eqn:e; [|reflexivity]. cbn [option_map].
  now rewrite (object_dual_args w _ y g (ea x y eq_refl)).
Qed.

Lemma object_verdict_dual w A v : good sig w -> coh_args_ty A ->
  object_verdict sig dkit (dworld w) (dty A) v = object_verdict sig kit w A v.
Proof. intros g a. unfold object_verdict. now rewrite object_rule_dual, dual_ty_dim. Qed.

Lemma hooked_dual w t A : good sig w -> coh_args_tm t -> coh_args_ty A ->
  hooked sig dkit (dworld w) (dtm t) (dty A) = hooked sig kit w t A.
Proof.
  intros g at' aA. unfold hooked. cbn [hook dual_kit]. destruct (hook kit) as [hk|]; [|reflexivity].
  cbn [option_map dual_hooks cell_hook]. rewrite dual_room, (scoped_iff_tm sig dk dk_invol _ t at'),
    (scoped_iff_ty sig dk dk_invol _ A aA).
  destruct (tm_scoped _ t && ty_scoped _ A); [|reflexivity].
  unfold dual_world. cbn [values]. rewrite <- dual_subst_tm, <- dual_subst_ty.
  rewrite (proj1 (proj2 (pinvol sig dk dk_invol))), (proj1 (pinvol sig dk dk_invol)); [reflexivity| |].
  - apply (args_subst sig); [exact aA|exact g].
  - apply (args_subst sig); [exact at'|exact g].
Qed.

Lemma evidence_dual w G t : good sig w -> coh_args_ctx G -> coh_args_tm t ->
  evidence dkit (dworld w) (dctx G) (dtm t) = evidence kit w G t.
Proof.
  intros g aG at'. cbn [evidence dual_kit].
  rewrite (dworld_invol sig dk dk_invol w g), (proj1 (proj2 (proj2 (pinvol sig dk dk_invol))) G aG),
    (proj1 (proj2 (pinvol sig dk dk_invol)) t at'). reflexivity.
Qed.

(* The coherence clause, for a coherence whose arguments have their marks
   unchanged by D. *)
Lemma coh_type_dual (D : Ctx K) (Y : Ty K) (r : Sub K) : inhabited (pasting D) ->
  scoped_ty (len D) Y -> sub_len K r = len D ->
  subst_ty (pct D Y) (reorder (pcq D) r) = subst_ty Y r.
Proof.
  intros p sY lr. unfold pct. set (n := len D) in *.
  assert (lenp : len (pcd D) = n) by exact (pcd_len D p).
  assert (pp : inhabited (pasting (pcd D))) by exact (inhabits (pcd_pasting D)).
  rewrite subst_ty_assoc by (now rewrite reorder_len, id_sub_len).
  refine (proj1 (subst_agree sig n _ _ _) Y sY).
  intros i bi.
  assert (bq : pcq (pcd D) i < n) by (rewrite <- lenp; apply pcq_range; [exact pp|lia]).
  rewrite lookup_compose by (now rewrite reorder_len, id_sub_len).
  rewrite (PasteDual.reorder_id_lookup _ n i bi bq). cbn [subst_tm].
  unfold reorder. rewrite reorder_upto_lookup by (rewrite lr; exact bq).
  assert (bq' : pcq D (pcq (pcd D) i) < n) by exact (pcq_range D _ p bq).
  rewrite lr, (proj2 (Nat.ltb_lt _ _) bq').
  now rewrite (pcq_invol D i p bi).
Qed.
End Table.

Section Judge.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation ddata := (dual_data dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation drule := (dual_rule sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dpremise := (dual_premise sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) kit).
Local Notation alone D := (top sig [] (len D)).

Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args sig ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).

(* The one clause left: the marks that a coherence gets from the Gray side
   condition, given that its arguments' marks are unchanged by D. *)
Definition coherence_invariant : Prop := forall w G D A t u s,
  good sig w -> pasting D -> ok_ctx sig kit (alone D) D -> ok_ty sig kit (alone D) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> ok_sub sig kit w G s D [] ->
  kernel_judges sig dkit (dworld w) (dctx G) (dsub s) = kernel_judges sig kit w G s ->
  kernel_coherence sig dkit (dworld w) (pcd D) (pct D (dty (arr A t u)))
    (kernel_judges sig dkit (dworld w) (dctx G) (reorder (pcq D) (dsub s))) (reorder (pcq D) (dsub s)) =
  kernel_coherence sig kit w D (arr A t u) (kernel_judges sig kit w G s) s.
Hypothesis coherence_dual : coherence_invariant.

Definition items_inv (kt : formers K) (env : world K) p ix (hs : list (premise K)) : bool :=
  forallb (fun h =>
    match h with
    | has_item D ns n _ _ true => jinv (judge_item sig kt (premise_world sig p env ns D) D ix n)
    | _ => true
    end) hs.

Lemma lifts_items kt w env ix s r : lifts_inv sig kt w env ix s r =
  (is_lift r && (Nat.leb (parameters r) (sub_len K s) && sub_scoped (room sig w) s)) &&
  items_inv kt env (parameters r) ix (premises r).
Proof. reflexivity. Qed.

Local Notation data_invol := (pasting_data_invol sig dk dk_invol).

Lemma further_dual w G t A : good sig w -> coh_args_ctx G -> coh_args_tm t -> coh_args_ty A ->
  further sig dkit (dworld w) (dctx G) (dtm t) (dty A) = further sig kit w G t A.
Proof.
  intros g aG at' aA. unfold further.
  now rewrite (hooked_dual sig kit dk dk_invol w t A g at' aA), (evidence_dual sig kit dk dk_invol w G t g aG at').
Qed.

Lemma judges_snoc kt w G r t : kernel_judges sig kt w G (sub_extend r t) = kernel_judges sig kt w G r ++ [kernel_judge sig kt w G t].
Proof. reflexivity. Qed.

Fixpoint judge_tm w G t A (d : ok_tm sig kit w G t A) {struct d} : good sig w ->
  kernel_judge sig dkit (dworld w) (dctx G) (dtm t) = kernel_judge sig kit w G t
with judge_sub w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} : good sig w ->
  kernel_judges sig dkit (dworld w) (dctx G) (dsub s) = kernel_judges sig kit w G s
with judge_premises env p ix hs (d : ok_premises sig kit env p ix hs) {struct d} : good sig env ->
  items_inv dkit (dworld env) p (ddata ix) (map dpremise hs) = items_inv kit env p ix hs.
Proof.
  - intros gw.
    pose proof (ok_tm_args sig kit index_args _ _ _ _ d) as [at' aA].
    pose proof (ok_ctx_args sig kit index_args _ _ (ok_tm_ambient sig kit _ _ _ _ d)) as aG.
    pose proof (ok_candidate sig kit _ _ _ _ d) as cand.
    rewrite !judge_unfolds, cand.
    assert (dcand : candidate sig dkit (dctx G) (dtm t) = Some (dty A)).
    { destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs].
      - cbn [dual_tm candidate]. now rewrite (dual_ctx_lookup dk (@pcd K) (@pct K) (@pcq K)), found.
      - change (dtm (coh D (arr A t u) s)) with (coh (pcd D) (pct D (dty (arr A t u))) (reorder (pcq D) (dsub s))).
        cbn [candidate]. f_equal. rewrite (dual_subst_ty dk (@pcd K) (@pct K) (@pcq K)). apply coh_type_dual; [exact (inhabits past)| |].
        + apply (dual_scoped dk (@pcd K) (@pct K) (@pcq K)).
          exact (ok_ty_scope sig kit _ _ _ a).
        + rewrite (dual_sub_len dk (@pcd K) (@pct K) (@pcq K)). exact (proj2 (Kernel.Substitution.ok_sub_scope sig kit _ _ _ _ _ args)).
      - destruct at' as [aix _].
        change (dtm (former k ix s)) with (former (dk k) (ddata ix) (dsub s)). unfold candidate.
        rewrite (dual_kit_head sig dk _ _ _ dk_invol data_invol kit k ix r aix found).
        cbn [option_map]. now rewrite (dual_subst_ty dk (@pcd K) (@pct K) (@pcq K)). }
    rewrite dcand, (object_verdict_dual sig kit dk dk_invol w A _ gw aA), (further_dual w G t A gw aG at' aA).
    f_equal. f_equal.
    destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs].
    + reflexivity.
    + change (dtm (coh D (arr A t u) s)) with (coh (pcd D) (pct D (dty (arr A t u))) (reorder (pcq D) (dsub s))).
      cbn [own_marks]. apply coherence_dual; try assumption. exact (judge_sub _ _ _ _ _ args gw).
    + destruct at' as [aix as'].
      change (dtm (former k ix s)) with (former (dk k) (ddata ix) (dsub s)). unfold own_marks.
      rewrite (dual_kit_head sig dk _ _ _ dk_invol data_invol kit k ix r aix found), found.
      rewrite !lifts_items. cbn [dual_rule declared is_lift parameters premises].
      rewrite dual_sub_len, dual_room, (scoped_iff_sub sig dk dk_invol _ s as'), (judge_sub _ _ _ _ _ args gw),
        dual_argument_world.
      change (argument_world sig w (kernel_judges sig kit w G s) s r) with (premises_at sig kit w G s r).
      now rewrite (judge_premises _ _ _ _ hs (good_premises_at sig kit index_args w G s _ _ r gw args)).
  - intros gw. destruct d as [G ns wf marked|G s D t A ns ds dt marked]; [reflexivity|].
    change (dsub (sub_extend s t)) with (sub_extend (dsub s) (dtm t)). rewrite !judges_snoc.
    now rewrite (judge_sub _ _ _ _ _ ds gw), (judge_tm _ _ _ _ dt gw).
  - intros ge. destruct d as [p ix|p ix D ns rest wf drest|p ix D ns A rest a drest
      |p ix D ns t A tags rest dt marks drest|p ix D ns s E ks rest ds drest
      |p ix D ns n t A tags lifted rest found dt marks drest]; cbn [map items_inv forallb dual_premise];
      try reflexivity; try exact (judge_premises _ _ _ _ drest ge).
    fold (items_inv dkit (dworld env) p (ddata ix) (map dpremise rest)) (items_inv kit env p ix rest).
    rewrite (judge_premises _ _ _ _ drest ge). destruct lifted; [|reflexivity]. f_equal. f_equal.
    rewrite dual_premise_world.
    rewrite (judge_item_term sig dkit _ _ _ n (dtm t)) by (now rewrite dual_item, found).
    rewrite (judge_item_term sig kit _ _ _ n t found).
    exact (judge_tm _ _ _ _ dt (good_premise_world sig _ _ _ _ ge)).
Qed.
End Judge.

(* The premises [judge_dual] and [object_dual] of Kernel/DualCoh.v's
   transfer theorem, for the dual table, from [coherence_dual]. *)
Section Premises.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) kit).
Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args sig ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).

Theorem object_dual w G t A h : good sig w -> ok_tm sig kit w G t A ->
  object_ok sig dkit (dworld w) h (dtm t) = object_ok sig kit w h t.
Proof.
  intros gw d. exact (object_dual_args sig kit dk dk_invol w h t gw (proj1 (ok_tm_args sig kit index_args _ _ _ _ d))).
Qed.

Theorem judge_dual (coherence_dual : coherence_invariant sig kit dk) w G t A : good sig w -> ok_tm sig kit w G t A ->
  kernel_judge sig dkit (dworld w) (dctx G) (dtm t) = kernel_judge sig kit w G t.
Proof. intros gw d. exact (judge_tm sig kit dk dk_invol index_args coherence_dual w G t A d gw). Qed.
End Premises.

(* Factors that agree *)
Definition feq (f' f : factor) : Prop :=
  factor_dim f' = factor_dim f /\ factor_marks f' = factor_marks f /\ forall h, target_grpd f' h = target_grpd f h.

Lemma ps_factor_feq fs' fs : Forall2 feq fs' fs -> forall seen, ps_factor seen fs' = ps_factor seen fs.
Proof.
  induction 1 as [|f' f fs' fs (d & m & _) _ IH]; intros seen; [reflexivity|]. cbn [ps_factor].
  unfold positive. now rewrite d, m, IH.
Qed.

Lemma obj_segment_feq fs' fs : Forall2 feq fs' fs -> forall g, obj_segment g fs' = obj_segment g fs.
Proof.
  induction 1 as [|f' f fs' fs (d & _ & o) _ IH]; intros g; [reflexivity|]. cbn [obj_segment].
  now rewrite d, o, IH.
Qed.

Lemma existsb_feq (P : factor -> bool) fs' fs : (forall f' f, feq f' f -> P f' = P f) ->
  Forall2 feq fs' fs -> existsb P fs' = existsb P fs.
Proof. intros hP. induction 1; [reflexivity|]. cbn [existsb]. now rewrite (hP _ _ H), IHForall2. Qed.

Lemma forallb_feq (P : factor -> bool) fs' fs : (forall f' f, feq f' f -> P f' = P f) ->
  Forall2 feq fs' fs -> forallb P fs' = forallb P fs.
Proof. intros hP. induction 1; [reflexivity|]. cbn [forallb]. now rewrite (hP _ _ H), IHForall2. Qed.

Lemma gray_inv_feq fs' fs : Forall2 feq fs' fs -> gray_inv fs' = gray_inv fs.
Proof.
  intros r. unfold gray_inv.
  rewrite (existsb_feq _ fs' fs) by (exact r || (intros f' f (d & m & _); unfold positive; now rewrite d, m)).
  rewrite (forallb_feq _ fs' fs) by (exact r || (intros f' f (d & m & _); unfold positive; now rewrite d, m)).
  now rewrite (ps_factor_feq _ _ r), (obj_segment_feq _ _ r).
Qed.

Lemma gray_ps_feq fs' fs : Forall2 feq fs' fs -> gray_ps fs' = gray_ps fs.
Proof.
  intros r. unfold gray_ps. rewrite (gray_inv_feq _ _ r).
  now rewrite (existsb_feq _ fs' fs) by (exact r || (intros f' f (d & m & _); unfold positive; now rewrite d, m)).
Qed.

Lemma forallb_seteq {A} (P : A -> bool) X Y : seteq X Y -> forallb P X = forallb P Y.
Proof.
  intros e. apply eq_true_iff_eq. rewrite !forallb_forall. split; intros h x i; apply h; apply e; exact i.
Qed.

Section Coherence.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (dk : K -> K).
Hypothesis dk_invol : forall k, dk (dk k) = k.
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dsub := (dual_sub dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) kit).
Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args sig ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).
(* Both cases of the Gray side condition are invariant, not only their disjunction. *)
Lemma gray_cases_dual D A t u A' t' u' : inhabited (pasting D) -> coh_args_ty (arr A t u) ->
  pct D (dty (arr A t u)) = arr A' t' u' ->
  gray_coherence (pcd D) A' t' u' = gray_coherence D A t u /\
  gray_operation (pcd D) A' t' u' = gray_operation D A t u /\ dim K A' = dim K A.
Proof.
  intros p [hA [ht hu]] eq.
  set (r := reorder (pcq (pcd D)) (id_sub_n K (len D))).
  assert (rn : renames r (pcq (pcd D))) by exact (renames_pct D p).
  change (pct D (dty (arr A t u))) with (subst_ty (dty (arr A t u)) r) in eq.
  destruct (supports_dual dk) as [STy [STm _]].
  destruct A as [|B a b].
  - cbn [dual_ty dim Nat.eqb subst_ty] in eq. injection eq as <- <- <-.
    split; [reflexivity|]. split; [|reflexivity].
    unfold gray_operation. rewrite (tensor_dim_dual _ _ _ (homs_rel D p)), (objects_pcd D p).
    destruct (objects_shape D p) as [rest e]. rewrite e.
    assert (inos : forall o, In o (0 :: rest) -> pcq (pcd D) o = o) by (intros o i; apply sg_objects; [exact p|now rewrite e]).
    rewrite (var_at_dual dk r _ t _ rn (sg_inj D)), (var_at_dual dk r _ u _ rn (sg_inj D)); [reflexivity| |].
    all: apply inos; first [now left|apply last_in; discriminate].
  - assert (e1 : dty (arr (arr B a b) t u) = arr (dty (arr B a b)) (dtm u) (dtm t)) by reflexivity.
    rewrite e1 in eq.
    change (subst_ty (arr (dty (arr B a b)) (dtm u) (dtm t)) r) with
      (arr (subst_ty (dty (arr B a b)) r) (subst_tm K (dtm u) r) (subst_tm K (dtm t) r)) in eq.
    remember (subst_ty (dty (arr B a b)) r) as Y eqn:eY.
    injection eq as eA <- <-. subst A'.
    destruct (STy (arr B a b) hA r (pcq (pcd D)) rn) as [TB _].
    rewrite <- eY in TB.
    assert (h1 : term_support (subst_tm K (dtm u) r) Y ≈ ren (pcq (pcd D)) (term_support u (arr B a b))).
    { unfold term_support. rewrite ren_app. apply seteq_app; [now apply STm|exact TB]. }
    assert (h2 : term_support (subst_tm K (dtm t) r) Y ≈ ren (pcq (pcd D)) (term_support t (arr B a b))).
    { unfold term_support. rewrite ren_app. apply seteq_app; [now apply STm|exact TB]. }
    pose proof (coherence_case_dual dk D p (arr B a b) r _ _ _ _ rn h1 h2) as cc. rewrite <- eY in cc.
    pose proof (ends_ok_dual dk D p (arr B a b) r rn) as en. rewrite <- eY in en.
    assert (dA : dim K Y = dim K (arr B a b)).
    { rewrite eY, subst_ty_dim. apply dual_ty_dim. }
    destruct (subst_dty_arr dk B a b r) as (X & y & z & ex). rewrite ex in eY. subst Y.
    split; [exact cc|]. split; [|exact dA].
    unfold gray_operation. rewrite en, dA, (tensor_dim_dual _ _ _ (homs_rel D p)).
    pose proof (down_dual D p _ _ h1) as d1. pose proof (down_dual D p _ _ h2) as d2.
    pose proof (down_dual D p _ _ (boundary_dual _ (sg_inj D) _ _ (homs_rel D p) false)) as b1.
    pose proof (down_dual D p _ _ (boundary_dual _ (sg_inj D) _ _ (homs_rel D p) true)) as b2.
    simpl negb in b1, b2.
    rewrite (support_eqb_seteq _ _ _ _ d1 b1), (support_eqb_seteq _ _ _ _ d2 b2), !support_eqb_ren by exact (sg_inj D).
    f_equal. f_equal. apply andb_comm.
Qed.

Lemma shape_side_pure ro f (D : Ctx K) A t u : pure_ctx D -> pure_ty A -> pure_tm t -> pure_tm u ->
  shape_side ro f D A t u = f D A t u.
Proof.
  intros pD pA pt pu. unfold shape_side.
  now rewrite (proj1 (proj2 (proj2 (shape_pure ro))) D pD), (proj1 (shape_pure ro) A pA),
    (proj1 (proj2 (shape_pure ro)) t pt), (proj1 (proj2 (shape_pure ro)) u pu).
Qed.

Lemma nth_judges kt w G (r : Sub K) i : nth i (kernel_judges sig kt w G r) no_marks =
  if Nat.ltb i (sub_len K r) then kernel_judge sig kt w G (sub_lookup K r i) else no_marks.
Proof.
  induction r as [|r IH x]; [destruct i; reflexivity|].
  rewrite judges_snoc. cbn [sub_len sub_lookup].
  pose proof (judges_length sig kt w G r) as l.
  destruct (Nat.ltb_spec i (sub_len K r)) as [b|b].
  - rewrite app_nth1 by lia. rewrite IH; cbv beta iota.
    rewrite (proj2 (Nat.ltb_lt _ _)) by lia. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia.
  - rewrite app_nth2 by lia. rewrite l.
    destruct (Nat.eqb_spec i (sub_len K r)) as [->|ne].
    + rewrite Nat.sub_diag, (proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
    + rewrite (proj2 (Nat.ltb_ge _ _)) by lia. destruct (i - sub_len K r) as [|[|m]] eqn:d; [lia|reflexivity..].
Qed.

Lemma nth_error_terms (r : Sub K) i : nth_error (sub_terms sig r) i =
  if Nat.ltb i (sub_len K r) then Some (sub_lookup K r i) else None.
Proof.
  induction r as [|r IH x]; [destruct i; reflexivity|]. cbn [sub_terms sub_len sub_lookup].
  assert (l : length (sub_terms sig r) = sub_len K r).
  { clear. induction r as [|r IH x]; [reflexivity|]. cbn [sub_terms sub_len]. rewrite length_app, IH. cbn. lia. }
  destruct (Nat.ltb_spec i (sub_len K r)) as [b|b].
  - rewrite nth_error_app1 by lia. rewrite IH; cbv beta iota.
    rewrite (proj2 (Nat.ltb_lt _ _)) by lia. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia.
  - rewrite nth_error_app2 by lia. rewrite l.
    destruct (Nat.eqb_spec i (sub_len K r)) as [->|ne].
    + rewrite Nat.sub_diag, (proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
    + rewrite (proj2 (Nat.ltb_ge _ _)) by lia. destruct (i - sub_len K r) as [|[|m]] eqn:d; [lia|reflexivity..].
Qed.

Lemma factors_rel kt kt' w w' cs cs' js js' args args' (sg : nat -> nat) :
  (forall v, cell_dim cs' (sg v) = cell_dim cs v) ->
  (forall v, nth (sg v) js' no_marks = nth v js no_marks) ->
  forall os g, (forall o h, In o os ->
     match nth_error args' o with Some x => object_ok sig kt' w' h x | None => false end =
     match nth_error args o with Some x => object_ok sig kt w h x | None => false end) ->
  Forall2 feq (kernel_factors sig kt' w' cs' js' args' os (map sg g)) (kernel_factors sig kt w cs js args os g).
Proof.
  intros cd jd os. induction os as [|o os IH]; intros g og; [constructor|].
  destruct g as [|v g]; [constructor|]. cbn [map kernel_factors]. constructor.
  - split; [apply cd|]. split; [apply jd|]. intros h. cbn [target_grpd]. apply og. now left.
  - apply IH. intros o' h i. apply og. now right.
Qed.

(* What the coherence clause needs of the side condition: each of its cases is
   invariant. For tables without shapes it is [pure_cases], for the others
   Kernel/DualShapes.v has it. *)
Definition cases_invariant : Prop := forall D A t u A' t' u',
  pasting D -> ok_ty sig kit (top sig [] (len D)) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> pct D (dty (arr A t u)) = arr A' t' u' ->
  Kernel.Rules.coherence_case (rule_of dkit) (pcd D) A' t' u' = Kernel.Rules.coherence_case (rule_of kit) D A t u /\
  operation_case (rule_of dkit) (pcd D) A' t' u' = operation_case (rule_of kit) D A t u /\ dim K A' = dim K A.

Lemma pure_cases : (forall k ix r, head (rule_of kit) k ix = Some r -> shape r = None) -> cases_invariant.
Proof.
  intros no_shapes D A t u A' t' u' past a test e. pose proof (inhabits past) as p.
  destruct (side_pure (rule_of kit) no_shapes D A t u test) as (pD & pA & pt & pu & _).
  assert (pX' : pure_ty (arr A' t' u')).
  { rewrite <- e. apply pure_pct. apply (proj1 (pure_dual dk)). cbn [pure_ty]. tauto. }
  destruct pX' as (pA' & pt' & pu').
  unfold Kernel.Rules.coherence_case, operation_case.
  rewrite !shape_side_pure by first [assumption|apply pure_pcd].
  exact (gray_cases_dual D A t u A' t' u' p (ok_ty_args sig kit index_args _ _ _ a) e).
Qed.

Theorem coherence_of_cases : cases_invariant -> coherence_invariant sig kit dk.
Proof.
  intros cases.
  intros w G D A t u s gw past wf a test args js.
  pose proof (inhabits past) as p.
  pose proof (ok_sub_args sig kit index_args _ _ _ _ _ args) as hs.
  pose proof (proj2 (Kernel.Substitution.ok_sub_scope sig kit _ _ _ _ _ args)) as ls.
  assert (ex : exists A' t' u', pct D (dty (arr A t u)) = arr A' t' u').
  { change (pct D (dty (arr A t u))) with (subst_ty (dty (arr A t u)) (reorder (pcq (pcd D)) (id_sub_n K (len D)))).
    destruct (dty_arr dk A t u) as (X & y & z & e). rewrite e. cbn [subst_ty]. eauto. }
  destruct ex as (A' & t' & u' & e). rewrite e.
  destruct (cases D A t u A' t' u' past a test e) as (ec & eo & ed).
  unfold kernel_coherence, coherence_marks. rewrite ec, eo, ed.
  set (sg := pcq (pcd D)).
  assert (pp : inhabited (pasting (pcd D))) by exact (inhabits (pcd_pasting D)).
  assert (lenp : len (pcd D) = len D) by exact (pcd_len D p).
  set (r' := reorder (pcq D) (dsub s)).
  assert (lr' : sub_len K r' = len D) by (unfold r'; now rewrite reorder_len, dual_sub_len).
  (* the factors of the dual are those of the coherence, renamed by sg *)
  assert (rel : forall g, Forall2 feq
    (kernel_factors sig dkit (dworld w) (cells (pcd D)) (kernel_judges sig dkit (dworld w) (dctx G) r')
       (sub_terms sig r') (tl (objects (pcd D))) (map sg g))
    (kernel_factors sig kit w (cells D) (kernel_judges sig kit w G s) (sub_terms sig s) (tl (objects D)) g)).
  { intros g. rewrite (objects_pcd D p). apply factors_rel.
    - intros v. unfold cell_dim.
      rewrite (find_level_perm _ _ _ (cells_nodup (pcd D)) (cells_pcd D p)), (find_map_dcell _ (sg_inj D)).
      destruct (find _ (cells D)); reflexivity.
    - intros v. rewrite <- js, !nth_judges, lr', dual_sub_len, ls.
      destruct (Nat.ltb_spec v (len D)) as [b|b].
      + assert (bs : sg v < len D) by exact (sg_range D p v b).
        rewrite (proj2 (Nat.ltb_lt _ _) bs). unfold r', reorder.
        rewrite reorder_upto_lookup by (rewrite dual_sub_len; lia).
        unfold sg in *. rewrite dual_sub_len, ls, (pi_sg D p v b), (proj2 (Nat.ltb_lt _ _) b). reflexivity.
      + unfold sg. rewrite (pcq_beyond (pcd D) v pp) by lia. now rewrite (proj2 (Nat.ltb_ge _ _) b).
    - intros o h io. destruct (objects_shape D p) as [rest eo']. rewrite eo' in io. cbn [tl] in io.
      assert (fo : pcq D o = o) by (apply (pcq_objects D p); rewrite eo'; now right).
      rewrite !nth_error_terms, lr', ls.
      destruct (Nat.ltb_spec o (len D)) as [b|b]; [|reflexivity].
      unfold r', reorder. rewrite reorder_upto_lookup by (rewrite dual_sub_len; lia).
      rewrite dual_sub_len, ls, fo, (proj2 (Nat.ltb_lt _ _) b), dual_sub_lookup.
      apply (object_dual_args sig kit dk dk_invol w h _ gw). apply (args_lookup sig). exact hs. }
  assert (top : forall (F' F : list nat -> bool), (forall g, F' (map sg g) = F g) ->
    forallb F' (top_chain (homs (pcd D))) = forallb F (top_chain (homs D))).
  { intros F' F hF. unfold top_chain.
    rewrite (forallb_seteq F' _ _ (maximal_chain_dual sg (sg_inj D) _ _ (homs_rel D p) true)).
    unfold ren. clear -hF. induction (maximal_chain true (homs D)) as [|g l IH]; [reflexivity|].
    cbn [map forallb]. now rewrite hF, IH. }
  rewrite (top (fun g => gray_inv _) (fun g => gray_inv _)) by (intros g; apply gray_inv_feq, rel).
  rewrite (top (fun g => gray_ps _) (fun g => gray_ps _)) by (intros g; apply gray_ps_feq, rel).
  reflexivity.
Qed.
End Coherence.

(* The transfer theorem with the marks discharged: D takes a typed term of a
   table without shaped heads to a typed term of the dual table. Left as
   premises: the signature's constants, and the index condition, which is
   local, one per former (Kernel/DualIndex.v proves it for FULL, SUB, BREP). *)
Section Transfer.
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
Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args sig ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).
Local Notation dty := (dual_ty dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dtm := (dual_tm dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dctx := (dual_ctx dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dworld := (dual_world sig dk (@pcd K) (@pct K) (@pcq K)).
Local Notation dkit := (dual_kit sig dk (@pcd K) (@pct K) (@pcq K) kit).

Theorem marks_dual w G t A : good sig w -> ok_tm sig kit w G t A ->
  kernel_judge sig dkit (dworld w) (dctx G) (dtm t) = kernel_judge sig kit w G t.
Proof. exact (judge_dual sig kit dk dk_invol index_args (coherence_of_cases sig kit dk dk_invol index_args (pure_cases sig kit dk index_args no_shapes)) w G t A). Qed.

Theorem kernel_dual w G t A : good sig w -> ok_tm sig kit w G t A ->
  ok_tm sig dkit (dworld w) (dctx G) (dtm t) (dty A).
Proof.
  exact (kernel_dual_tm sig kit no_shapes closed const_ty_wf const_args dk dk_invol dk_ty dk_valid index_args
    marks_dual (fun w G t A h => object_dual sig kit dk dk_invol index_args w G t A h) w G t A).
Qed.

Corollary kernel_dual_at_top ms G t A : ok_tm sig kit (top sig ms (len G)) G t A ->
  ok_tm sig dkit (top sig ms (len G)) (dctx G) (dtm t) (dty A).
Proof.
  intros d. pose proof (kernel_dual _ G t A (good_top sig ms (len G)) d) as e.
  now rewrite dual_top in e.
Qed.
End Transfer.
