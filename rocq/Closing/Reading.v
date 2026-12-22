From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GraySupport GrayMarks GrayMarksSubst DerivedWithBase
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Closing.Abstract.
Import ListNotations.

(* Marks factor through the parameters (R11, L3).

   judge_subst says that the marks of a term t, read in a world w, survive a
   substitution s that carries w to w': observe w D t <= observe w' G t[s].
   Here is the converse. Read a term q in the world that sends its variables to
   s and gives each variable i the marks that s_i has in w. Then q has at least
   the marks that q[s] has in w (judge_back). With judge_subst the two agree
   (judge_factors).

   For closing a binder: the body t is pat[inst], where pat is the pattern of
   Closing/Abstract.v and inst sends the parameters to the ambient subterms. So
   the marks of the body are the marks of the pattern, read where its
   parameters have the marks of the ambient subterms (body_factors). So a
   declaration whose pattern is read where each parameter carries the marks of
   its ambient subterm sees every mark that the open body has, hooks included:
   a hook reads the instance of the variables, and that instance is the body.
   In a kernel with evidence, the evidence has to agree across s in both
   directions (evidence_moves and evidence_returns); without evidence it does.
   This is the marks part of L3. That the pattern is typed there is assumed
   (a hypothesis of body_factors), not proved here. *)

Section Reading.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K) (grows : kernel_le sig kit kit) (stable : hook_stable (hook kit)).
Local Abbreviation world := (world K).
Local Abbreviation room := (room sig).
Local Abbreviation observe := (kernel_judge sig kit).
Local Abbreviation observes := (kernel_judges sig kit).
Local Abbreviation oktm := (ok_tm sig kit).
Local Abbreviation oksub := (ok_sub sig kit).

(* The marks that a world gives a variable *)
Definition var_marks (w : world) i : verdict :=
  {| jinv := has_mark is_inv (given w) i; jps := has_mark is_ps (given w) i |}.

Lemma verdict_antisym u v : verdict_le u v -> verdict_le v u -> u = v.
Proof.
  destruct u as [a b], v as [c d]. unfold verdict_le, bool_implies. cbn [jinv jps].
  intros [one two] [three four]. f_equal; [destruct a, c|destruct b, d]; auto; symmetry; auto.
Qed.

Lemma stays_given (w : world) ms : scoped_sub (size w) (values w) ->
  stays sig kit w {| given := ms; Worlds.ambient := Worlds.ambient w; size := size w; values := values w |}.
Proof.
  intros scoped.
  pose proof (stays_marked sig kit (given w)
    {| given := ms; Worlds.ambient := Worlds.ambient w; size := size w; values := values w |} scoped) as h.
  now destruct w.
Qed.

Lemma sub_terms_scoped n (r : Sub K) : scoped_sub n r -> forall a, In a (sub_terms sig r) -> scoped_tm n a.
Proof.
  induction r as [|r IH t]; cbn [sub_terms scoped_sub]; [intros _ a []|].
  intros [rs ts] a present. apply in_app_iff in present as [here|[<-|[]]]; [now apply IH|exact ts].
Qed.

(* The converse of evidence_moves: a mark that evidence gives to an instance
   t[s] holds for t, read in the world w' that sends the variables to s. *)
Definition evidence_returns (w w' w0 : world) (G P : Ctx K) s := forall t A, oktm w0 P t A ->
  verdict_le (evidence kit w G (subst_tm K t s)) (observe w' P t).

Section Back.
Context (w w' : world) (G P : Ctx K) (s : Sub K) (w0 : world).
Context (same_ambient : Worlds.ambient w' = Worlds.ambient w) (same_size : size w' = size w)
  (same_values : values w' = compose K s (values w))
  (good : scoped_sub (size w) (values w)) (scope : scoped_sub (room w) s)
  (fits : len P = sub_len K s)
  (marked : forall i, i < sub_len K s -> verdict_le (observe w G (sub_lookup K s i)) (var_marks w' i))
  (returns : evidence_returns w w' w0 G P s).

Lemma room_back : room w' = sub_len K s.
Proof. unfold Worlds.room. now rewrite same_values, compose_length. Qed.

Lemma reads_tm t : scoped_tm (sub_len K s) t ->
  subst_tm K t (values w') = subst_tm K (subst_tm K t s) (values w).
Proof. intros sc. rewrite same_values. symmetry. now apply subst_tm_assoc. Qed.

Lemma reads_ty A : scoped_ty (sub_len K s) A ->
  subst_ty A (values w') = subst_ty (subst_ty A s) (values w).
Proof. intros sc. rewrite same_values. symmetry. now apply subst_ty_assoc. Qed.

Lemma grades_back t : scoped_tm (sub_len K s) t ->
  grades_le (grades sig kit w (subst_tm K t s)) (grades sig kit w' t).
Proof.
  intros sc. unfold grades. rewrite room_back, (proj2 (proj1 (proj2 (scope_test _)) t) sc).
  destruct (tm_scoped (room w) (subst_tm K t s)); [|intros g []].
  rewrite same_ambient, reads_tm by exact sc. apply grades_refl.
Qed.

Lemma object_ok_back h t : scoped_tm (sub_len K s) t ->
  bool_implies (object_ok sig kit w h (subst_tm K t s)) (object_ok sig kit w' h t).
Proof.
  intros sc yes. apply object_ok_at in yes as (g & bound & present).
  apply (grades_back t sc) in present as (g' & bound' & present). apply object_ok_at.
  exists g'. split; [lia|exact present].
Qed.

Lemma endpoints_none A : endpoints A = None -> endpoints (subst_ty A s) = None.
Proof.
  induction A as [|B IH a b]; [reflexivity|]. destruct B as [|B' a' b']; cbn; [discriminate|].
  intros none. specialize (IH none). cbn in IH. exact IH.
Qed.

Lemma endpoints_scoped n (A : Ty K) a b : scoped_ty n A -> endpoints A = Some (a, b) -> scoped_tm n b.
Proof.
  induction A as [|B IH a' b']; [discriminate|]. intros (sB & _ & sb).
  destruct B as [|B' c d]; cbn [endpoints]; [now intros [= <- <-]|]. intros ends. now apply IH.
Qed.

Lemma object_rule_back A : scoped_ty (sub_len K s) A ->
  bool_implies (object_rule sig kit w (subst_ty A s)) (object_rule sig kit w' A).
Proof.
  intros sA. unfold object_rule. rewrite (subst_dim sig).
  destruct (endpoints A) as [[a b]|] eqn:ends.
  - rewrite (subst_endpoints sig A s a b ends).
    apply and_le; [apply object_ok_back; exact (endpoints_scoped _ A a b sA ends)|apply le_same].
  - now rewrite (endpoints_none A ends).
Qed.

Lemma hooked_back t A : scoped_tm (sub_len K s) t -> scoped_ty (sub_len K s) A ->
  verdict_le (hooked sig kit w (subst_tm K t s) (subst_ty A s)) (hooked sig kit w' t A).
Proof.
  intros st sA. unfold hooked. destruct (hook kit) as [h|]; [|apply verdict_le_refl].
  rewrite room_back, (proj2 (proj1 (proj2 (scope_test _)) t) st), (proj2 (proj1 (scope_test _) A) sA).
  cbn [andb]. destruct (tm_scoped (room w) (subst_tm K t s) && ty_scoped (room w) (subst_ty A s));
    [|apply verdict_no_marks].
  rewrite reads_tm, reads_ty by assumption. apply verdict_le_refl.
Qed.

Lemma factors_back cs outs tuple args xs ys :
  Forall2 verdict_le xs ys -> (forall a, In a args -> scoped_tm (sub_len K s) a) ->
  Forall2 factor_le (kernel_factors sig kit w cs xs (map (fun t => subst_tm K t s) args) outs tuple)
    (kernel_factors sig kit w' cs ys args outs tuple).
Proof.
  intros judgments sc. revert tuple.
  induction outs as [|o outs IH]; intros [|x xs']; simpl; try constructor.
  - split; [reflexivity|]. split; [now apply nth_verdict|].
    intros h. rewrite nth_error_map. destruct (nth_error args o) as [a|] eqn:found; [|discriminate].
    apply object_ok_back, sc. exact (nth_error_In _ _ found).
  - apply IH.
Qed.

Lemma coherence_back D B r xs ys :
  Forall2 verdict_le xs ys -> scoped_sub (sub_len K s) r ->
  verdict_le (kernel_coherence sig kit w D B xs (compose K r s)) (kernel_coherence sig kit w' D B ys r).
Proof.
  destruct B as [|A t u]; [intros; apply verdict_le_refl|]. intros comparisons sr.
  cbn [kernel_coherence]. unfold verdict_le, coherence_marks. cbn [jinv jps]. rewrite (sub_terms_compose sig).
  pose proof (sub_terms_scoped _ r sr) as args.
  assert (all_le : forall (p : list factor -> bool),
    (forall fs gs, Forall2 factor_le fs gs -> bool_implies (p fs) (p gs)) -> forall op,
    bool_implies
      (op && forallb (fun g => p (kernel_factors sig kit w (cells D) xs
        (map (fun t => subst_tm K t s) (sub_terms sig r)) (tl (objects D)) g)) (top_chain (homs D)))
      (op && forallb (fun g => p (kernel_factors sig kit w' (cells D) ys
        (sub_terms sig r) (tl (objects D)) g)) (top_chain (homs D)))).
  { intros p mono op. apply and_le; [apply le_same|].
    unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (mono _ _ (factors_back _ _ g _ _ _ comparisons args) (valid g present)). }
  split.
  - apply or_le; [apply le_same|exact (all_le _ gray_inv_mono _)].
  - apply and_le; [apply le_same|exact (all_le _ gray_ps_mono _)].
Qed.

Lemma env_back x vs vs' r : scoped_sub (sub_len K s) x -> Forall2 verdict_le vs vs' ->
  world_le sig kit (argument_world sig w vs (compose K x s) r) (argument_world sig w' vs' x r).
Proof.
  intros sx related.
  assert (same : argument_world sig w' vs' x r =
    {| given := parameter_marks sig vs' r; Worlds.ambient := Worlds.ambient w; size := size w;
       values := compose K (compose K x s) (values w) |}).
  { unfold argument_world. rewrite same_ambient, same_size, same_values, compose_assoc by exact sx.
    reflexivity. }
  rewrite same. split.
  - cbn [given argument_world]. now apply parameter_marks_le.
  - apply (stays_given (argument_world sig w vs (compose K x s) r)). cbn [argument_world size values].
    apply (proj2 (proj2 (proj2 (subst_scoped (size w) (values w) good)))).
    exact (proj2 (proj2 (proj2 (subst_scoped (room w) s scope))) x sx).
Qed.

(* The whole verdict from the part that reads the term's own shape *)
Lemma whole_back q A : oktm w0 P q A -> scoped_tm (sub_len K s) q -> scoped_ty (sub_len K s) A ->
  candidate sig kit P q = Some A -> candidate sig kit G (subst_tm K q s) = Some (subst_ty A s) ->
  verdict_le (own_marks sig kit w G (subst_tm K q s)) (own_marks sig kit w' P q) ->
  verdict_le (observe w G (subst_tm K q s)) (observe w' P q).
Proof.
  intros dq sq sA found typed own. rewrite (judge_unfolds sig kit w), typed.
  apply (verdict_trans _ _ _) with (2 := absorb_object sig kit w' P _ _ _ found (verdict_le_refl _)).
  apply object_verdict_le; [apply (subst_dim sig)|now apply object_rule_back|].
  apply join_least; [eapply verdict_trans; [exact own|now apply (absorb_own sig kit w' P q A)]|].
  apply join_least; [eapply verdict_trans; [now apply (hooked_back q A)|now apply absorb_hook]|].
  exact (returns q A dq).
Qed.

Fixpoint judge_back q A (d : oktm w0 P q A) {struct q} :
  verdict_le (observe w G (subst_tm K q s)) (observe w' P q)
with judges_back x E ks (d : oksub w0 P x E ks) {struct x} :
  Forall2 verdict_le (observes w G (compose K x s)) (observes w' P x).
Proof.
  - pose proof (ok_candidate sig kit w0 P q A d) as found.
    destruct (ok_tm_scope sig kit w0 P q A d) as [sq sA]. rewrite fits in sq, sA.
    destruct q as [i|E B x|k|k ix x].
    + cbn [subst_tm]. cbn [scoped_tm] in sq. eapply verdict_trans; [now apply marked|].
      eapply verdict_trans; [|exact (absorb_own sig kit w' P _ A found)]. apply verdict_le_refl.
    + assert (parts : { E' : Ctx K & oksub w0 P x E' [] } * (sub_len K x = len E) * scoped_ty (len E) B).
      { inversion d; subst. split; [split|].
        - now exists E.
        - now apply (ok_sub_scope sig kit w0 P x E []).
        - eapply (ok_ty_scope sig kit); eassumption. }
      destruct parts as [[[E' dx] size_x] sB]. cbn [candidate] in found. injection found as <-.
      apply (whole_back _ (subst_ty B x)); try assumption; [reflexivity| |].
      * cbn [subst_tm candidate]. f_equal. symmetry. apply subst_ty_assoc. now rewrite size_x.
      * cbn [own_marks subst_tm]. apply coherence_back; [exact (judges_back x E' [] dx)|exact sq].
    + inversion d.
    + cbn [candidate] in found. destruct (Rules.head (rule_of kit) k ix) as [r|] eqn:at_k; [|discriminate].
      cbn [option_map] in found. injection found as <-.
      assert (dx : oksub w0 P x (arity r) (arity_marks r)).
      { inversion d as [| |? ? ? r' ? found' dx]; subst. rewrite at_k in found'.
        now injection found' as <-. }
      pose proof (judges_back x _ _ dx) as related.
      apply (whole_back _ (subst_ty (result r) x)); try assumption; [cbn [candidate]; now rewrite at_k| |].
      * cbn [subst_tm candidate]. rewrite at_k. cbn [option_map]. f_equal. symmetry.
        apply subst_ty_assoc. rewrite (proj2 (ok_sub_scope sig kit w0 P x _ _ dx)).
        now apply (head_scope (rule_of kit) k ix r).
      * cbn [own_marks subst_tm]. rewrite at_k. split; cbn [jinv jps]; [|apply le_same].
        apply or_le; [apply le_same|]. unfold lifts_inv, bool_implies. rewrite !andb_true_iff.
        intros [[lift [bound sc]] all]. rewrite compose_length in bound.
        split; [split; [exact lift|]; split; [exact bound|]|].
        -- apply (scope_test (room w')). rewrite room_back. exact sq.
        -- rewrite forallb_forall in *. intros h present.
           specialize (all h present). destruct h as [| | | |E' ks' n A' tags []]; try exact all.
           refine (proj1 (proj2 (proj2 (proj2 (proj2 (judge_mono sig kit kit grows stable)))) ix _ _ _ _ _) all).
           apply (premise_world_le sig kit stable).
           ++ unfold argument_world, Worlds.room. cbn [values]. rewrite !compose_length.
              now apply Nat.leb_le.
           ++ now apply env_back.
  - destruct x as [|x t]; [constructor|]. cbn [kernel_judges compose].
    assert (parts : { E' : Ctx K & oksub w0 P x E' [] } * { A : Ty K & oktm w0 P t A }).
    { inversion d; subst. split; eexists; eassumption. }
    destruct parts as [[E' dx] [A dt]].
    apply Forall2_app; [exact (judges_back x E' [] dx)|].
    constructor; [exact (judge_back t A dt)|constructor].
Qed.
End Back.

(* The world that reads the variables as s, with the marks of s *)
Definition reading (w : world) G s : world :=
  {| given := flat_map (fun i => map (pair i) (marks_at (observes w G s) i)) (seq 0 (sub_len K s));
     Worlds.ambient := Worlds.ambient w; size := size w; values := compose K s (values w) |}.

Lemma reading_marked w G s i : i < sub_len K s ->
  verdict_le (observe w G (sub_lookup K s i)) (var_marks (reading w G s) i).
Proof.
  intros bound. rewrite <- (judges_nth sig kit w G s i bound).
  assert (here : forall tag, In tag (marks_at (observes w G s) i) -> In (i, tag) (given (reading w G s))).
  { intros tag present. cbn [reading given]. apply in_flat_map. exists i.
    split; [apply in_seq; lia|now apply in_map]. }
  unfold var_marks, marks_at in *. split; cbn [jinv jps]; intros yes.
  - apply (granted_in _ i inv), here. rewrite yes. now left.
  - apply (granted_in _ i ps_mark), here. apply in_app_iff. right. rewrite yes. now left.
Qed.

Lemma reading_carries w G s : scoped_sub (size w) (values w) -> scoped_sub (room w) s ->
  carries sig kit (reading w G s) s w.
Proof.
  intros good sc. exists (id_sub_n K (size w)). split; cbn [reading size values Worlds.ambient].
  - apply id_sub_len.
  - now apply id_sub_scoped.
  - apply keeps_same.
  - apply (proj2 (proj2 (proj2 (subst_scoped (size w) (values w) good)))). exact sc.
  - unfold Worlds.room, reading. cbn [values]. rewrite compose_length. lia.
  - exact sc.
  - intros i bound. unfold Worlds.room, reading in bound. cbn [values] in bound. rewrite compose_length in bound.
    rewrite lookup_compose by exact bound. apply (subst_identity (size w)).
Qed.

Lemma ok_sub_remark w G s D ns ns' : oksub w G s D ns -> satisfies_marks sig kit w G s ns' = true ->
  oksub w G s D ns'.
Proof.
  intros d yes. destruct d as [G ns wf _|G s D t A ns ds dt _].
  - now apply ok_nil.
  - now apply ok_snoc.
Qed.

Lemma reading_satisfied w G s : satisfies_marks sig kit w G s (given (reading w G s)) = true.
Proof.
  unfold satisfies_marks. apply forallb_forall. intros [i tag] present.
  cbn [reading given] in present. apply in_flat_map in present as (j & range & present).
  apply in_map_iff in present as (m & [= -> ->] & present). apply in_seq in range.
  apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
  unfold marks_at in present. apply in_app_iff in present as [present|present].
  - destruct (jinv (nth i (observes w G s) no_marks)) eqn:yes; [|contradiction].
    destruct present as [<-|[]]. cbn [satisfies_mark].
    rewrite <- (judges_nth sig kit w G s i ltac:(lia)). exact yes.
  - destruct (jps (nth i (observes w G s) no_marks)) eqn:yes; [|contradiction].
    destruct present as [<-|[]]. cbn [satisfies_mark].
    rewrite <- (judges_nth sig kit w G s i ltac:(lia)). exact yes.
Qed.

(* A term read where its variables are s has the marks of its instance. *)
Theorem judge_factors w G P s q A :
  scoped_sub (size w) (values w) -> scoped_sub (room w) s -> len P = sub_len K s ->
  oksub w G s P [] -> oktm (reading w G s) P q A ->
  evidence_moves sig kit kit (reading w G s) w P G s -> evidence_returns w (reading w G s) (reading w G s) G P s ->
  observe (reading w G s) P q = observe w G (subst_tm K q s).
Proof.
  intros good sc fits ds dq moves returns. apply verdict_antisym.
  - apply (judge_subst sig kit kit grows stable (reading w G s) w P G s (reading_carries w G s good sc)
      (ok_sub_remark w G s P [] _ ds (reading_satisfied w G s)) moves q A dq).
  - eapply (judge_back w (reading w G s) G P s (reading w G s)); try reflexivity; try exact dq; try assumption.
    intros i bound. now apply reading_marked.
Qed.

(* L3 for closing a binder. A body t over n ambient and m bound variables is
   pat[inst], with inst sending the parameters to the ambient subterms
   (abstract_instance). Its marks are those of the pattern, read where each
   parameter has the marks of its ambient subterm. *)
Corollary body_factors w G P (n c m : nat) (args : nat -> Tm K) t A :
  scoped_sub (size w) (values w) -> scoped_sub (room w) (inst n c m args) ->
  len P = c + m -> scoped_tm (n + m) t -> agrees args 0 (ambient n t) -> length (ambient n t) <= c ->
  oksub w G (inst n c m args) P [] ->
  oktm (reading w G (inst n c m args)) P (fst (pat n c t 0)) A ->
  evidence_moves sig kit kit (reading w G (inst n c m args)) w P G (inst n c m args) ->
  evidence_returns w (reading w G (inst n c m args)) (reading w G (inst n c m args)) G P (inst n c m args) ->
  observe w G t = observe (reading w G (inst n c m args)) P (fst (pat n c t 0)).
Proof.
  intros good sc fits st ag few ds dq moves returns.
  rewrite (judge_factors w G P (inst n c m args) _ A good sc) by (try assumption; unfold inst; now rewrite table_len).
  now rewrite (proj1 (proj2 (abstract_instance n c m args)) t 0 st ag ltac:(lia)).
Qed.

(* Without evidence both assumptions about evidence hold: plain_moves and this. *)
Lemma plain_returns w w' w0 G P s : evidence kit = no_evidence -> evidence_returns w w' w0 G P s.
Proof. intros none t A _. rewrite none. apply verdict_no_marks. Qed.

End Reading.
