From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* Adding formers to a kernel keeps every derivation and every mark. *)
Section Extension.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (small large : formers K).
Local Notation one := (rule_of small).
Local Notation two := (rule_of large).
Context (extends : forall k ix r, one k ix = Some r -> two k ix = Some r).
Context (hooks_grow : hook_le (hook small) (hook large)) (stable : hook_stable (hook large)).

Lemma extended_head k ix r : head one k ix = Some r -> head two k ix = Some r.
Proof.
  unfold head. destruct (one k ix) as [r'|] eqn:found; [|discriminate].
  now rewrite (extends k ix r' found).
Qed.

Lemma extended_shape :
  (forall A B, shape_ty one A = Some B -> shape_ty two A = Some B) /\
  (forall t u, shape_tm one t = Some u -> shape_tm two t = Some u) /\
  (forall G D, shape_ctx one G = Some D -> shape_ctx two G = Some D) /\
  (forall s r, shape_sub one s = Some r -> shape_sub two s = Some r).
Proof.
  apply syntax_ind; simpl; intros; try assumption.
  - destruct (shape_ty one A), (shape_tm one t), (shape_tm one u); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (shape_ctx one G), (shape_ty one A), (shape_sub one s); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (head one k ix) as [r|] eqn:found; [|discriminate].
    rewrite (extended_head k ix r found). destruct (shape r); [|discriminate].
    destruct (shape_sub one s); [|discriminate]. now rewrite (H _ eq_refl).
  - destruct (shape_ctx one G), (shape_ty one A); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
  - destruct (shape_sub one s), (shape_tm one t); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
Qed.

Lemma extended_side case D A t u : bool_implies (shape_side one case D A t u) (shape_side two case D A t u).
Proof.
  unfold shape_side. destruct extended_shape as [tys [tms [ctxs _]]].
  destruct (shape_ctx one D) eqn:ctx; [|discriminate]. destruct (shape_ty one A) eqn:ty; [|discriminate].
  destruct (shape_tm one t) eqn:src; [|discriminate]. destruct (shape_tm one u) eqn:dst; [|discriminate].
  rewrite (ctxs _ _ ctx), (tys _ _ ty), (tms _ _ src), (tms _ _ dst). apply le_same.
Qed.

Lemma extended_objects w : objects_le sig small large w w (fun t => t).
Proof.
  intros t. unfold grades. destruct (tm_scoped _ t); [|intros g []]. apply (hook_grades_le _ _ hooks_grow).
Qed.

Lemma extended_hooked w t A : verdict_le (hooked sig small w t A) (hooked sig large w t A).
Proof.
  pose proof (cells_le _ _ hooks_grow (subst_tm K t (values sig w)) (subst_ty A (values sig w))) as le.
  unfold hooked, cell_marks in *. destruct (tm_scoped _ t && ty_scoped _ A).
  - destruct (hook small); [|apply verdict_no_marks]. now destruct (hook large).
  - destruct (hook small); apply verdict_no_marks.
Qed.

Lemma extended_object_rule w A : bool_implies (object_rule sig small w A) (object_rule sig large w A).
Proof.
  apply (object_rule_le sig small large w w (fun t => t)); [apply extended_objects|reflexivity|].
  intros a b ->. now exists a.
Qed.

Local Notation good w := (scoped_sub (size sig w) (values sig w)).

(* The world of the arguments has more marks in the larger kernel. *)
Lemma extended_arguments w s vs vs' (r : rule K) :
  good w -> scoped_sub (room sig w) s -> parameters r <= sub_len K s -> Forall2 verdict_le vs vs' ->
  world_le sig large (argument_world sig w vs s r) (argument_world sig w vs' s r).
Proof.
  intros fits scope bound related.
  apply argument_world_le; [split; [apply marks_le_refl|now apply stays_refl]|assumption..].
Qed.

Lemma argument_good w s vs (r : rule K) :
  good w -> scoped_sub (room sig w) s -> good (argument_world sig w vs s r).
Proof. intros fits scope. now apply (subst_scoped (size sig w) (values sig w)). Qed.

Lemma premise_good p env ns (D : Ctx K) : good env -> p <= room sig env -> good (premise_world sig p env ns D).
Proof. apply viewed_scoped. Qed.

Theorem extended_marks :
  (forall A : Ty K, True) /\
  (forall t w G, good w -> verdict_le (kernel_judge sig small w G t) (kernel_judge sig large w G t)) /\
  (forall G : Ctx K, True) /\
  (forall s w G, good w ->
    Forall2 verdict_le (kernel_judges sig small w G s) (kernel_judges sig large w G s)) /\
  (forall ix n w D, good w ->
    verdict_le (judge_item sig small w D ix n) (judge_item sig large w D ix n)).
Proof.
  assert (whole : forall t w G A, candidate sig small G t = Some A -> candidate sig large G t = Some A ->
    verdict_le (own_marks sig small w G t) (own_marks sig large w G t) ->
    verdict_le (kernel_judge sig small w G t) (kernel_judge sig large w G t)).
  { intros t w G A here there own. rewrite !judge_unfolds, here, there.
    apply object_verdict_le; [reflexivity|apply extended_object_rule|].
    apply join_le; [exact own|apply extended_hooked]. }
  apply syntax_data_ind; try (intros; exact I).
  - intros i w G _. destruct (lookup G i) as [A|] eqn:found.
    + apply (whole (var i) w G A found found), verdict_le_refl.
    + rewrite judge_unfolds. cbn [candidate]. rewrite found. apply verdict_no_marks.
  - intros D _ [|A t u] _ s sh w G fits; eapply whole; try reflexivity; [apply verdict_le_refl|].
    apply (coherence_marks_le sig small large w w (fun t => t)); try apply extended_side.
    + reflexivity.
    + now apply sh.
    + now rewrite map_id.
    + apply extended_objects.
  - intros. apply verdict_le_refl.
  - intros k ix ih s sh w G fits.
    destruct (head one k ix) as [r|] eqn:found;
      [|rewrite judge_unfolds; cbn [candidate]; rewrite found; apply verdict_no_marks].
    pose proof (extended_head k ix r found) as found'.
    apply (whole _ w G (subst_ty (result r) s)); cbn [candidate own_marks]; rewrite ?found, ?found'; try reflexivity.
    split; [cbn [jinv]|apply le_same]. apply or_le; [apply le_same|].
    unfold lifts_inv, bool_implies. rewrite !andb_true_iff. intros [[lift [bound scope]] all].
    split; [now repeat split|].
    apply (proj2 (proj2 (proj2 (scope_test (room sig w))))) in scope. apply Nat.leb_le in bound.
    rewrite !forallb_forall in *. intros h present.
    specialize (all h present). destruct h as [| | | |E ks n A tags []]; try exact all.
    assert (wide : parameters r <= room sig (argument_world sig w (kernel_judges sig small w G s) s r))
      by (unfold room, argument_world; cbn [values]; now rewrite compose_length).
    refine (proj1 (verdict_trans _ _ _ (ih _ _ _ (premise_good _ _ _ _ (argument_good _ _ _ _ fits scope) wide))
      (proj2 (proj2 (proj2 (proj2 (judge_mono sig large stable)))) _ _ _ _ _ _)) all).
    apply premise_world_le; [exact stable|exact wide|]. apply extended_arguments; auto.
  - intros. constructor.
  - intros s sh t th w G fits. cbn [kernel_judges]. apply Forall2_app; [now apply sh|].
    constructor; [now apply th|constructor].
  - intros. apply verdict_le_refl.
  - intros D _ gs rest ih n w E. now apply ih.
  - intros A _ rest ih n w E. now apply ih.
  - intros t th rest ih [|n] w E; [now apply th|now apply ih].
  - intros s _ rest ih n w E. now apply ih.
Qed.

Lemma extended_mark w G t tag : good w ->
  satisfies_mark sig small w G t tag = true -> satisfies_mark sig large w G t tag = true.
Proof.
  intros fits. destruct (proj1 (proj2 extended_marks) t w G fits) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|].
  exact (object_ok_le sig small large w w (fun t => t) grade t (extended_objects w)).
Qed.

Lemma extended_requirements w G t tags : good w ->
  forallb (satisfies_mark sig small w G t) tags = true -> forallb (satisfies_mark sig large w G t) tags = true.
Proof. intros fits. rewrite !forallb_forall. eauto using extended_mark. Qed.

Lemma extended_satisfies w G s ns : good w ->
  satisfies_marks sig small w G s ns = true -> satisfies_marks sig large w G s ns = true.
Proof.
  intros fits. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. now apply extended_mark.
Qed.

Local Notation fits w G := (fitting sig w G).

Fixpoint extend_ctx w G (d : ok_ctx sig small w G) {struct d} : fits w G -> ok_ctx sig large w G
with extend_ty w G A (d : ok_ty sig small w G A) {struct d} : fits w G -> ok_ty sig large w G A
with extend_tm w G t A (d : ok_tm sig small w G t A) {struct d} : fits w G -> ok_tm sig large w G t A
with extend_sub w G s D ns (d : ok_sub sig small w G s D ns) {struct d} : fits w G -> ok_sub sig large w G s D ns
with extend_premises w p ix hs (d : ok_premises sig small w p ix hs) {struct d} :
  good w -> p <= room sig w -> ok_premises sig large w p ix hs.
Proof.
  - destruct d as [|G A wf a]; intros [wide good]; [constructor|]. cbn [len] in wide.
    assert (fit : fits w G) by (split; [lia|exact good]).
    exact (ok_extend sig large w G A (extend_ctx w G wf fit) (extend_ty w G A a fit)).
  - destruct d as [G wf|G A t u dt du]; intros fit; [exact (ok_star sig large w G (extend_ctx w G wf fit))|].
    exact (ok_arr sig large w G A t u (extend_tm w G t A dt fit) (extend_tm w G u A du fit)).
  - destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs]; intros fit.
    + exact (ok_var sig large w G i A (extend_ctx w G wf fit) found).
    + refine (ok_coh sig large w G D A t u s p (extend_ctx _ D wf (fitting_top sig [] D))
        (extend_ty _ D _ a (fitting_top sig [] D)) _ (extend_sub w G s D [] ds fit)).
      exact (or_le _ _ _ _ (extended_side _ D A t u) (extended_side _ D A t u) allowed).
    + refine (ok_former sig large w G k ix r s (extended_head k ix r found) (extend_sub w G s _ _ ds fit) _).
      pose proof (premises_at_room sig small w G s k ix r found ds) as wide.
      pose proof (parameters_bound sig small w G s k ix r found ds) as bound.
      pose proof (scoped_room sig w G s (proj1 fit) (proj1 (ok_sub_scope sig small w G s _ _ ds))) as scope.
      pose proof (argument_good w s (kernel_judges sig small w G s) r (proj2 fit) scope) as good.
      refine (ok_premises_mono sig large stable _ _ _ _ (extend_premises _ _ _ _ hs good wide) _ wide _).
      apply extended_arguments; [exact (proj2 fit)|exact scope|exact bound|].
      apply extended_marks. exact (proj2 fit).
  - destruct d as [G ns wf marked|G s D t A ns ds dt marked]; intros fit;
      apply (extended_satisfies _ _ _ _ (proj2 fit)) in marked.
    + exact (ok_nil sig large w G ns (extend_ctx w G wf fit) marked).
    + exact (ok_snoc sig large w G s D t A ns (extend_sub w G s D [] ds fit) (extend_tm w G t _ dt fit) marked).
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|
        p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs]; intros good wide;
      [constructor|..]; pose proof (extend_premises _ _ _ _ hs good wide) as rest';
      assert (fit : fits (premise_world sig p w ks D) D)
        by (split; [apply premise_room|now apply premise_good]).
    + exact (premise_ctx sig large w p ix D ks rest (extend_ctx _ _ a fit) rest').
    + exact (premise_ty sig large w p ix D ks A rest (extend_ty _ _ _ a fit) rest').
    + exact (premise_tm sig large w p ix D ks t A tags rest (extend_tm _ _ _ _ a fit)
        (extended_requirements _ _ _ _ (proj2 fit) marked) rest').
    + exact (premise_sub sig large w p ix D ks s E js rest (extend_sub _ _ _ _ _ a fit) rest').
    + exact (premise_item sig large w p ix D ks n t A tags lifted rest found (extend_tm _ _ _ _ a fit)
        (extended_requirements _ _ _ _ (proj2 fit) marked) rest').
Qed.
End Extension.
