From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* Adding formers to a kernel keeps every derivation and every mark. *)
Section Extension.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (one two : K -> Data K -> option (rule K)).
Context (extends : forall k ix r, one k ix = Some r -> two k ix = Some r).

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

Theorem extended_marks :
  (forall A : Ty K, True) /\
  (forall t ms G, verdict_le (kernel_judge sig one ms G t) (kernel_judge sig two ms G t)) /\
  (forall G : Ctx K, True) /\
  (forall s ms G, Forall2 verdict_le (kernel_judges sig one ms G s) (kernel_judges sig two ms G s)) /\
  (forall ix n ms D, verdict_le (judge_item sig one ms D ix n) (judge_item sig two ms D ix n)).
Proof.
  apply syntax_data_ind; try (intros; exact I).
  - intros. apply verdict_le_refl.
  - intros D _ [|A t u] _ s sh ms G; [apply verdict_le_refl|]. cbn [kernel_judge kernel_coherence].
    apply (coherence_marks_le sig ms ms (fun t => t)); try apply extended_side; try apply le_same.
    + reflexivity.
    + now apply sh.
    + now rewrite map_id.
    + intros h v. apply le_same.
  - intros. apply verdict_le_refl.
  - intros k ix ih s sh ms G. rewrite !judge_former.
    destruct (head one k ix) as [r|] eqn:found; [|apply verdict_no_marks].
    rewrite (extended_head k ix r found). apply object_verdict_le; [reflexivity|apply le_same|].
    split; [cbn [jinv]|apply le_same]. apply or_le; [apply le_same|]. apply and_le; [apply le_same|].
    unfold bool_implies. rewrite !forallb_forall. intros all h present.
    specialize (all h present). destruct h as [| | | |E ks n A tags []]; try exact all.
    refine (proj1 (verdict_trans _ _ _ (ih _ _ _) (proj2 (proj2 (proj2 (proj2 (judge_mono sig two)))) _ _ _ _ _ _)) all).
    apply premise_marks_le. apply (parameter_marks_le sig ms ms (fun t => t));
      [apply sh|reflexivity|intros h v; apply le_same].
  - intros. constructor.
  - intros s sh t th ms G. cbn [kernel_judges]. apply Forall2_app; [now apply sh|]. now constructor.
  - intros. apply verdict_le_refl.
  - intros D _ gs rest ih n ms E. now apply ih.
  - intros A _ rest ih n ms E. now apply ih.
  - intros t th rest ih [|n] ms E; [now apply th|now apply ih].
  - intros s _ rest ih n ms E. now apply ih.
Qed.

Lemma extended_mark ms G t tag :
  satisfies_mark sig one ms G t tag = true -> satisfies_mark sig two ms G t tag = true.
Proof.
  destruct (proj1 (proj2 extended_marks) t ms G) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|exact (le_same _)].
Qed.

Lemma extended_satisfies ms G s ns :
  satisfies_marks sig one ms G s ns = true -> satisfies_marks sig two ms G s ns = true.
Proof.
  unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. now apply extended_mark.
Qed.

Fixpoint extend_ctx ms G (d : ok_ctx sig one ms G) {struct d} : ok_ctx sig two ms G
with extend_ty ms G A (d : ok_ty sig one ms G A) {struct d} : ok_ty sig two ms G A
with extend_tm ms G t A (d : ok_tm sig one ms G t A) {struct d} : ok_tm sig two ms G t A
with extend_sub ms G s D ns (d : ok_sub sig one ms G s D ns) {struct d} : ok_sub sig two ms G s D ns
with extend_premises ms p ix hs (d : ok_premises sig one ms p ix hs) {struct d} :
  ok_premises sig two ms p ix hs.
Proof.
  - destruct d as [|G A w a]; [constructor|].
    exact (ok_extend sig two ms G A (extend_ctx ms G w) (extend_ty ms G A a)).
  - destruct d as [G w|G A t u dt du]; [exact (ok_star sig two ms G (extend_ctx ms G w))|].
    exact (ok_arr sig two ms G A t u (extend_tm ms G t A dt) (extend_tm ms G u A du)).
  - destruct d as [G i A w found|G D A t u s p w a allowed ds|G k ix r s found ds hs].
    + exact (ok_var sig two ms G i A (extend_ctx ms G w) found).
    + refine (ok_coh sig two ms G D A t u s p (extend_ctx [] D w) (extend_ty [] D _ a) _
        (extend_sub ms G s D [] ds)).
      exact (or_le _ _ _ _ (extended_side _ D A t u) (extended_side _ D A t u) allowed).
    + refine (ok_former sig two ms G k ix r s (extended_head k ix r found) (extend_sub ms G s _ _ ds) _).
      refine (ok_premises_mono sig two _ _ _ _ (extend_premises _ _ _ _ hs) _ _).
      apply (parameter_marks_le sig ms ms (fun t => t)); [apply extended_marks|reflexivity|].
      intros h v. apply le_same.
  - destruct d as [G ns w marked|G s D t A ns ds dt marked]; apply extended_satisfies in marked.
    + exact (ok_nil sig two ms G ns (extend_ctx ms G w) marked).
    + exact (ok_snoc sig two ms G s D t A ns (extend_sub ms G s D [] ds) (extend_tm ms G t _ dt) marked).
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|
        p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs];
      [constructor|..]; pose proof (extend_premises _ _ _ _ hs) as rest'.
    + exact (premise_ctx sig two ms p ix D ks rest (extend_ctx _ _ a) rest').
    + exact (premise_ty sig two ms p ix D ks A rest (extend_ty _ _ _ a) rest').
    + refine (premise_tm sig two ms p ix D ks t A tags rest (extend_tm _ _ _ _ a) _ rest').
      rewrite forallb_forall in *. intros tag present. exact (extended_mark _ _ _ _ (marked tag present)).
    + exact (premise_sub sig two ms p ix D ks s E js rest (extend_sub _ _ _ _ _ a) rest').
    + refine (premise_item sig two ms p ix D ks n t A tags lifted rest found (extend_tm _ _ _ _ a) _ rest').
      rewrite forallb_forall in *. intros tag present. exact (extended_mark _ _ _ _ (marked tag present)).
Qed.
End Extension.
