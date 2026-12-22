From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Import TypingWith Subst GraySupport GrayMarks.
Import ListNotations.

Definition bool_implies a b := a = true -> b = true.
Definition verdict_le u v :=
  bool_implies (jinv u) (jinv v) /\ bool_implies (jps u) (jps v).

Local Lemma andb_mono a b c d :
  bool_implies a c -> bool_implies b d -> bool_implies (a && b) (c && d).
Proof. unfold bool_implies. rewrite !andb_true_iff. tauto. Qed.

Local Lemma orb_mono a b c d :
  bool_implies a c -> bool_implies b d -> bool_implies (a || b) (c || d).
Proof. unfold bool_implies. rewrite !orb_true_iff. tauto. Qed.

Local Lemma bool_imp_refl a : bool_implies a a.
Proof. exact (fun h => h). Qed.

Local Lemma forallb_mono {A B} (R : A -> B -> Prop) (p : A -> bool) (q : B -> bool) xs ys :
  Forall2 R xs ys -> (forall x y, R x y -> bool_implies (p x) (q y)) ->
  bool_implies (forallb p xs) (forallb q ys).
Proof.
  intros related step. induction related; simpl; [apply bool_imp_refl|].
  apply andb_mono; auto.
Qed.

Local Lemma existsb_mono {A B} (R : A -> B -> Prop) (p : A -> bool) (q : B -> bool) xs ys :
  Forall2 R xs ys -> (forall x y, R x y -> bool_implies (p x) (q y)) ->
  bool_implies (existsb p xs) (existsb q ys).
Proof.
  intros related step. induction related; simpl; [apply bool_imp_refl|].
  apply orb_mono; auto.
Qed.

Definition factor_le f g :=
  factor_dim f = factor_dim g /\ verdict_le (factor_marks f) (factor_marks g) /\
  forall h, bool_implies (target_grpd f h) (target_grpd g h).

Lemma ps_factor_mono fs gs seen :
  Forall2 factor_le fs gs -> bool_implies (ps_factor seen fs) (ps_factor seen gs).
Proof.
  intros related. revert seen. induction related; intros seen; simpl; [apply bool_imp_refl|].
  destruct H as [dims [[_ pseudo] _]].
  unfold positive. rewrite dims. apply orb_mono; [|apply IHrelated].
  apply andb_mono; [apply bool_imp_refl|].
  apply andb_mono; [apply bool_imp_refl|exact pseudo].
Qed.

Lemma obj_segment_mono fs gs prefix :
  Forall2 factor_le fs gs -> bool_implies (obj_segment prefix fs) (obj_segment prefix gs).
Proof.
  intros related. revert prefix. induction related; intros prefix; simpl; [apply bool_imp_refl|].
  destruct H as [dims [_ obj]]. rewrite dims.
  apply orb_mono; [apply obj|apply IHrelated].
Qed.

Lemma gray_inv_mono fs gs : Forall2 factor_le fs gs -> bool_implies (gray_inv fs) (gray_inv gs).
Proof.
  intros related. unfold gray_inv.
  apply orb_mono.
  - eapply existsb_mono; [exact related|].
    intros x y [dims [[invertible _] _]]. unfold positive. rewrite dims.
    apply andb_mono; [apply bool_imp_refl|exact invertible].
  - apply orb_mono.
    + eapply forallb_mono; [exact related|].
      intros x y [dims [[invertible _] _]]. unfold positive. rewrite dims.
      apply andb_mono; [apply bool_imp_refl|exact invertible].
    + apply orb_mono; [now apply ps_factor_mono | now apply obj_segment_mono].
Qed.

Lemma gray_ps_mono fs gs : Forall2 factor_le fs gs -> bool_implies (gray_ps fs) (gray_ps gs).
Proof.
  intros related. unfold gray_ps. apply orb_mono; [now apply gray_inv_mono|].
  eapply existsb_mono; [exact related|].
  intros x y [dims [[_ pseudo] _]]. unfold positive. rewrite dims.
  apply andb_mono; [apply bool_imp_refl|exact pseudo].
Qed.

Local Lemma nth_verdict_monotone xs ys w :
  Forall2 verdict_le xs ys -> verdict_le (nth w xs no_marks) (nth w ys no_marks).
Proof.
  intros related. revert w. induction related; intros [|w]; simpl; try assumption; try apply IHrelated;
    split; apply bool_imp_refl.
Qed.

Section Stability.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (closed : forall k, scoped_ty 0 (const_ty sig k)).

Record respects (ms ms' : marks) (D : Ctx K) (s : Sub K) := {
  respects_inv : forall i, bool_implies (has_mark is_inv ms i)
    (jinv (judge sig ms' D (sub_lookup K s i)));
  respects_ps : forall i, bool_implies (has_mark is_ps ms i)
    (jps (judge sig ms' D (sub_lookup K s i)));
  respects_obj : forall i h, bool_implies (obj_grpd sig ms h (var i))
    (obj_grpd sig ms' h (sub_lookup K s i))
}.

Lemma subst_dim (A : Ty K) s : dim K (subst_ty A s) = dim K A.
Proof. induction A; cbn [subst_ty dim]; congruence. Qed.

Lemma subst_endpoints (A : Ty K) s t u :
  endpoints A = Some (t, u) ->
  endpoints (subst_ty A s) = Some (subst_tm K t s, subst_tm K u s).
Proof.
  revert t u. induction A as [|A IH a b]; intros t u ends; [discriminate|].
  destruct A as [|B p q].
  - cbn [endpoints] in ends. inversion ends. reflexivity.
  - apply IH. exact ends.
Qed.

Lemma closed_endpoints (A : Ty K) t i :
  scoped_ty 0 A -> endpoints A = Some (t, var i) -> False.
Proof.
  revert t i. induction A as [|A IH a b]; intros t i scoped ends; [discriminate|].
  destruct scoped as [A_ok [_ b_ok]].
  destruct A as [|B p q].
  - cbn [endpoints] in ends. inversion ends; subst. cbn [scoped_tm] in b_ok. lia.
  - apply (IH t i A_ok ends).
Qed.

Lemma closed_object_rule ms (A : Ty K) : scoped_ty 0 A -> obj_rule sig ms (Some A) = false.
Proof.
  intros scoped. cbn [obj_rule]. destruct (endpoints A) as [[t u]|] eqn:ends;
    [|reflexivity].
  destruct u as [i|D B s|k|k D annotations B s].
  - exact (False_rect _ (closed_endpoints A t i scoped ends)).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma obj_grpd_subst ms ms' D s (r : respects ms ms' D s) h t :
  bool_implies (obj_grpd sig ms h t) (obj_grpd sig ms' h (subst_tm K t s)).
Proof.
  destruct t as [i|G A sub|k|k G annotations A sub]; try discriminate.
  apply (respects_obj _ _ _ _ r i h).
Qed.

Lemma obj_rule_subst ms ms' D s (r : respects ms ms' D s) A :
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ms' (Some (subst_ty A s))).
Proof.
  cbn [obj_rule]. destruct (endpoints A) as [[t u]|] eqn:ends; [|discriminate].
  rewrite (subst_endpoints A s t u ends), subst_dim.
  apply andb_mono; [apply (obj_grpd_subst ms ms' D s r)|apply bool_imp_refl].
Qed.

Lemma judge_inv_obj ms G t :
  bool_implies (obj_rule sig ms (candidate_type sig G t)) (jinv (judge sig ms G t)).
Proof.
  destruct t as [i|D A s|k|k D annotations A s].
  - cbn [candidate_type judge jinv]. unfold bool_implies. rewrite orb_true_iff. tauto.
  - destruct A; cbn [candidate_type subst_ty judge coherence_verdict jinv obj_rule endpoints];
      try discriminate.
    unfold bool_implies. rewrite !orb_true_iff. tauto.
  - apply bool_imp_refl.
  - apply bool_imp_refl.
Qed.

Lemma judge_ps_inv ms G t :
  bool_implies (jinv (judge sig ms G t) && dim_at_least_two sig (candidate_type sig G t))
    (jps (judge sig ms G t)).
Proof.
  destruct t as [i|D A s|k|k D annotations A s].
  - cbn [candidate_type judge jinv jps]. unfold bool_implies. rewrite orb_true_iff. tauto.
  - destruct A; cbn [judge coherence_verdict candidate_type subst_ty jinv jps
      dim_at_least_two dim Nat.ltb]; try discriminate.
    unfold bool_implies. rewrite !andb_true_iff, !orb_true_iff. tauto.
  - apply bool_imp_refl.
  - apply bool_imp_refl.
Qed.

Lemma sub_terms_compose r s :
  sub_terms sig (compose K r s) = map (fun t => subst_tm K t s) (sub_terms sig r).
Proof.
  induction r; cbn [sub_terms compose]; [reflexivity|].
  now rewrite map_app, IHr.
Qed.

Lemma factors_subst ms ms' D s (r : respects ms ms' D s) cs outs tuple args xs ys :
  Forall2 verdict_le xs ys ->
  Forall2 factor_le (factors sig ms cs xs args outs tuple)
    (factors sig ms' cs ys (map (fun t => subst_tm K t s) args) outs tuple).
Proof.
  intros judgments. revert tuple.
  induction outs as [|o outs IH]; intros [|w ws]; simpl; try constructor.
  - split; [reflexivity|]. split; [now apply nth_verdict_monotone|].
    intros h. rewrite nth_error_map. destruct (nth_error args o); [|discriminate].
    apply (obj_grpd_subst ms ms' D s r).
  - apply IH.
Qed.

Lemma coherence_verdict_subst ms ms' D s (r : respects ms ms' D s) G A t u sub xs ys :
  scoped_ty (sub_len K sub) (arr A t u) -> Forall2 verdict_le xs ys ->
  verdict_le (coherence_verdict sig ms G (arr A t u) xs sub)
    (coherence_verdict sig ms' G (arr A t u) ys (compose K sub s)).
Proof.
  intros scope judgments.
  pose proof (subst_ty_assoc (arr A t u) sub s scope) as assoc.
  pose proof (obj_rule_subst ms ms' D s r (subst_ty (arr A t u) sub)) as obj.
  rewrite assoc in obj.
  assert (grade : dim_at_least_two sig (Some (subst_ty (arr A t u) sub)) =
    dim_at_least_two sig (Some (subst_ty (arr A t u) (compose K sub s)))).
  { cbn [dim_at_least_two]. now rewrite !subst_dim. }
  assert (factors_related : forall g, Forall2 factor_le
    (factors sig ms (cells G) xs (sub_terms sig sub) (tl (objects G)) g)
    (factors sig ms' (cells G) ys (sub_terms sig (compose K sub s)) (tl (objects G)) g)).
  { intros g. rewrite sub_terms_compose. now apply (factors_subst ms ms' D s r). }
  assert (ops_inv : bool_implies
    (forallb (fun g => gray_inv (factors sig ms (cells G) xs
      (sub_terms sig sub) (tl (objects G)) g)) (top_chain (homs G)))
    (forallb (fun g => gray_inv (factors sig ms' (cells G) ys
      (sub_terms sig (compose K sub s)) (tl (objects G)) g)) (top_chain (homs G)))).
  { unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (gray_inv_mono _ _ (factors_related g) (valid g present)). }
  assert (ops_ps : bool_implies
    (forallb (fun g => gray_ps (factors sig ms (cells G) xs
      (sub_terms sig sub) (tl (objects G)) g)) (top_chain (homs G)))
    (forallb (fun g => gray_ps (factors sig ms' (cells G) ys
      (sub_terms sig (compose K sub s)) (tl (objects G)) g)) (top_chain (homs G)))).
  { unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (gray_ps_mono _ _ (factors_related g) (valid g present)). }
  unfold verdict_le. cbn [coherence_verdict jinv jps].
  split.
  - apply orb_mono; [apply bool_imp_refl|].
    apply orb_mono; [|exact obj]. now apply andb_mono; [apply bool_imp_refl|].
  - rewrite <- grade. apply andb_mono; [apply bool_imp_refl|].
    apply orb_mono.
    + now apply andb_mono; [apply bool_imp_refl|].
    + apply orb_mono; [apply bool_imp_refl|].
      apply orb_mono; [|exact obj]. now apply andb_mono; [apply bool_imp_refl|].
Qed.

Section MarkSubstitution.
Context (ms ms' : marks) (D : Ctx K) (s : Sub K) (r : respects ms ms' D s).

Fixpoint judge_substitution G t A (typed : wf_tm sig side G t A) {struct typed} :
  wf_sub sig side D s G ->
  verdict_le (judge sig ms G t) (judge sig ms' D (subst_tm K t s))
with judge_substitution_args G args E (typed : wf_sub sig side G args E) {struct typed} :
  wf_sub sig side D s G ->
  Forall2 verdict_le (judge_sub sig ms G args) (judge_sub sig ms' D (compose K args s)).
Proof.
  - intros sub.
    destruct typed as [G i A w found | G E B t u args p w body test da | G k w v].
    + pose proof (typed_sub_lookup sig side closed D s G sub w i A found) as typed_arg.
      pose proof (candidate_type_of_derivation sig side D _ _ typed_arg) as type_arg.
      assert (object_case : bool_implies (obj_rule sig ms (lookup G i))
          (jinv (judge sig ms' D (sub_lookup K s i)))).
      { intros h. apply judge_inv_obj. rewrite type_arg.
        apply (obj_rule_subst ms ms' D s r A). now rewrite <- found. }
      assert (keeps_inv : bool_implies (jinv (judge sig ms G (var i)))
          (jinv (judge sig ms' D (sub_lookup K s i)))).
      { cbn [judge jinv]. intros yes. apply orb_true_iff in yes as [direct|object].
        - exact (respects_inv _ _ _ _ r i direct).
        - exact (object_case object). }
      unfold verdict_le. cbn [subst_tm]. split; [exact keeps_inv|].
      cbn [judge jps]. intros marked. apply orb_true_iff in marked as [direct|derived].
      * exact (respects_ps _ _ _ _ r i direct).
      * apply andb_true_iff in derived as [old_inv grade].
        apply judge_ps_inv. apply andb_true_iff. split.
        -- exact (keeps_inv old_inv).
        -- rewrite type_arg, found in *. cbn [dim_at_least_two]. now rewrite subst_dim.
    + cbn [subst_tm judge].
      apply (coherence_verdict_subst ms ms' D s r).
      * rewrite (proj2 (sub_scoped sig side closed G args E da)).
        exact (ty_scoped sig side closed E (arr B t u) body).
      * exact (judge_substitution_args G args E da sub).
    + cbn [subst_tm]. unfold verdict_le. cbn [judge jinv jps].
      rewrite (closed_object_rule ms _ (closed k)). simpl.
      now split; unfold bool_implies; discriminate.
  - destruct typed as [G w | G args E arg A da dt]; intros sub.
    + constructor.
    + change (Forall2 verdict_le (judge_sub sig ms G args ++ [judge sig ms G arg])
        (judge_sub sig ms' D (compose K args s) ++ [judge sig ms' D (subst_tm K arg s)])).
      apply Forall2_app.
      * exact (judge_substitution_args G args E da sub).
      * constructor; [exact (judge_substitution G arg (subst_ty A args) dt sub)|constructor].
Qed.

End MarkSubstitution.

End Stability.
