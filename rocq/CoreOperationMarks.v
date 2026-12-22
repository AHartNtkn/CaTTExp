From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  SealedHead CoreOperations CoreOperationScope.
Import ListNotations.

Lemma mark_and a b c d :
  bool_implies a c -> bool_implies b d -> bool_implies (a && b) (c && d).
Proof. unfold bool_implies. rewrite !andb_true_iff. tauto. Qed.

Lemma mark_or a b c d :
  bool_implies a c -> bool_implies b d -> bool_implies (a || b) (c || d).
Proof. unfold bool_implies. rewrite !orb_true_iff. tauto. Qed.

Lemma mark_refl a : bool_implies a a.
Proof. now intros x. Qed.

Lemma mark_nth xs ys i :
  Forall2 verdict_le xs ys -> verdict_le (nth i xs no_marks) (nth i ys no_marks).
Proof.
  intros related. revert i. induction related; intros [|i]; cbn [nth];
    try assumption; try apply IHrelated; split; apply mark_refl.
Qed.

Section Marks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (heads : K -> option (operation_interface K)).
Context (coh_case op_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Local Notation mctx := (marked_ctx sig heads coh_case op_case).
Local Notation mtm := (marked_tm sig heads coh_case op_case).
Local Notation msub := (marked_sub sig heads coh_case op_case).
Local Notation observe := (marked_judge sig heads coh_case op_case).
Local Notation observe_sub := (marked_judge_sub sig heads coh_case op_case).
Local Notation requirement := (satisfies_mark sig heads coh_case op_case).
Local Notation parameters := (satisfies_parameters sig heads coh_case op_case).
Hypothesis closed_constants : forall k, scoped_ty 0 (const_ty sig k).

Lemma marked_object ms G t :
  bool_implies (obj_rule sig ms (candidate_type sig G t)) (jinv (observe ms G t)).
Proof.
  destruct t as [i|D A r|k|k D ns A r].
  - cbn [candidate_type marked_judge judge jinv]. unfold bool_implies. rewrite orb_true_iff. tauto.
  - destruct A; cbn [candidate_type subst_ty marked_judge marked_coherence jinv obj_rule endpoints];
      try discriminate.
    unfold bool_implies. rewrite !orb_true_iff. tauto.
  - apply mark_refl.
  - cbn [candidate_type marked_judge add_object_verdict jinv].
    unfold bool_implies. rewrite orb_true_iff. tauto.
Qed.

Lemma marked_cell_pseudo ms G t :
  bool_implies (jinv (observe ms G t) && dim_at_least_two sig (candidate_type sig G t))
    (jps (observe ms G t)).
Proof.
  destruct t as [i|D A r|k|k D ns A r].
  - cbn [candidate_type marked_judge judge jinv jps]. unfold bool_implies. rewrite orb_true_iff. tauto.
  - destruct A; cbn [candidate_type marked_judge marked_coherence subst_ty jinv jps dim_at_least_two dim Nat.ltb];
      try discriminate.
    unfold bool_implies. rewrite !andb_true_iff, !orb_true_iff. tauto.
  - apply mark_refl.
  - cbn [candidate_type marked_judge add_object_verdict jinv jps].
    unfold bool_implies. rewrite orb_true_iff. tauto.
Qed.

Lemma parameter_at ms G s ns i m :
  parameters ms G s ns = true -> In (i, m) ns ->
  i < sub_len K s /\ requirement ms G (sub_lookup K s i) m = true.
Proof.
  unfold satisfies_parameters. rewrite forallb_forall.
  intros tested member. specialize (tested (i, m) member).
  change (Nat.ltb i (sub_len K s) && requirement ms G (sub_lookup K s i) m = true) in tested.
  rewrite andb_true_iff, Nat.ltb_lt in tested. exact tested.
Qed.

Lemma has_mark_at test ns i :
  has_mark test ns i = true -> exists tag, In (i, tag) ns /\ test tag = true.
Proof.
  unfold has_mark. rewrite existsb_exists. intros ([j tag] & present & checked).
  cbn in checked. apply andb_true_iff in checked as [index mark_ok].
  apply Nat.eqb_eq in index. subst j. now exists tag.
Qed.

Lemma parameter_object ms ms' G s : parameters ms' G s ms = true ->
  forall i h, bool_implies (obj_grpd sig ms h (var i))
    (obj_grpd sig ms' h (sub_lookup K s i)).
Proof.
  intros verified i h yes. cbn [obj_grpd] in yes.
  apply has_mark_at in yes as (tag & present & grade).
  destruct (parameter_at ms' G s ms i tag verified present) as [_ proof].
  destruct tag as [| |floor|offset]; try discriminate.
  - cbn [grpd_le] in grade. apply Nat.leb_le in grade.
    exact (object_mark_monotone sig ms' floor h _ grade proof).
  - cbn [grpd_le] in grade. apply andb_true_iff in grade as [positive enough].
    apply Nat.ltb_lt in positive. apply Nat.leb_le in enough.
    eapply object_mark_monotone; [|exact proof]. lia.
Qed.

Lemma marked_object_subst ms ms' G s (verified : parameters ms' G s ms = true) h t :
  bool_implies (obj_grpd sig ms h t) (obj_grpd sig ms' h (subst_tm K t s)).
Proof.
  destruct t; try discriminate. apply (parameter_object ms ms' G s verified).
Qed.

Lemma marked_object_type_subst ms ms' G s (verified : parameters ms' G s ms = true) A :
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ms' (Some (subst_ty A s))).
Proof.
  cbn [obj_rule]. destruct (endpoints A) as [[t u]|] eqn:ends; [|discriminate].
  rewrite (subst_endpoints sig A s t u ends), (subst_dim sig).
  apply mark_and; [apply (marked_object_subst ms ms' G s verified)|apply mark_refl].
Qed.

Lemma marked_factors_transport ms ms' f cs outs tuple args xs ys :
  Forall2 verdict_le xs ys ->
  (forall h t, bool_implies (obj_grpd sig ms h t) (obj_grpd sig ms' h (f t))) ->
  Forall2 factor_le (factors sig ms cs xs args outs tuple)
    (factors sig ms' cs ys (map f args) outs tuple).
Proof.
  intros judgments object_map. revert tuple.
  induction outs as [|o outs IH]; intros [|w ws]; simpl; try constructor.
  - split; [reflexivity|]. split; [now apply mark_nth|].
    intros h. rewrite nth_error_map. destruct (nth_error args o); [apply object_map|discriminate].
  - apply IH.
Qed.

Lemma marked_coherence_transport ms ms' f D A t u r r' xs ys :
  Forall2 verdict_le xs ys -> sub_terms sig r' = map f (sub_terms sig r) ->
  (forall h v, bool_implies (obj_grpd sig ms h v) (obj_grpd sig ms' h (f v))) ->
  bool_implies (obj_rule sig ms (Some (subst_ty (arr A t u) r)))
    (obj_rule sig ms' (Some (subst_ty (arr A t u) r'))) ->
  verdict_le (marked_coherence sig coh_case op_case ms D (arr A t u) xs r)
    (marked_coherence sig coh_case op_case ms' D (arr A t u) ys r').
Proof.
  intros comparisons args object_map object_result.
  assert (factors_related : forall g, Forall2 factor_le
    (factors sig ms (cells D) xs (sub_terms sig r) (tl (objects D)) g)
    (factors sig ms' (cells D) ys (sub_terms sig r') (tl (objects D)) g)).
  { intros g. rewrite args. now apply marked_factors_transport. }
  assert (ops_inv : bool_implies
    (forallb (fun g => gray_inv (factors sig ms (cells D) xs
      (sub_terms sig r) (tl (objects D)) g)) (top_chain (homs D)))
    (forallb (fun g => gray_inv (factors sig ms' (cells D) ys
      (sub_terms sig r') (tl (objects D)) g)) (top_chain (homs D)))).
  { unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (gray_inv_mono _ _ (factors_related g) (valid g present)). }
  assert (ops_ps : bool_implies
    (forallb (fun g => gray_ps (factors sig ms (cells D) xs
      (sub_terms sig r) (tl (objects D)) g)) (top_chain (homs D)))
    (forallb (fun g => gray_ps (factors sig ms' (cells D) ys
      (sub_terms sig r') (tl (objects D)) g)) (top_chain (homs D)))).
  { unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (gray_ps_mono _ _ (factors_related g) (valid g present)). }
  assert (dim_same : dim_at_least_two sig (Some (subst_ty (arr A t u) r)) =
    dim_at_least_two sig (Some (subst_ty (arr A t u) r'))).
  { cbn [dim_at_least_two]. now rewrite !(subst_dim sig). }
  unfold verdict_le. cbn [marked_coherence jinv jps].
  assert (inv_mono : bool_implies
    (coh_case D A t u || ((op_case D A t u &&
       forallb (fun g => gray_inv (factors sig ms (cells D) xs
         (sub_terms sig r) (tl (objects D)) g)) (top_chain (homs D))) ||
         obj_rule sig ms (Some (subst_ty (arr A t u) r))))
    (coh_case D A t u || ((op_case D A t u &&
       forallb (fun g => gray_inv (factors sig ms' (cells D) ys
         (sub_terms sig r') (tl (objects D)) g)) (top_chain (homs D))) ||
         obj_rule sig ms' (Some (subst_ty (arr A t u) r'))))).
  { apply mark_or; [apply mark_refl|]. apply mark_or; [|exact object_result].
    now apply mark_and; [apply mark_refl|]. }
  split; [exact inv_mono|]. rewrite <- dim_same.
  apply mark_and; [apply mark_refl|]. apply mark_or; [|exact inv_mono].
  now apply mark_and; [apply mark_refl|].
Qed.

Lemma marked_operation_verdict_transport ms ms' A B declared :
  dim K A = dim K B ->
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ms' (Some B)) ->
  verdict_le (add_object_verdict sig ms A declared) (add_object_verdict sig ms' B declared).
Proof.
  intros dims object. unfold verdict_le, add_object_verdict. cbn [jinv jps dim_at_least_two].
  rewrite dims. split.
  - now apply mark_or; [apply mark_refl|].
  - apply mark_or; [apply mark_refl|]. apply mark_and; [|apply mark_refl].
    now apply mark_or; [apply mark_refl|].
Qed.

Section Substitute.
Context (ms ms' : marks) (G : Ctx K) (s : Sub K).

Fixpoint marked_judge_substitute D t A (typed : mtm ms D t A) {struct typed} :
  msub ms' G s D ms -> verdict_le (observe ms D t) (observe ms' G (subst_tm K t s))
with marked_judges_substitute D r E ns (typed : msub ms D r E ns) {struct typed} :
  msub ms' G s D ms -> Forall2 verdict_le (observe_sub ms D r) (observe_sub ms' G (compose K r s)).
Proof.
  - intros sub.
    pose proof (marked_sub_parameters sig heads coh_case op_case ms' G s D ms sub) as verified.
    destruct typed as [D i A ctx found|D k ctx valid|D E B t u r p ctx b test args|D name head r entry args].
    + assert (closed : closed_context sig D).
      { intros j T at_j. exact (marked_lookup_scope sig heads coh_case op_case closed_constants ms D ctx j T at_j). }
      pose proof (marked_lookup_sub sig heads coh_case op_case closed_constants ms' G s D ms sub
        closed i A found) as absolute.
      pose proof (marked_tm_candidate sig heads coh_case op_case ms' G _ _ absolute) as typed_arg.
      assert (inv_kept : bool_implies (jinv (observe ms D (var i)))
        (jinv (observe ms' G (sub_lookup K s i)))).
      { cbn [marked_judge judge jinv]. intros yes. apply orb_true_iff in yes as [direct|object].
        - apply has_mark_at in direct as (tag & present & flag). destruct tag; try discriminate.
          exact (proj2 (parameter_at ms' G s ms i inv verified present)).
        - apply marked_object. rewrite typed_arg. apply (marked_object_type_subst ms ms' G s verified).
          now rewrite <- found. }
      unfold verdict_le. cbn [subst_tm]. split; [exact inv_kept|].
      cbn [marked_judge judge jps]. intros yes. apply orb_true_iff in yes as [direct|derived].
      * apply has_mark_at in direct as (tag & present & flag). destruct tag; try discriminate.
        exact (proj2 (parameter_at ms' G s ms i ps_mark verified present)).
      * apply andb_true_iff in derived as [invertible grade]. apply marked_cell_pseudo.
        apply andb_true_iff. split; [exact (inv_kept invertible)|].
        rewrite typed_arg, found in *. cbn [dim_at_least_two]. now rewrite (subst_dim sig).
    + cbn [subst_tm marked_judge judge jinv jps]. unfold verdict_le.
      rewrite (closed_object_rule sig ms _ (closed_constants k)). simpl.
      now split; unfold bool_implies; discriminate.
    + cbn [subst_tm marked_judge].
      eapply marked_coherence_transport with (f := fun term => subst_tm K term s).
      * exact (marked_judges_substitute D r E [] args sub).
      * apply (sub_terms_compose sig).
      * apply (marked_object_subst ms ms' G s verified).
      * pose proof (marked_ty_scope sig heads coh_case op_case closed_constants [] E _ b) as scoped.
        rewrite <- (proj2 (marked_sub_scope sig heads coh_case op_case closed_constants ms D r E [] args))
          in scoped.
        rewrite <- subst_ty_assoc by exact scoped.
        apply (marked_object_type_subst ms ms' G s verified).
    + cbn [subst_tm marked_judge]. apply marked_operation_verdict_transport.
      * now rewrite !(subst_dim sig).
      * pose proof (operation_result_scoped head) as scoped.
        rewrite <- (proj2 (marked_sub_scope sig heads coh_case op_case closed_constants
          ms D r _ _ args)) in scoped.
        rewrite <- subst_ty_assoc by exact scoped.
        apply (marked_object_type_subst ms ms' G s verified).
  - destruct typed as [D ns w marks_ok|D r E t A ns prefix term marks_ok]; intros sub.
    + constructor.
    + cbn [observe_sub compose].
      apply Forall2_app.
      * exact (marked_judges_substitute D r E [] prefix sub).
      * constructor; [exact (marked_judge_substitute D t _ term sub)|constructor].
Qed.
End Substitute.

End Marks.
