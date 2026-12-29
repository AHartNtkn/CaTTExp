(* The images of a contraction are supported by its surviving names. *)
From CaTTExp.Kernel Require Import CompactContext Rules Scope.
From CaTTExp.Facts Require Import ContractionNameSupport ContractionRank ContractionTrace ScopeTraversal Substitution TypingScope.

Definition survivor_support (D : list ty) st :=
  forall x, x < length D -> List.incl (tm_names (length D) (kappa st x)) (rest st).

Local Lemma survivor_support_step D st c y g B u :
  scoped_state D st ->
  survivor_support D st ->
  List.incl (endpoint_support D B u) (rest st) ->
  ~ In c (endpoint_support D B u) ->
  ~ In y (endpoint_support D B u) ->
  survivor_support D
    (State (compose_sub (kappa st) (contraction_update c y g B u)) (without c y (rest st))).
Proof.
  intros scoped previous endpoint not_cell not_endpoint x x_bound dep used.
  cbn [kappa rest compose_sub] in used |- *.
  apply (names_after_term_substitution (length D)) in used; [|now apply scoped].
  apply in_flat_map in used as (i & in_before & in_image).
  apply survives_removal.
  assert (from_endpoint : In dep (endpoint_support D B u) ->
    In dep (rest st) /\ dep <> c /\ dep <> y).
  { intros in_endpoint. repeat split; try (intros ->; contradiction). now apply endpoint. }
  unfold contraction_update in in_image.
  destruct (i =? y) eqn:from_y.
  - apply from_endpoint, in_or_app. now right.
  - destruct (i =? c) eqn:from_c.
    + apply from_endpoint. now apply reflexivity_names in in_image.
    + apply variable_names in in_image. destruct in_image as [<-|[]].
      repeat split.
      * exact (previous _ x_bound _ in_before).
      * now apply Nat.eqb_neq.
      * now apply Nat.eqb_neq.
Qed.

Theorem survivor_support_from_endpoint_closure Σ D st :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  ranked_endpoint_closure D ->
  steps D (State var (seq 0 (length D))) st ->
  survivor_support D st.
Proof.
  intros checked typed closed path.
  pose proof (checked_context_scope Σ checked D typed) as scope.
  assert (preservation : forall before after, steps D before after ->
    steps D (State var (seq 0 (length D))) before ->
    survivor_support D before -> survivor_support D after).
  { intros before after run. induction run as [s|s middle out next tail IH]; [tauto|].
    intros prefix survivors. apply IH.
    - eapply append_steps; [exact prefix|exact (steps_one D s middle middle next (steps_none D _))].
    - destruct next as [s c y u g B l r c_here y_here declaration ends absent highest earlier].
      destruct (ranked_prefixes_from_endpoint_closure Σ D s typed scope closed prefix) as [states [rank ranked]].
      pose proof (closed _ _ _ _ _ _ _ _ _ prefix states ranked c_here y_here declaration ends absent)
        as closure.
      destruct (ranked_endpoint_removal Σ D s c y g B l r u rank
        typed scope prefix states y_here declaration ends absent ranked closure) as (_ & _ & no_y & no_c).
      exact (survivor_support_step D s c y g B u states survivors
        (ranked_endpoint_names D s c y g B l r u rank ranked c_here declaration ends) no_c no_y). }
  apply (preservation _ _ path (steps_none D _)).
  intros x x_bound dep used. apply variable_names in used. destruct used as [<-|[]].
  apply in_seq. lia.
Qed.

Lemma surviving_name_index_lookup names x i :
  surviving_name_index x names = Some i -> nth_error names i = Some x.
Proof.
  revert i. induction names as [|y names IH]; [discriminate|].
  intros i found. cbn [surviving_name_index] in found.
  destruct (x =? y) eqn:match_head.
  - injection found as <-. cbn [nth_error]. apply Nat.eqb_eq in match_head. now subst.
  - destruct (surviving_name_index x names) as [j|] eqn:tail; [|discriminate].
    injection found as <-. cbn [nth_error]. now apply IH.
Qed.

Lemma surviving_name_index_exists names x :
  In x names -> exists i, surviving_name_index x names = Some i.
Proof.
  induction names as [|y names IH]; [now intros []|].
  intros inside. cbn [surviving_name_index]. destruct (x =? y) eqn:match_head.
  - now exists 0.
  - destruct inside as [<-|inside]; [now rewrite Nat.eqb_refl in match_head|].
    destruct (IH inside) as [i found]. rewrite found. now exists (S i).
Qed.

Local Definition scoped_compact_name names x :=
  match surviving_name_index x names with
  | Some i => var i
  | None => omit_name x x
  end.

Local Lemma scoped_compact_name_scope names x :
  scoped_tm (length names) (scoped_compact_name names x).
Proof.
  unfold scoped_compact_name. destruct (surviving_name_index x names) as [i|] eqn:found.
  - cbn [scoped_tm]. apply nth_error_Some.
    rewrite (surviving_name_index_lookup names x i found). discriminate.
  - unfold omit_name. rewrite Nat.eqb_refl. exact (conj I (conj I I)).
Qed.

Local Lemma scoped_compact_name_on names x :
  In x names -> compact_name names x = scoped_compact_name names x.
Proof.
  intros present.
  destruct (surviving_name_index_exists names x present) as [i found].
  unfold compact_name, scoped_compact_name. now rewrite found.
Qed.

Lemma compact_type_scope n names A :
  scoped_ty n A -> List.incl (ty_names n A) names ->
  scoped_ty (length names) (sub_ty (compact_name names) A).
Proof.
  intros scope supported.
  rewrite (substitute_agree_on_ty_names n A (compact_name names) (scoped_compact_name names))
    by (exact scope || (intros x used; apply scoped_compact_name_on, supported, used)).
  apply (substitute_ty_scope _ n); [intros x _; apply scoped_compact_name_scope|exact scope].
Qed.

Theorem compact_contraction_images D st :
  scoped_state D st ->
  survivor_support D st ->
  forall x, x < length D ->
  let compacted := sub (compact_name (rest st)) (kappa st x) in
  scoped_tm (length (rest st)) compacted /\
  sub (surviving_name (rest st)) compacted = kappa st x.
Proof.
  intros scoped supported x within compacted. unfold compacted. split.
  - rewrite (substitute_agree_on_tm_names (length D) _ (compact_name (rest st))
        (scoped_compact_name (rest st))).
    + apply (substitute_tm_scope _ (length D)).
      * intros i _. apply scoped_compact_name_scope.
      * now apply scoped.
    + now apply scoped.
    + intros i used. apply scoped_compact_name_on. exact (supported _ within _ used).
  - rewrite (sub_tm_comp _ _ _ (compose_sub (compact_name (rest st)) (surviving_name (rest st))))
      by reflexivity.
    transitivity (sub var (kappa st x)); [|now apply sub_tm_identity].
    apply (substitute_agree_on_tm_names (length D)); [now apply scoped|].
    intros i used.
    destruct (surviving_name_index_exists (rest st) i (supported x within i used)) as [j found].
    unfold compose_sub, compact_name. rewrite found.
    change (surviving_name (rest st) j = var i).
    unfold surviving_name. f_equal.
    eapply nth_error_nth. exact (surviving_name_index_lookup _ _ _ found).
Qed.
