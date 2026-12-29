(* Contraction of the upper equality faces of a generic reflexivity context. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ReflexivityTemplate ContractionTrace ContractionTraceSolutions RenamingSyntax.

Local Lemma contraction_dimension_weaken n A :
  contraction_dimension (wk_ty n A) = contraction_dimension A.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub. apply contraction_dimension_substitution.
Qed.

Local Lemma reflexivity_template_dimension H A :
  In A (reflexivity_context H) ->
  contraction_dimension A <= contraction_dimension (reflexivity_shape_type H).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|].
    + unfold reflexivity_context, reflexivity_shape_context.
      match goal with |- _ -> ?rhs =>
        change (In A (reflexivity_shape_type (Hom (Some (Xs,Z)) g []) ::
          tel_ctx (repeat star (S (length Xs)) ++ [])) -> rhs) end.
      assert (stars : forall n i D, tel_ctx_from i (repeat star n) D = repeat star n ++ D).
      { induction n as [|n IHn]; intros i D; [reflexivity|].
        cbn [repeat tel_ctx_from lower_ty ren_ty tr_ty]. rewrite IHn.
        change (repeat star n ++ [star] ++ D = repeat star (S n) ++ D).
        rewrite app_assoc. f_equal. change (repeat star n ++ repeat star 1 = repeat star (1+n)).
        rewrite <- repeat_app. f_equal. lia. }
      rewrite app_nil_r. unfold tel_ctx. rewrite stars, app_nil_r.
      intros [<-|inside]; [lia|]. apply repeat_spec in inside as ->. cbn [contraction_dimension]. lia.
    + cbn [reflexivity_context reflexivity_shape_context generic_ctx generic_faces dim faces
        base_of app seq flat_map tel_ctx tel_ctx_from].
      intros [<-|[]]. lia.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    unfold reflexivity_context in *. rewrite reflexivity_shape_context_add_face, reflexivity_shape_type_add_face.
    cbn [In contraction_dimension]. rewrite contraction_dimension_weaken.
    intros [<- | [<- | inside]].
    + cbn [contraction_dimension]. rewrite contraction_dimension_weaken. lia.
    + rewrite contraction_dimension_weaken. lia.
    + specialize (IH inside). lia.
Qed.

Local Lemma substitute_fixed_above f n A :
  (forall x, n <= x -> f x = var x) -> sub_ty f (wk_ty n A) = wk_ty n A.
Proof.
  intros fixed. unfold wk_ty. rewrite ren_ty_as_sub.
  apply sub_ty_comp. intros x. cbn [sub tr_tm]. apply fixed. lia.
Qed.

Lemma reflexivity_now_fixed P D f n j :
  (forall x, length P <= x -> f x = var x) ->
  now (P ++ D) (State f n) (length P + j) = tyat (P ++ D) (length P + j).
Proof.
  intros fixed. unfold now. cbn [kappa]. rewrite reflexivity_prefix_lookup.
  now apply substitute_fixed_above.
Qed.

Lemma reflexivity_tyat_top P A D :
  tyat (P ++ A :: D) (length P) = wk_ty (S (length P)) A.
Proof.
  unfold tyat. rewrite nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.

Local Lemma filter_id_local {X} (test : X -> bool) xs :
  (forall x, In x xs -> test x = true) -> filter test xs = xs.
Proof. induction xs; cbn [filter In]; intros each; [reflexivity|].
  rewrite each by now left. f_equal. apply IHxs. intros; apply each; now right.
Qed.

Local Lemma without_first_two o n :
  without o (S o) (seq o (S (S n))) = seq (o+2) n.
Proof.
  unfold without. cbn [seq filter]. rewrite Nat.eqb_refl. cbn [orb negb filter].
  rewrite Nat.eqb_refl, Bool.orb_true_r. cbn [negb filter].
  replace (S (S o)) with (o+2) by lia.
  apply filter_id_local. intros i inside. apply in_seq in inside.
  apply Bool.negb_true_iff, Bool.orb_false_iff. split; apply Nat.eqb_neq; lia.
Qed.

Lemma reflexivity_eq_tyat_top P H t u :
  tyat (P ++ reflexivity_context (with_face H Eq t u)) (length P) =
  cell Eq (gap_of H) (wk_ty (S (S (S (length P)))) (reflexivity_shape_type H))
    (var (S (S (length P)))) (var (S (length P))).
Proof.
  rewrite reflexivity_context_add_face, reflexivity_tyat_top.
  match goal with |- _ = ?rhs =>
    change (cell Eq (gap_of H) (wk_ty (S (length P)) (wk_ty 2 (reflexivity_shape_type H)))
      (var (S (length P) + 1)) (var (S (length P) + 0)) = rhs) end.
  rewrite wk_ty_plus. f_equal; f_equal; lia.
Qed.

Local Lemma reflexivity_eq_current_top P H t u f :
  let D := reflexivity_context (with_face H Eq t u) in
  let o := length P in
  (forall x, o <= x -> f x = var x) ->
  now (P ++ D) (State f (seq o (length D))) o =
  cell Eq (gap_of H) (wk_ty (S (S (S o))) (reflexivity_shape_type H)) (var (S (S o))) (var (S o)).
Proof.
  cbn zeta. intros fixed.
  pose proof (reflexivity_now_fixed P (reflexivity_context (with_face H Eq t u)) f (seq (length P) (length (reflexivity_context (with_face H Eq t u)))) 0 fixed) as same.
  rewrite Nat.add_0_r in same. rewrite same.
  apply reflexivity_eq_tyat_top.
Qed.

Local Lemma reflexivity_top_highest P H t u f x :
  let D := reflexivity_context (with_face H Eq t u) in
  let o := length P in
  (forall i, o <= i -> f i = var i) ->
  In x (seq o (length D)) ->
  contraction_dimension (now (P ++ D) (State f (seq o (length D))) x) <=
  contraction_dimension (now (P ++ D) (State f (seq o (length D))) o).
Proof.
  cbn zeta. intros fixed inside. apply in_seq in inside.
  set (D := reflexivity_context (with_face H Eq t u)) in *.
  replace x with (length P + (x - length P)) by lia.
  rewrite reflexivity_now_fixed, reflexivity_prefix_lookup, contraction_dimension_weaken by exact fixed.
  pose proof (reflexivity_eq_current_top P H t u f fixed) as top.
  fold D in top. rewrite top.
  cbn [contraction_dimension]. rewrite contraction_dimension_weaken.
  unfold tyat. destruct (nth_error D (x - length P)) as [A|] eqn:found.
  - rewrite contraction_dimension_weaken.
    apply nth_error_In in found. unfold D in found.
    pose proof (reflexivity_template_dimension _ _ found) as bound.
    rewrite reflexivity_shape_type_add_face in bound. cbn [contraction_dimension] in bound.
    now rewrite contraction_dimension_weaken in bound.
  - cbn [contraction_dimension]. lia.
Qed.

Lemma reflexivity_remove_top_eq P H t u f :
  let D := reflexivity_context (with_face H Eq t u) in
  let o := length P in
  let prefix := P ++ [reflexivity_shape_type (with_face H Eq t u);
                       wk_ty 1 (reflexivity_shape_type H)] in
  (forall i, o <= i -> f i = var i) ->
  exists next,
    step (P ++ D) (State f (seq o (length D))) next /\
    P ++ D = prefix ++ reflexivity_context H /\
    rest next = seq (length prefix) (length (reflexivity_context H)) /\
    (forall i, length prefix <= i -> kappa next i = var i) /\
    solves_equality (P ++ D) (kappa next) o.
Proof.
  cbn zeta. intros fixed.
  set (o := length P).
  set (g := gap_of H).
  set (B := wk_ty (S (S (S o))) (reflexivity_shape_type H)).
  set (D := reflexivity_context (with_face H Eq t u)).
  set (replace := contraction_update o (S o) g B (var (S (S o)))).
  assert (new_length :
    length (P ++ [reflexivity_shape_type (with_face H Eq t u); wk_ty 1 (reflexivity_shape_type H)]) =
    o+2) by (rewrite length_app; reflexivity).
  exists (State (fun i => sub replace (f i)) (without o (S o) (seq o (length D)))).
  split.
  - change (step (P ++ D) (State f (seq o (length D)))
      (State (fun i => sub replace (kappa (State f (seq o (length D))) i))
        (without o (S o) (rest (State f (seq o (length D))))))).
    unfold replace, contraction_update.
    apply (step_at _ _ o (S o) (var (S (S o))) g B (var (S (S o))) (var (S o))).
    + cbn [rest]. apply in_seq. unfold D. rewrite reflexivity_context_add_face. cbn [length]. lia.
    + cbn [rest]. apply in_seq. unfold D. rewrite reflexivity_context_add_face. cbn [length]. lia.
    + exact (reflexivity_eq_current_top P H t u f fixed).
    + now left.
    + exists (var (S o)). unfold skip. cbn [ren tr_tm]. now rewrite Nat.ltb_irrefl.
    + intros x inside _. exact (reflexivity_top_highest P H t u f x fixed inside).
    + intros z same. inversion same. lia.
  - split.
    + unfold D. rewrite <- app_assoc, reflexivity_context_add_face, reflexivity_shape_type_add_face. reflexivity.
    + rewrite new_length. split.
      * cbn [rest]. unfold D. rewrite reflexivity_context_add_face. cbn [length]. apply without_first_two.
      * assert (preserved : forall i, o+2 <= i -> sub replace (f i) = var i).
        { intros i inside. rewrite fixed by lia.
          unfold replace, contraction_update. cbn [sub tr_tm].
          destruct (Nat.eqb_spec i (S o)); [lia|].
          destruct (Nat.eqb_spec i o); [lia|reflexivity]. }
        split; [exact preserved|].
        change (solves_equality (P ++ D) (compose_sub f replace) o).
        unfold replace.
        apply (contraction_step_solves (P ++ D) (State f (seq o (length D)))
          o (S o) g B (var (S (S o))) (var (S o)) (var (S (S o)))).
        -- cbn [kappa]. apply fixed. lia.
        -- lia.
        -- exact (reflexivity_eq_current_top P H t u f fixed).
        -- now left.
        -- change (sub replace (var (S (S o))) = var (S (S o))).
           rewrite <- (fixed (S (S o))) at 1 by lia. apply preserved. lia.
        -- change (sub_ty replace B = B). unfold B.
           apply substitute_fixed_above. intros i inside.
           change (sub replace (var i) = var i).
           rewrite <- (fixed i) at 1 by lia. apply preserved. lia.
Qed.
