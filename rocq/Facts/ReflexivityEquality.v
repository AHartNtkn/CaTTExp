(* Reflexivity for any typed hom, including an arbitrary suffix of equality faces. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution ContractionIdentity ContractionReflexivityTyping
  ContractionTrace ContractionTraceSolutions NamedScope PastingRenaming Presupposition
  ReflexivityDirected ReflexivityTemplate RenamingSyntax.
From CaTTExp.FreeStructure Require Import PlanarPieces.

(* Contraction of the top equality face in the generic template. *)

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

Lemma equality_identification_survives D first final i j :
  steps D first final -> kappa first i = kappa first j -> kappa final i = kappa final j.
Proof.
  induction 1 as [st|st next last first more IH]; intro same; [exact same|].
  apply IH. inversion first; subst. cbn [kappa]. now rewrite same.
Qed.

Lemma remove_top_equality P C T g f :
  let o := length P in
  let D := cell Eq g (wk_ty 2 T) (var 1) (var 0) :: wk_ty 1 T :: C in
  let initial := State f (seq o (length D)) in
  (forall i, o <= i -> f i = var i) ->
  now (P ++ D) initial o = cell Eq g (wk_ty (S (S (S o))) T) (var (S (S o))) (var (S o)) ->
  (forall i, In i (rest initial) -> is_eq (now (P ++ D) initial i) ->
    contraction_dimension (now (P ++ D) initial i) <= contraction_dimension (now (P ++ D) initial o)) ->
  exists next, step (P ++ D) initial next /\
    rest next = seq (o+2) (length C) /\
    (forall i, o+2 <= i -> kappa next i = var i) /\
    kappa next (S o) = var (S (S o)) /\ solves_equality (P ++ D) (kappa next) o.
Proof.
  intros o D initial fixed top maximum.
  set (B := wk_ty (S (S (S o))) T).
  set (replace := contraction_update o (S o) g B (var (S (S o)))).
  exists (State (fun i => sub replace (f i)) (without o (S o) (seq o (length D)))).
  split.
  - change (step (P ++ D) (State f (seq o (length D)))
      (State (fun i => sub replace (kappa (State f (seq o (length D))) i))
        (without o (S o) (rest (State f (seq o (length D))))))).
    unfold replace, contraction_update.
    apply (step_at _ _ o (S o) (var (S (S o))) g B (var (S (S o))) (var (S o))).
    + cbn [rest]. apply in_seq. unfold D. cbn [length]. lia.
    + cbn [rest]. apply in_seq. unfold D. cbn [length]. lia.
    + exact top.
    + now left.
    + exists (var (S o)). unfold skip. cbn [ren tr_tm]. now rewrite Nat.ltb_irrefl.
    + intros x inside eq. apply maximum; assumption.
    + intros z same. inversion same. lia.
  - split.
    + cbn [rest]. unfold D. cbn [length]. apply without_first_two.
    + assert (preserved : forall i, o+2 <= i -> sub replace (f i) = var i).
      { intros i inside. rewrite fixed by lia.
        unfold replace, contraction_update. cbn [sub tr_tm].
        destruct (Nat.eqb_spec i (S o)); [lia|].
        destruct (Nat.eqb_spec i o); [lia|reflexivity]. }
      split; [exact preserved|]. split.
      * change (sub replace (f (S o)) = var (S (S o))).
        rewrite fixed by lia. unfold replace, contraction_update.
        cbn [sub tr_tm]. now rewrite Nat.eqb_refl.
      * change (solves_equality (P ++ D) (compose_sub f replace) o).
        unfold replace.
        apply (contraction_step_solves (P ++ D) (State f (seq o (length D)))
          o (S o) g B (var (S (S o))) (var (S o)) (var (S (S o)))).
        -- cbn [kappa]. apply fixed. lia.
        -- lia.
        -- exact top.
        -- now left.
        -- change (sub replace (var (S (S o))) = var (S (S o))).
           rewrite <- (fixed (S (S o))) at 1 by lia. apply preserved. lia.
        -- change (sub_ty replace B = B). unfold B.
           apply substitute_fixed_above. intros i inside.
           change (sub replace (var i) = var i).
           rewrite <- (fixed i) at 1 by lia. apply preserved. lia.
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
  cbn zeta. intro fixed.
  pose proof (reflexivity_eq_current_top P H t u f fixed) as top.
  pose proof (fun x inside => reflexivity_top_highest P H t u f x fixed inside) as highest.
  assert (shape : reflexivity_context (with_face H Eq t u) =
    cell Eq (gap_of H) (wk_ty 2 (reflexivity_shape_type H)) (var 1) (var 0) ::
      wk_ty 1 (reflexivity_shape_type H) :: reflexivity_context H).
  { now rewrite reflexivity_context_add_face. }
  rewrite shape in top, highest |- *.
  destruct (remove_top_equality P (reflexivity_context H) (reflexivity_shape_type H)
    (gap_of H) f fixed top (fun x inside _ => highest x inside)) as (next & one & remaining & preserved & _ & solved).
  rewrite reflexivity_shape_type_add_face.
  rewrite length_app. change (length [_; _]) with 2.
  exists next. split; [exact one|]. split.
  - now rewrite <- app_assoc.
  - exact (conj remaining (conj preserved solved)).
Qed.

(* Arguments of the reflexivity term on the shorter template. *)

Local Lemma reflexivity_generic_twice H :
  generic 0 (generic 0 H) = generic 0 H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (generic 0 (Hom (Some (vs 0 (length Xs), var (length Xs))) g []) =
      generic 0 (Hom (Some (Xs,Z)) g [])).
    unfold generic, inputs; cbn [base_of gap_of faces dim length seq combine map Nat.add].
    unfold vs. now rewrite length_map, length_seq.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_generic_add_face at 1.
    now rewrite !reflexivity_generic_add_face, IH, reflexivity_generic_size.
Qed.

Local Lemma reflexivity_generic_context_twice H :
  generic_ctx 0 (generic 0 H) = generic_ctx 0 H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (generic_ctx 0 (Hom (Some (vs 0 (length Xs), var (length Xs))) g []) =
      generic_ctx 0 (Hom (Some (Xs,Z)) g [])).
    unfold generic_ctx, generic_faces, dim, vs; cbn [base_of gap_of faces length seq flat_map].
    now rewrite length_map, length_seq.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_generic_add_face at 1.
    now rewrite !reflexivity_generic_context_add_face, IH, reflexivity_generic_twice.
Qed.

Local Lemma reflexivity_context_size H :
  length (reflexivity_context H) = S (shape_size H).
Proof.
  unfold reflexivity_context, reflexivity_shape_context. cbn [length].
  now rewrite tel_ctx_length, generic_ctx_length.
Qed.

Local Lemma reflexivity_view_of H :
  match faces (view (ty_of H)) with
  | [] => set_gap (gap_of H) (view (ty_of H))
  | _ => view (ty_of H)
  end = H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; reflexivity.
  - set (L := Hom base g fs) in *. change (Hom base g (fs ++ [(k,t,u)])) with (with_face L k t u).
    rewrite reflexivity_type_add_face. cbn [view gap_of] in *.
    destruct (view (ty_of L)) as [base' g' [|f more]]; cbn [base_of faces set_gap] in *;
      inversion IH; subst; reflexivity.
Qed.

Lemma positive_view_ty_of H : 0 < dim H -> view (ty_of H) = H.
Proof.
  intros positive. pose proof (reflexivity_view_of H) as same.
  destruct (faces (view (ty_of H))) as [|f fs] eqn:shape; [|exact same].
  rewrite <- same in positive. unfold dim in positive. cbn [set_gap faces] in positive.
  rewrite shape in positive. cbn [length] in positive. lia.
Qed.

Local Lemma reflexivity_reverse_variables o n :
  rev (map (fun i => var (o + (n - 1 - i))) (seq 0 n)) = map var (seq o n).
Proof.
  revert o. induction n as [|n IH]; intros o; [reflexivity|].

  rewrite seq_S, map_app, rev_app_distr. cbn [map rev app].
  replace (o + (S n - 1 - (0 + n))) with o by lia.
  cbn [seq map]. f_equal. change (rev (map (fun i => var (o + (S n - 1 - i))) (seq 0 n)) = map var (seq (S o) n)).
  rewrite <- IH. f_equal. apply map_ext_in. intros i inside.
  apply in_seq in inside. f_equal. lia.
Qed.

Lemma reflexivity_at_template_variables H o :
  refl_at (gap_of H) (wk_ty (S o) (reflexivity_shape_type H)) (var o) =
  coh (reflexivity_context H) (reflexivity_result H)
    (map var (seq o (length (reflexivity_context H)))).
Proof.
  set (f := fun i => var (S o + (shape_size H - 1 - i))).
  set (G := sub_hom f (generic 0 H)).
  assert (type_shape : wk_ty (S o) (reflexivity_shape_type H) = ty_of G).
  { unfold G, reflexivity_shape_type, lower_ty, wk_ty.
    rewrite ty_of_substitution. rewrite ren_ty_ren with (h := fun i => S o + (shape_size H - 1 - i)) by reflexivity.
    now rewrite ren_ty_as_sub. }
  assert (gap : gap_of G = gap_of H) by (destruct H as [[[Xs Z]|] g fs]; reflexivity).
  unfold refl_at at 1. rewrite type_shape. rewrite <- gap.
  rewrite reflexivity_view_of, reflexivity_template, gap.
  assert (generic_ty : reflexivity_shape_type G = reflexivity_shape_type H).
  { unfold G, reflexivity_shape_type.
    now rewrite shape_size_substitution, generic_substitution, reflexivity_generic_size, reflexivity_generic_twice. }
  unfold reflexivity_context, reflexivity_result at 1.
  change (coh (reflexivity_shape_type G :: reflexivity_shape_context G)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type G)) (var 0) (var 0))
    (var o :: rev (shape_args G)) =
    coh (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0))
    (map var (seq o (length (reflexivity_context H))))).
  rewrite generic_ty, reflexivity_context_size.
  assert (generic_ctx_equal : reflexivity_shape_context G = reflexivity_shape_context H).
  { unfold G, reflexivity_shape_context.
    now rewrite generic_ctx_substitution, reflexivity_generic_context_twice. }
  rewrite generic_ctx_equal. unfold G.
  rewrite shape_args_substitution, reflexivity_generic_args.
  f_equal. cbn [seq map]. f_equal.
  unfold sub_args, vs, f. rewrite map_map.
  change (rev (map (fun i => var (S o + (shape_size H - 1 - i))) (seq 0 (shape_size H))) =
    map var (seq (S o) (shape_size H))).
  apply reflexivity_reverse_variables.
Qed.

(* Coherence by induction on the trailing equality faces. *)

Local Lemma reflexivity_directed_lookup_agree D E xs x z :
  (forall i, In i xs -> D i = E i) -> value_of D xs (var x) z -> value_of E xs (var x) z.
Proof.
  intros same value. inversion value; subst.
  - apply value_ob; [assumption|now rewrite <- same by assumption].
  - eapply value_var; try eassumption; now rewrite <- same by assumption.
Qed.

Inductive reflexivity_shape : hom -> nat -> Prop :=
| reflexivity_shape_object : reflexivity_shape (Hom None 0 []) 0
| reflexivity_shape_directed H :
    all_to (ty_of H) -> gap_of H <= length (inputs H) -> reflexivity_shape H 0
| reflexivity_shape_equality H t u n :
    reflexivity_shape H n -> reflexivity_shape (with_face H Eq t u) (S n).

Local Definition reflexivity_names (P : list ty) H n :=
  seq (length P + 2*n) (length (reflexivity_context H) - 2*n).

Local Definition reflexivity_reduced H n P (f : nat -> tm) st :=
  let C := reflexivity_context H in
  let D := P ++ C in
  steps D (State f (seq (length P) (length C))) st /\
  rest st = reflexivity_names P H n /\
  (forall i, length P + 2*n <= i -> kappa st i = var i) /\
  (forall i, In i (rest st) -> ~ is_eq (now D st i)) /\
  pasting (now D st) (rest st) /\
  exists z, value_of (now D st) (rest st) (kappa st (length P)) z.

Local Lemma reflexivity_zero_names P H :
  reflexivity_names P H 0 = seq (length P) (length (reflexivity_context H)).
Proof. unfold reflexivity_names. now rewrite Nat.mul_0_r, Nat.add_0_r, Nat.sub_0_r. Qed.

Local Lemma reflexivity_reduced_base H P f :
  (forall i, length P <= i -> f i = var i) ->
  let C := reflexivity_context H in let names := seq (length P) (length C) in
  (forall i, In i names -> ~ is_eq (tyat (P ++ C) i)) ->
  pasting (tyat (P ++ C)) names ->
  (exists z, value_of (tyat (P ++ C)) names (var (length P)) z) ->
  reflexivity_reduced H 0 P f (State f names).
Proof.
  intros fixed C names no_equalities pasting_names (z & value).
  unfold reflexivity_reduced; cbn [kappa rest]; rewrite reflexivity_zero_names.
  assert (same : forall i, In i names -> tyat (P ++ C) i = now (P ++ C) (State f names) i).
  { intros i inside. apply in_seq in inside.
    replace i with (length P + (i - length P)) by lia.
    symmetry. exact (reflexivity_now_fixed P C f names _ fixed). }
  split; [constructor|]. split; [reflexivity|].
  split; [intros i inside; apply fixed; lia|].
  split; [intros i inside bad; apply (no_equalities i inside); now rewrite (same i inside)|].
  split.
  - pose proof (pasting_rename_on _ (now (P ++ C) (State f names)) _ (fun i => i) pasting_names) as renamed.
    rewrite map_id in renamed. apply renamed. intros i inside.
    rewrite ren_ty_id. symmetry. now apply same.
  - exists z. rewrite fixed by lia. eapply reflexivity_directed_lookup_agree; eassumption.
Qed.

Local Lemma reflexivity_reduced_directed H P f :
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  (forall i, length P <= i -> f i = var i) ->
  reflexivity_reduced H 0 P f
    (State f (seq (length P) (length (reflexivity_context H)))).
Proof.
  intros directed gap fixed.
  destruct (reflexivity_directed_template H P directed gap) as (pasting & values).
  apply reflexivity_reduced_base; [exact fixed| |exact pasting|exact values].
  intros i inside. exact (reflexivity_directed_lookup_no_eq H P i directed inside).
Qed.

Lemma reflexivity_directed_tail H P f :
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  (forall i, length P <= i -> f i = var i) ->
  let names := seq (length P) (length (reflexivity_context H)) in
  let D := now (P ++ reflexivity_context H) (State f names) in
  (forall i, In i names -> ~ is_eq (D i)) /\
  pasting D names /\ exists z, value_of D names (var (length P)) z.
Proof.
  intros directed gap fixed.
  destruct (reflexivity_reduced_directed H P f directed gap fixed)
    as (_ & _ & _ & no_eq & pasted & value).
  cbn [rest kappa] in no_eq, pasted, value.
  rewrite fixed in value by lia. now repeat split.
Qed.

Local Lemma reflexivity_reduced_object P f :
  (forall i, length P <= i -> f i = var i) ->
  exists st, reflexivity_reduced (Hom None 0 []) 0 P f st.
Proof.
  intros fixed. eexists. apply reflexivity_reduced_base; [exact fixed| | |].
  all: change (seq (length P) (length (reflexivity_context (Hom None 0 [])))) with [length P].
  all: change (reflexivity_context (Hom None 0 [])) with [star].
  - intros i [<-|[]]. rewrite reflexivity_tyat_top. cbn [wk_ty ren_ty tr_ty is_eq]. tauto.
  - exists (Edge (length P)). split; [|reflexivity].
    constructor. rewrite reflexivity_tyat_top. reflexivity.
  - exists [GE (length P)]. apply value_ob; [now left|].
    rewrite reflexivity_tyat_top. reflexivity.
Qed.

Local Lemma reflexivity_result_has_cell H n f st :
  reflexivity_reduced H n [] f st ->
  the_cell (now (reflexivity_context H) st) (rest st)
    (sub_ty (kappa st) (reflexivity_result H)) [].
Proof.
  intros (_ & _ & _ & _ & _ & z & value).
  unfold reflexivity_result. cbn [sub_ty tr_ty tr_tm].
  eapply one_eq; [exact value|exact value|reflexivity].
Qed.

Local Lemma reflexivity_reduced_contract H n st :
  reflexivity_reduced H n [] var st -> ct (reflexivity_context H) st.
Proof.
  intros (steps & _ & _ & no_equalities & pasting & _). now repeat split.
Qed.

Local Lemma reflexivity_solved_top H t u P st :
  solves_equality (P ++ reflexivity_context (with_face H Eq t u)) (kappa st) (length P) ->
  kappa st (length P) =
  coh (reflexivity_context H) (reflexivity_result H)
    (map (kappa st) (seq (S (S (length P))) (length (reflexivity_context H)))).
Proof.
  unfold solves_equality. rewrite reflexivity_eq_tyat_top.
  cbn [sub_ty tr_ty tr_tm]. intros [_ ->].
  match goal with |- _ = ?rhs =>
    change (refl_at (gap_of H) (sub_ty (kappa st)
      (wk_ty (S (S (S (length P)))) (reflexivity_shape_type H)))
      (sub (kappa st) (var (S (S (length P))))) = rhs) end.
  rewrite <- (subst_refl_at (kappa st) (gap_of H)
    (wk_ty (S (S (S (length P)))) (reflexivity_shape_type H)) (var (S (S (length P))))).
  rewrite reflexivity_at_template_variables.
  change (coh (reflexivity_context H) (reflexivity_result H)
    (map (sub (kappa st)) (map var (seq (S (S (length P))) (length (reflexivity_context H))))) =
    coh (reflexivity_context H) (reflexivity_result H)
      (map (kappa st) (seq (S (S (length P))) (length (reflexivity_context H))))).
  now rewrite map_map.
Qed.

Local Lemma reflexivity_argument_at (f : nat -> tm) o l x :
  x < l -> nth x (map f (seq o l)) (var 0) = f (o+x).
Proof.
  intros inside.
  rewrite (@nth_indep tm _ x (var 0) (f 0)) by now rewrite length_map, length_seq.
  now rewrite map_nth, seq_nth by exact inside.
Qed.

Local Definition generator_at D x :=
  match base_of (view (D x)) with
  | None => [GE x]
  | Some (Xs, _) => [GN x (map (fun t => match t with var i => GE i | _ => GE 0 end) Xs)]
  end.

Local Lemma reflexivity_globe_generator D g :
  (forall A P, globular D g A P ->
    all_to A -> forall x, In x (globe_vars P) ->
    base_of (view (D x)) = base_of (view A) /\ all_to (D x)) /\
  (forall A c Ps, globulars D g A c Ps ->
    D c = A -> all_to A -> forall x, In x (globe_vars (Glob c Ps)) ->
    base_of (view (D x)) = base_of (view A) /\ all_to (D x)).
Proof.
  apply (globular_mutual_induction D g
    (fun A P _ => all_to A -> forall x, In x (globe_vars P) ->
      base_of (view (D x)) = base_of (view A) /\ all_to (D x))
    (fun A c Ps _ => D c = A -> all_to A -> forall x, In x (globe_vars (Glob c Ps)) ->
      base_of (view (D x)) = base_of (view A) /\ all_to (D x))).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type directed c [<-|[]]. now rewrite type.
  - intros A x P y Ps _ head type_y _ tail type_x directed c inside.
    change (x = c \/ In c (globe_vars P ++ globe_vars (Glob y Ps))) in inside.
    destruct inside as [<-|inside]; [now rewrite type_x|].
    apply in_app_or in inside as [inside|inside].
    + now apply head.
    + now apply tail.
Qed.

Local Lemma reflexivity_planar_generator D xs T :
  planar D T -> List.incl (tree_vars T) xs ->
  forall x, In x (tree_vars T) -> value_of D xs (var x) (generator_at D x).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intros typed included x inside.
  - inversion typed as [? object|]; subst. destruct inside as [<-|[]].
    unfold generator_at. rewrite object. apply value_ob; [apply included; now left|exact object].
  - inversion typed as [|? ? ? ? object gap globe children]; subst.
    destruct inside as [<-|inside].
    + unfold generator_at. rewrite object. apply value_ob; [apply included; now left|exact object].
    + apply in_app_or in inside as [inside|inside].
      * destruct (Logic.proj1 (reflexivity_globe_generator D g) _ _ globe I x inside) as (base & directed).
        cbn [view base_of] in base. rewrite <- map_map in base.
        unfold generator_at. rewrite base, map_map.
        change (value_of D xs (var x) [GN x (map GE (map root Ts))]).
        apply value_var with (Y := Y); [apply included; right; apply in_or_app; now left| |apply included; now left|exact base|exact directed].
        apply Forall_forall. intros a argument. apply in_map_iff in argument as (T & <- & child).
        apply included. right. apply in_or_app. right. apply in_flat_map.
        exists T. split; [exact child|apply root_declared].
      * apply in_flat_map in inside as (T & child & inside).
        rewrite Forall_forall in IH, children.
        apply (IH T child (children T child)); [|exact inside].
        intros a present. apply included. right. apply in_or_app. right.
        apply in_flat_map. now exists T.
Qed.

Local Lemma reflexivity_pasting_generator D xs x :
  pasting D xs -> In x xs -> value_of D xs (var x) (generator_at D x).
Proof.
  intros (T & typed & names) inside.
  apply (reflexivity_planar_generator D xs T typed).
  - intros y here. exact (Permutation_in y names here).
  - exact (Permutation_in x (Permutation_sym names) inside).
Qed.

Local Lemma reflexivity_reduction H n :
  reflexivity_shape H n ->
  forall P f, (forall i, length P <= i -> f i = var i) ->
  exists st, reflexivity_reduced H n P f st.
Proof.
  induction 1 as [|H directed gap|H t u n _ IH]; intros P f fixed.
  - now apply reflexivity_reduced_object.
  - eexists. exact (reflexivity_reduced_directed H P f directed gap fixed).
  - set (K := with_face H Eq t u).
    set (prefix := P ++ [reflexivity_shape_type K; wk_ty 1 (reflexivity_shape_type H)]).
    destruct (reflexivity_remove_top_eq P H t u f fixed) as (next & first & shape & names & higher & solved).
    fold K prefix in first, shape, names, higher, solved.
    destruct (IH prefix (kappa next) higher) as
      (finish & tail & final_names & final_fixed & no_equalities & pasting & _).
    change (steps (prefix ++ reflexivity_context H)
      (State (kappa next) (seq (length prefix) (length (reflexivity_context H)))) finish) in tail.
    rewrite <- names, <- shape in tail. destruct next as [next_sub next_rest]; cbn [kappa rest] in tail.
    pose proof (equality_solution_survives _ _ _ _ tail solved) as final_solution.
    assert (offset : length prefix = S (S (length P))) by (unfold prefix; rewrite length_app; cbn [length]; lia).
    assert (same_names : reflexivity_names prefix H n = reflexivity_names P K (S n)).
    { unfold reflexivity_names, K. rewrite offset, reflexivity_context_add_face.
      cbn [length]. f_equal; lia. }
    exists finish. unfold reflexivity_reduced; cbn zeta.
    split; [exact (steps_one _ _ _ _ first tail)|].
    split; [now rewrite <- same_names|].
    split; [intros i inside; apply final_fixed; rewrite offset; lia|].
    rewrite shape. split; [exact no_equalities|]. split; [exact pasting|].
    exists [].
    change (value_of (now (prefix ++ reflexivity_context H) finish) (rest finish) (kappa finish (length P)) []).
    rewrite (reflexivity_solved_top H t u P finish final_solution), <- offset.
    destruct (IH [] var (fun _ _ => eq_refl)) as (canonical & reduced).
    pose proof (reflexivity_reduced_contract _ _ _ reduced) as contracted.
    pose proof (reflexivity_result_has_cell _ _ _ _ reduced) as result.
    set (lookup := now (prefix ++ reflexivity_context H) finish).
    set (values := fun x => generator_at lookup (length prefix + x)).
    change (value_of lookup (rest finish)
      (coh (reflexivity_context H) (reflexivity_result H)
        (map (kappa finish) (seq (length prefix) (length (reflexivity_context H)))))
      (flat_map (image values) [])).
    eapply value_coh; [exact contracted|exact result|].
    intros x inside.
    destruct reduced as (_ & survivors & _ & _ & _ & _).
    rewrite survivors in inside. unfold reflexivity_names in inside. cbn [length Nat.add] in inside.
    apply in_seq in inside. rewrite reflexivity_argument_at by lia.
    rewrite final_fixed by lia.
    apply reflexivity_pasting_generator; [exact pasting|].
    rewrite final_names. unfold reflexivity_names. apply in_seq. lia.
Qed.

Theorem reflexivity_shape_coherent H n :
  reflexivity_shape H n -> coherent (reflexivity_context H) (reflexivity_result H).
Proof.
  intros shape. destruct (reflexivity_reduction H n shape [] var (fun _ _ => eq_refl)) as (st & reduced).
  destruct (reflexivity_template_operation_free H) as (context & result).
  split; [discriminate|]. split; [exact context|]. split; [exact result|].
  exists st. split; [exact (reflexivity_reduced_contract H n st reduced)|].
  exists []. exact (reflexivity_result_has_cell H n var st reduced).
Qed.
