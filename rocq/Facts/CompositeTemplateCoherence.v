(* The coherence side condition for the exact composite templates. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import CompositeBoundarySyntax CompositeScope
  CompositeTemplate CompositeTemplateChains CompositeTemplateSC CompositeTemplateValues FiniteSubstitution NamedScope
  ReflexivityDirected ReflexivityTemplate RenamingSyntax.

Local Lemma composite_prefix_free n H i :
  i <= dim H -> shape_size (upto i H) <= n ->
  operation_free_ty (lower_ty n (ty_of (upto i (generic 0 H)))).
Proof.
  intros prefix fits. rewrite composite_generic_upto by exact prefix.
  destruct (reflexivity_shape_free (upto i H)) as [_ free].
  replace n with (shape_size (upto i H) + (n - shape_size (upto i H))) at 1 by lia.
  rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
  now apply free.
Qed.

Local Lemma composite_partner_lower_free n after m H :
  m < dim H -> shape_size (upto m H) <= n ->
  operation_free_ty (lower_ty n (ty_of (composite_partner after m H))).
Proof.
  intros cut fits. unfold composite_partner. rewrite reflexivity_type_add_face.
  unfold src, tgt. rewrite composite_generic_face by exact cut.
  destruct after; cbn [lower_ty ren_ty tr_ty tr_tm fst snd].
  all: apply free_cell;
    [apply (composite_prefix_free n H m); lia | apply free_var | apply free_var].
Qed.

Lemma composite_template_context_free after m H :
  m < dim H -> Forall operation_free_ty (composite_template_context after m H).
Proof.
  intro cut. rewrite composite_template_context_cons.
  pose proof (composite_upto_size H m ltac:(lia)) as size.
  constructor; [apply composite_partner_lower_free; lia|].
  constructor; [apply composite_prefix_free; lia|].
  exact (Logic.proj1 (reflexivity_template_operation_free H)).
Qed.

Local Lemma composite_lower_fold_free n g A fs :
  operation_free_ty (lower_ty n A) ->
  Forall (fun '(_,s,t) => operation_free (lower n s) /\ operation_free (lower n t)) fs ->
  operation_free_ty (lower_ty n (fold_left (fun B '(k,s,t) => cell k g B s t) fs A)).
Proof.
  intros base faces. revert A base.
  induction faces as [|[[k s] t] fs [source target] _ IH]; intros A base.
  - exact base.
  - cbn [fold_left]. apply IH.
    change (operation_free_ty (cell k g (lower_ty n A) (lower n s) (lower n t))).
    now constructor.
Qed.

Local Lemma composite_lower_generic_map_free n H :
  operation_free_ty (lower_ty n (base_ty (base_of (generic 0 H)))).
Proof.
  destruct H as [[[Xs Z]|] g fs]; [|constructor].
  cbn [generic base_of inputs base_ty lower_ty ren_ty tr_ty tr_tm].
  constructor; [|constructor]. unfold vs. rewrite map_map.
  apply Forall_map, Forall_forall. intros i _. constructor.
Qed.

Local Lemma composite_lower_prefix_args_free n H i :
  i <= dim H -> Forall operation_free (map (lower n) (shape_args (upto i (generic 0 H)))).
Proof.
  intro bound. rewrite composite_generic_upto by exact bound.
  rewrite reflexivity_generic_args. unfold vs. rewrite map_map.
  apply Forall_map, Forall_forall. intros c _. constructor.
Qed.

Local Lemma composite_free_symbolic_hom fuel after m H :
  m < dim H ->
  (forall i x, m < i < dim H ->
    operation_free (lower (shape_size H + 3)
      (term (cmp_face (cmp_ fuel) after m i (Cel (upto i (generic 0 H)) (var x))
        (Cel (composite_partner after m H) (var (S (S (shape_size H))))))))) ->
  operation_free_ty (lower_ty (shape_size H + 3) (ty_of (composite_symbolic_hom fuel after m H))).
Proof.
  intros cut above_free. set (R := composite_symbolic_hom fuel after m H).
  unfold ty_of. apply composite_lower_fold_free.
  - apply composite_lower_generic_map_free.
  - apply Forall_forall. intros face present.
    destruct (In_nth _ _ dface present) as (i & inside & <-).
    change (i < dim R) in inside.
    unfold R, composite_symbolic_hom in inside |- *.
    rewrite composite_boundary_dimension, generic_dimension in inside.
    rewrite composite_boundary_nth by (rewrite generic_dimension; exact inside).
    rewrite composite_generic_face by exact inside.
    destruct (i <? m) eqn:before.
    + split; apply free_var.
    + destruct (i =? m) eqn:at_cut.
      * apply Nat.eqb_eq in at_cut. subst i.
        unfold composite_join.
        pose proof (composite_partner_selected after m H cut) as selected.
        destruct after; cbn [hom_of] in *; rewrite selected;
          unfold src, tgt; rewrite composite_generic_face by exact cut;
          split; apply free_var.
      * apply Nat.ltb_ge in before. apply Nat.eqb_neq in at_cut.
        split; apply above_free; lia.
Qed.

Local Lemma composite_lower_application_free n fuel (after : bool) m H F x y e :
  m < dim H -> operation_free_ty (composite_template_result fuel after m H) ->
  Forall operation_free (map (lower n) (shape_args H)) ->
  (if after then tgt F m else src F m) = var e ->
  operation_free (lower n (term (cmp_ (S fuel) after m (Cel H (var x)) (Cel F (var y))))).
Proof.
  intros cut result args endpoint. rewrite composite_template_term, endpoint.
  change (operation_free (coh (composite_template_context after m H)
    (composite_template_result fuel after m H)
    (map (lower n) (rev (shape_args H ++ [var x; var e; var y]))))).
  apply free_coh.
  - now apply composite_template_context_free.
  - exact result.
  - rewrite map_rev, map_app. apply Forall_rev, Forall_app. split.
    + exact args.
    + cbn [map]. repeat constructor.
Qed.

Local Lemma composite_prefix_target H i m :
  m < i -> m < dim H ->
  tgt (upto i (generic 0 H)) m = var (S (shape_size (upto m H))).
Proof.
  intros below cut. unfold tgt, upto. cbn [faces].
  rewrite nth_firstn, (Logic.proj2 (Nat.ltb_lt m i) below).
  now rewrite composite_generic_face by exact cut.
Qed.

Theorem composite_template_result_free fuel after m H :
  m < dim H -> operation_free_ty (composite_template_result fuel after m H).
Proof.
  induction fuel as [|fuel IH] in after, H |- *; intro cut.
  all: unfold composite_template_result; rewrite composite_boundary_cmp; apply composite_free_symbolic_hom;
    [exact cut|intros i x inside].
  - unfold cmp_face. destruct after, (i =? S m); apply free_var.
  - assert (normal : forall flag, operation_free (lower (shape_size H + 3)
      (term (cmp_ (S fuel) flag m (Cel (upto i (generic 0 H)) (var x))
        (Cel (composite_partner flag m H) (var (S (S (shape_size H))))))))).
    { intro flag. eapply composite_lower_application_free.
      - rewrite upto_dimension, generic_dimension. lia.
      - apply IH. rewrite upto_dimension, generic_dimension. lia.
      - apply composite_lower_prefix_args_free. lia.
      - now apply composite_partner_selected. }
    unfold cmp_face. destruct after; [apply normal|].
    destruct (i =? S m) eqn:swap; [|apply normal].
    apply Nat.eqb_eq in swap. subst i.
    change (operation_free (lower (shape_size H + 3)
      (term (cmp_ (S fuel) true m
        (Cel (composite_swapped_child m H) (var (S (S (shape_size H)))))
        (Cel (upto (S m) (generic 0 H)) (var x)))))).
    eapply composite_lower_application_free.
    + rewrite composite_swapped_child_dim by exact cut. lia.
    + apply IH. rewrite composite_swapped_child_dim by exact cut. lia.
    + rewrite composite_swapped_child_shape by exact cut. rewrite map_app, Forall_app. split.
      * unfold vs. rewrite map_map. apply Forall_map, Forall_forall. intros c _. constructor.
      * cbn [map]. repeat constructor.
    + now apply composite_prefix_target.
Qed.

Theorem composite_template_coherent fuel after m H :
  dim H <= fuel -> m < dim H -> all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  coherent (composite_template_context after m H) (composite_template_result fuel after m H).
Proof.
  intros enough cut directed gap.
  split.
  - rewrite composite_result_last_face by assumption. discriminate.
  - split; [now apply composite_template_context_free|].
    split; [now apply composite_template_result_free|].
    exists (State var (composite_names after m H)). split.
    + now apply composite_template_ct.
    + unfold SC.
      change (exists z, the_cell
        (now (composite_template_context after m H) (State var (composite_names after m H)))
        (composite_names after m H) (sub_ty var (composite_template_result fuel after m H)) z).
      rewrite sub_ty_identity by (intro i; reflexivity).
      exists (composite_top_chain m H).
      apply composite_template_the_cell; try assumption. apply composite_now_lookup.
Qed.
