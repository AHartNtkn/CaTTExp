(* The coherence side condition for the exact composite templates. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import CompositeBoundarySyntax CompositeScope
  CompositeTemplate CompositeTemplateChains CompositeTemplateSC FiniteSubstitution NamedScope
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
      (term (cmp_ fuel after m (Cel (upto i (generic 0 H)) (var x))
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

Theorem composite_template_result_free fuel after m H :
  m < dim H -> operation_free_ty (composite_template_result fuel after m H).
Proof.
  induction fuel as [|fuel IH] in H |- *; intro cut.
  all: unfold composite_template_result; rewrite composite_boundary_cmp; apply composite_free_symbolic_hom;
    [exact cut|intros i x inside].
  - apply free_var.
  - rewrite composite_template_term, composite_partner_selected by exact cut.
    change (operation_free (coh (composite_template_context after m (upto i (generic 0 H)))
      (composite_template_result fuel after m (upto i (generic 0 H)))
      (map (lower (shape_size H + 3)) (rev (shape_args (upto i (generic 0 H)) ++
        [var x; var (S (shape_size H)); var (S (S (shape_size H)))]))))).
    apply free_coh.
    + apply composite_template_context_free. rewrite upto_dimension, generic_dimension. lia.
    + apply IH. rewrite upto_dimension, generic_dimension. lia.
    + rewrite map_rev, map_app. apply Forall_rev, Forall_app. split.
      * apply composite_lower_prefix_args_free. lia.
      * cbn [map]. repeat constructor.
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
