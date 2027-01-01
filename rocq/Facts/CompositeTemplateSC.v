(* Recursive side conditions of the generic [cmp_] coherence. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import NamedScope ArrowMoveScope CompositeBoundarySyntax CompositeScope CompositeTemplate
  CompositeTemplateChains CompositeTemplateValues FiniteSubstitution ReflexivityTemplate RenamingSyntax.

Definition composite_symbolic_hom fuel after m H :=
  composite_boundary fuel after m (generic 0 H)
    (Cel (composite_partner after m H) (var (S (S (shape_size H))))).

Definition composite_shallow_face (after : bool) m H (last : bool) :=
  let G := generic 0 H in let e := var (S (shape_size H)) in
  if after then (if last then e else src G m) else (if last then tgt G m else e).

Definition composite_symbolic_face fuel (after : bool) m H last :=
  if pred (dim H) =? m then composite_shallow_face after m H last
  else if after then composite_recursive_face fuel true m H last
  else if pred (dim H) =? S m then composite_swapped_face fuel m H last
  else composite_recursive_face fuel false m H last.

Definition composite_result_domain fuel after m H :=
  lower_ty (shape_size H + 3)
    (ty_of (upto (pred (dim H)) (composite_symbolic_hom fuel after m H))).

Lemma composite_result_last_face fuel after m H :
  all_to (ty_of H) -> m < dim H ->
  composite_template_result fuel after m H =
  cell To (gap_of H) (composite_result_domain fuel after m H)
    (lower (shape_size H + 3) (composite_symbolic_face fuel after m H false))
    (lower (shape_size H + 3) (composite_symbolic_face fuel after m H true)).
Proof.
  intros directed cut. unfold composite_template_result. rewrite composite_boundary_cmp.
  fold (composite_symbolic_hom fuel after m H).
  set (W := composite_symbolic_hom fuel after m H).
  set (i := pred (dim H)).
  assert (width : dim W = dim H).
  { unfold W, composite_symbolic_hom. now rewrite composite_boundary_dimension, generic_dimension. }
  assert (inside : i < dim W) by (unfold i; lia).
  assert (step : W = with_face (upto i W) (composite_face_kind W i) (src W i) (tgt W i)).
  { rewrite <- composite_upto_step by exact inside.
    replace (S i) with (dim W) by (unfold i; lia). symmetry. apply composite_upto_all. }
  assert (face :
    nth i (faces W) dface =
    (To, composite_symbolic_face fuel after m H false, composite_symbolic_face fuel after m H true)).
  { unfold W, composite_symbolic_hom. rewrite composite_boundary_nth by (rewrite generic_dimension; lia).
    rewrite composite_generic_face by lia.
    assert (compared : (i <? m) = false) by (apply Nat.ltb_ge; unfold i; lia).
    rewrite compared, (composite_directed_kind H i directed ltac:(lia)).
    unfold composite_symbolic_face. fold i.
    destruct (i =? m) eqn:ends.
    - apply Nat.eqb_eq in ends. subst m. unfold composite_join, composite_face_kind.
      rewrite composite_generic_face by lia.
      rewrite (composite_directed_kind H i directed ltac:(lia)).
      pose proof (composite_partner_selected after i H ltac:(lia)) as endpoint.
      unfold composite_shallow_face. destruct after; cbn [hom_of] in *; now rewrite endpoint.
    - unfold composite_recursive_face, composite_swapped_face, composite_swapped_child, composite_child.
      fold i. unfold src, tgt. rewrite composite_generic_face by lia.
      unfold cmp_face. now destruct after, (i =? S m). }
  rewrite step at 1. rewrite reflexivity_type_add_face.
  unfold composite_face_kind, src, tgt at 1. rewrite face. reflexivity.
Qed.

Local Lemma lowered_hom_levels n A : levels (lower_ty n (ty_of A)) = dim A.
Proof.
  destruct A as [base g fs]. induction fs as [|[[k s] t] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; reflexivity.
  - change (levels (lower_ty n (ty_of (with_face (Hom base g fs) k s t))) =
      dim (with_face (Hom base g fs) k s t)).
    rewrite reflexivity_type_add_face, with_face_dimension.
    change (S (levels (lower_ty n (ty_of (Hom base g fs)))) = S (dim (Hom base g fs))).
    now rewrite IH.
Qed.

Local Lemma composite_result_domain_data fuel after m H :
  all_to (ty_of H) ->
  base_of (view (composite_result_domain fuel after m H)) =
    Some (map var (composite_inputs H), var (composite_output H)) /\
  levels (composite_result_domain fuel after m H) = pred (dim H).
Proof.
  intro directed. unfold composite_result_domain. split.
  - assert (same : base_of (view (lower_ty (shape_size H + 3)
          (ty_of (upto (pred (dim H)) (composite_symbolic_hom fuel after m H))))) =
        base_of (view (composite_carrier H 0))).
    { unfold composite_carrier, lower_ty. rewrite !view_ren_base, !view_ty_of_base. reflexivity. }
    rewrite same, composite_carrier_base_type by exact directed. reflexivity.
  - rewrite lowered_hom_levels, upto_dimension. unfold composite_symbolic_hom.
    rewrite composite_boundary_dimension, generic_dimension. apply Nat.min_l. lia.
Qed.

Local Lemma composite_shallow_value after m H last (D : look) :
  all_to (ty_of H) -> dim H = S m ->
  (forall c, D c = tyat (composite_template_context after m H) c) ->
  value_of D (composite_names after m H)
    (lower (shape_size H + 3) (composite_shallow_face after m H last))
    (composite_lower_chain after m H last).
Proof.
  intros directed same lookup. assert (cut : m < dim H) by lia.
  unfold composite_lower_chain. rewrite same, Nat.eqb_refl.
  assert (source : lower (shape_size H + 3) (src (generic 0 H) m) = var 4).
  { unfold src. rewrite composite_generic_face by exact cut. cbn [fst snd lower ren tr_tm].
    destruct (composite_old_top_indices H m cut) as [s _].
    unfold composite_src_index in s. f_equal. lia. }
  assert (target : lower (shape_size H + 3) (tgt (generic 0 H) m) = var 3).
  { unfold tgt. rewrite composite_generic_face by exact cut. cbn [snd lower ren tr_tm].
    destruct (composite_old_top_indices H m cut) as [_ t].
    unfold composite_tgt_index in t. f_equal. lia. }
  assert (fresh : lower (shape_size H + 3) (var (S (shape_size H))) = var 1).
  { cbn [lower ren tr_tm]. f_equal. lia. }
  assert (inside : 4 < composite_output H) by (unfold composite_output; lia).
  unfold composite_shallow_face. destruct after, last; rewrite ?fresh, ?source, ?target;
    eapply composite_node_value; try eassumption; lia.
Qed.

Lemma composite_now_lookup after m H c :
  now (composite_template_context after m H) (State var (composite_names after m H)) c =
    tyat (composite_template_context after m H) c.
Proof. apply sub_ty_identity. intro i. reflexivity. Qed.

Theorem composite_template_the_cell fuel after m H (D : look) :
  dim H <= fuel -> m < dim H -> all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  (forall c, D c = tyat (composite_template_context after m H) c) ->
  the_cell D (composite_names after m H) (composite_template_result fuel after m H)
    (composite_top_chain m H).
Proof.
  induction fuel as [|fuel IH] in after, H, D |- *; intros enough cut directed gap lookup; [lia|].
  rewrite composite_result_last_face by assumption.
  destruct (composite_result_domain_data (S fuel) after m H directed) as [base level].
  assert (values : forall last, value_of D (composite_names after m H)
    (lower (shape_size H + 3) (composite_symbolic_face (S fuel) after m H last))
    (composite_lower_chain after m H last)).
  { intro last. unfold composite_symbolic_face.
    destruct (pred (dim H) =? m) eqn:same.
    - apply Nat.eqb_eq in same. apply composite_shallow_value; assumption || lia.
    - apply Nat.eqb_neq in same.
      assert (higher : S m < dim H) by lia.
      assert (ordinary : forall flag E,
        (forall c, E c = tyat (composite_template_context flag m H) c) ->
        value_of E (composite_names flag m H)
          (lower (shape_size H + 3) (composite_recursive_face (S fuel) flag m H last))
          (composite_lower_chain flag m H last)).
      { intros flag E ext. apply composite_recursive_value; try assumption.
        cbn zeta. apply IH.
        - rewrite composite_child_dimension. lia.
        - rewrite composite_child_dimension. lia.
        - now apply composite_child_directed.
        - now rewrite composite_child_gap, composite_child_inputs.
        - apply composite_now_lookup. }
      destruct after; [now apply ordinary|].
      destruct (pred (dim H) =? S m) eqn:swap; [|now apply ordinary].
      apply Nat.eqb_eq in swap. assert (deep : dim H = S (S m)) by lia.
      apply composite_swapped_value; try assumption.
      cbn zeta. apply IH.
      + rewrite composite_swapped_child_dim by exact cut. lia.
      + rewrite composite_swapped_child_dim by exact cut. lia.
      + now apply composite_swapped_child_directed.
      + now apply composite_swapped_child_arity.
      + apply composite_now_lookup. }
  eapply one_cell; [exact base|apply values|apply values|].
  rewrite level. replace (S (pred (dim H))) with (dim H) by lia.
  now apply composite_template_exactly_one_ext.
Qed.
