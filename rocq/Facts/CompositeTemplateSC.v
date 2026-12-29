(* Recursive side conditions of the generic [cmp_] coherence. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowMoveScope CompositeBoundarySyntax
  CompositeScope CompositeTemplate CompositeTemplateChains FiniteSubstitution NamedScope
  NullaryWhiskCoherence ReflexivityTemplate RenamingSyntax.

Definition composite_child (H : hom) := upto (pred (dim H)) (generic 0 H).

Local Lemma composite_child_dimension H : dim (composite_child H) = pred (dim H).
Proof.
  unfold composite_child. rewrite upto_dimension, generic_dimension. apply Nat.min_l. lia.
Qed.

Local Lemma composite_child_size H :
  0 < dim H -> shape_size (composite_child H) + 2 = shape_size H.
Proof.
  intro positive. unfold composite_child.
  rewrite composite_generic_upto by lia.
  rewrite reflexivity_generic_size.
  pose proof (composite_upto_size H (pred (dim H)) ltac:(lia)). lia.
Qed.

Local Lemma composite_child_inputs H : length (inputs (composite_child H)) = length (inputs H).
Proof.
  unfold composite_child, inputs. change (base_of (upto (pred (dim H)) (generic 0 H))) with
    (base_of (generic 0 H)).
  destruct H as [[[Xs Z]|] g fs]; [|reflexivity].
  cbn [generic base_of inputs]. unfold vs. now rewrite length_map, length_seq.
Qed.

Local Lemma composite_child_gap H : gap_of (composite_child H) = gap_of H.
Proof. reflexivity. Qed.

Local Lemma lower_ty_all_to n A : all_to (lower_ty n A) <-> all_to A.
Proof. induction A; cbn [lower_ty ren_ty tr_ty all_to] in *; tauto. Qed.

Local Lemma composite_child_directed H :
  all_to (ty_of H) -> all_to (ty_of (composite_child H)).
Proof.
  intro directed.
  destruct (composite_carrier_data H (pred (dim H)) directed ltac:(lia)) as (_ & all_to' & _).
  now apply (lower_ty_all_to (shape_size H + 3)).
Qed.

Definition composite_child_label (last : bool) := if last then 3 else 4.
Definition composite_child_arg (last : bool) i :=
  match i with 0 => 0 | 1 => 1 | 2 => composite_child_label last | S (S (S i)) => S (S (S (S (S i)))) end.

Local Lemma composite_child_arg_input H last x :
  In x (composite_inputs (composite_child H)) -> composite_child_arg last x = x + 2.
Proof.
  rewrite composite_input_bounds. unfold composite_output.
  destruct x as [|[|[|x]]]; cbn [composite_child_arg]; lia.
Qed.

Local Lemma composite_child_input_map H last :
  0 < dim H -> map (composite_child_arg last) (composite_inputs (composite_child H)) = composite_inputs H.
Proof.
  intro positive. rewrite map_ext_in with (g := fun x => 2 + x).
  - unfold composite_inputs. rewrite map_rev, composite_child_inputs.
    assert (output : S (composite_output H) = S (S (S (composite_output (composite_child H))))).
    { unfold composite_output. rewrite composite_child_dimension. lia. }
    rewrite output, <- !seq_shift, !map_map. reflexivity.
  - intros x inside. rewrite (composite_child_arg_input H last x inside). lia.
Qed.

Local Lemma composite_child_arg_bound H last x :
  0 < dim H -> x < shape_size (composite_child H) + 3 ->
  composite_child_arg last x < shape_size H + 3.
Proof.
  intros positive inside. pose proof (composite_child_size H positive).
  destruct x as [|[|[|x]]], last; cbn [composite_child_arg composite_child_label]; lia.
Qed.

Local Lemma composite_child_arg_vertex H last x :
  0 < dim H -> 0 < dim (composite_child H) ->
  (x < composite_output (composite_child H) <-> composite_child_arg last x < composite_output H).
Proof.
  intros positive child_positive. unfold composite_output.
  pose proof (composite_child_dimension H).
  destruct x as [|[|[|x]]], last; cbn [composite_child_arg composite_child_label]; lia.
Qed.

Lemma composite_partner_selected (after : bool) m H :
  m < dim H ->
  (if after then tgt (composite_partner after m H) m else src (composite_partner after m H) m) =
  var (S (shape_size H)).
Proof.
  intro cut. unfold composite_partner, tgt, src, with_face, upto. cbn [faces].
  assert (inside : m < dim (generic 0 H)) by now rewrite generic_dimension.
  unfold dim in inside.
  rewrite !app_nth2 by (rewrite length_firstn; lia).
  rewrite length_firstn, Nat.min_l by lia.
  rewrite Nat.sub_diag. now destruct after.
Qed.

Local Lemma composite_child_level H (last : bool) :
  0 < dim H ->
  (if last then tgt (generic 0 H) (pred (dim H)) else src (generic 0 H) (pred (dim H))) =
  var (if last then S (shape_size (composite_child H)) else shape_size (composite_child H)).
Proof.
  intros positive. unfold tgt, src. rewrite composite_generic_face by lia.
  unfold composite_child. rewrite composite_generic_upto, reflexivity_generic_size by lia.
  now destruct last.
Qed.

Local Lemma composite_child_shape_args H :
  shape_args (composite_child H) = vs 0 (shape_size (composite_child H)).
Proof.
  unfold composite_child. rewrite composite_generic_upto by lia.
  now rewrite reflexivity_generic_args, reflexivity_generic_size.
Qed.

Local Lemma vs_nth o n i : i < n -> nth i (vs o n) (var 0) = var (o + i).
Proof.
  intro inside. unfold vs. now rewrite map_nth, seq_nth by exact inside.
Qed.

Local Lemma lower_reversed_levels n :
  map (lower (n + 5)) (rev (vs 0 n)) = vs 5 n.
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - unfold vs. now rewrite !length_map, length_rev, !length_map, !length_seq.
  - intros i inside.
    assert (lt : i < n).
    { unfold vs in inside. now rewrite length_map, length_rev, length_map, length_seq in inside. }
    change (nth i (map (lower (n + 5)) (rev (vs 0 n))) (var 0) = nth i (vs 5 n) (var 0)).
    rewrite (nth_indep _ (var 0) (lower (n + 5) (var 0))) by
      (unfold vs; now rewrite length_map, length_rev, length_map, length_seq).
    rewrite map_nth, rev_nth by (unfold vs; now rewrite length_map, length_seq).
    rewrite vs_nth, vs_nth by (try unfold vs; try rewrite length_map, length_seq; lia).
    unfold vs at 1. rewrite length_map, length_seq.
    cbn [lower ren tr_tm]. f_equal. lia.
Qed.

Definition composite_recursive_face fuel after m H (last : bool) :=
  let G := generic 0 H in let i := pred (dim H) in
  term (cmp_ fuel after m
    (Cel (composite_child H) (if last then tgt G i else src G i))
    (Cel (composite_partner after m H) (var (S (S (shape_size H)))))).

Local Definition recursive_args H last :=
  [var 0; var 1; var (composite_child_label last)] ++ vs 5 (shape_size (composite_child H)).

Local Lemma composite_recursive_term fuel after m H last :
  m < dim H ->
  lower (shape_size H + 3) (composite_recursive_face (S fuel) after m H last) =
  coh (composite_template_context after m (composite_child H))
    (composite_template_result fuel after m (composite_child H)) (recursive_args H last).
Proof.
  intro cut. unfold composite_recursive_face. rewrite composite_template_term.
  rewrite composite_partner_selected, composite_child_level, composite_child_shape_args by lia.
  rewrite rev_app_distr. cbn [rev app].
  change (coh (composite_template_context after m (composite_child H))
    (composite_template_result fuel after m (composite_child H))
    (map (lower (shape_size H + 3))
      ([var (S (S (shape_size H))); var (S (shape_size H));
        var (if last then S (shape_size (composite_child H)) else shape_size (composite_child H))] ++
       rev (vs 0 (shape_size (composite_child H))))) =
    coh (composite_template_context after m (composite_child H))
      (composite_template_result fuel after m (composite_child H)) (recursive_args H last)).
  rewrite map_app. unfold recursive_args.
  pose proof (composite_child_size H ltac:(lia)) as size.
  replace (shape_size H + 3) with (shape_size (composite_child H) + 5) by lia.
  rewrite lower_reversed_levels.
  assert (partner : lower (shape_size (composite_child H) + 5) (var (S (S (shape_size H)))) = var 0).
  { cbn [lower ren tr_tm]. f_equal. lia. }
  assert (new_end : lower (shape_size (composite_child H) + 5) (var (S (shape_size H))) = var 1).
  { cbn [lower ren tr_tm]. f_equal. lia. }
  assert (face : lower (shape_size (composite_child H) + 5)
      (var (if last then S (shape_size (composite_child H)) else shape_size (composite_child H))) =
      var (composite_child_label last)).
  { unfold composite_child_label. destruct last; cbn [lower ren tr_tm]; f_equal; lia. }
  cbn [map]. now rewrite partner, new_end, face.
Qed.

Local Lemma composite_recursive_lookup H last c :
  c < shape_size (composite_child H) + 3 ->
  nth c (recursive_args H last) (var 0) = var (composite_child_arg last c).
Proof.
  intros inside. destruct c as [|[|[|c]]]; [reflexivity|reflexivity|reflexivity|].
  change (nth c (vs 5 (shape_size (composite_child H))) (var 0) = var (5 + c)).
  apply vs_nth. lia.
Qed.

Lemma composite_recursive_value fuel after m H last (D : look) :
  all_to (ty_of H) -> gap_of H <= length (inputs H) -> S m < dim H ->
  (forall c, D c = tyat (composite_template_context after m H) c) ->
  let K := composite_child H in
  the_cell (now (composite_template_context after m K) (State var (composite_names after m K)))
    (composite_names after m K) (composite_template_result fuel after m K) (composite_top_chain m K) ->
  value_of D (composite_names after m H)
    (lower (shape_size H + 3) (composite_recursive_face (S fuel) after m H last))
    (composite_lower_chain after m H last).
Proof.
  intros directed gap higher lookup. cbn zeta.
  set (K := composite_child H).
  intros child_cell.
  assert (cut : m < dim H) by lia.
  assert (child_cut : m < dim K) by (unfold K; rewrite composite_child_dimension; lia).
  assert (child_gap : gap_of K <= length (inputs K)).
  { unfold K. now rewrite composite_child_inputs, composite_child_gap. }
  assert (child_directed : all_to (ty_of K)) by now apply composite_child_directed.
  set (rho := composite_child_arg last).
  set (v := fun c => if c <? composite_output K then [composite_node H (rho c)] else [GE (rho c)]).
  assert (values : forall c, In c (composite_names after m K) ->
    value_of D (composite_names after m H) (nth c (recursive_args H last) (var 0)) (v c)).
  { intros c inside. apply composite_names_in in inside.
    rewrite composite_recursive_lookup by exact inside. unfold v.
    destruct (c <? composite_output K) eqn:kind.
    - apply Nat.ltb_lt in kind. eapply composite_node_value; try eassumption.
      unfold K, rho in *. apply (composite_child_arg_vertex H last c); lia.
    - apply Nat.ltb_ge in kind. eapply composite_object_value; try eassumption.
      + unfold K, rho in *. pose proof (composite_child_arg_vertex H last c ltac:(lia) ltac:(lia)) as typed.
        lia.
      + apply composite_names_in. unfold rho. apply composite_child_arg_bound; (assumption || lia). }
  assert (image_node : forall c, c < composite_output K ->
    image v (composite_node K c) = [composite_node H (rho c)]).
  { intros c vertex.
    assert (inputs : forall x, In x (composite_inputs K) -> v x = [GE (rho x)]).
    { intros x member. apply composite_input_bounds in member. unfold v.
      rewrite (Logic.proj2 (Nat.ltb_ge x (composite_output K)) ltac:(lia)). reflexivity. }
    assert (input_map : map rho (composite_inputs K) = composite_inputs H).
    { unfold rho, K. apply composite_child_input_map. lia. }
    unfold composite_node. rewrite <- input_map.
    apply image_map_edges; [exact inputs|].
    unfold v. rewrite (Logic.proj2 (Nat.ltb_lt c (composite_output K)) vertex), input_map. reflexivity. }
  assert (chain : flat_map (image v) (composite_top_chain m K) = composite_lower_chain after m H last).
  { assert (i0 : 0 < composite_output K) by (unfold composite_output; lia).
    assert (i2 : 2 < composite_output K) by (unfold composite_output; lia).
    unfold composite_top_chain, composite_lower_chain.
    rewrite (Logic.proj2 (Nat.eqb_neq (dim H) (S m)) ltac:(lia)).
    assert (same : (dim K =? S m) = (dim H =? S (S m))).
    { unfold K. rewrite composite_child_dimension. destruct (dim H); [lia|reflexivity]. }
    rewrite same. destruct (dim H =? S (S m)); cbn [flat_map].
    all: rewrite image_node by assumption.
    1: rewrite image_node by assumption.
    all: unfold rho, composite_child_arg, composite_child_label; now destruct last. }
  rewrite composite_recursive_term by exact cut. rewrite <- chain.
  eapply value_coh with (st := State var (composite_names after m K)).
  - now apply composite_template_ct.
  - change (the_cell (now (composite_template_context after m K) (State var (composite_names after m K)))
      (composite_names after m K) (sub_ty var (composite_template_result fuel after m K)) (composite_top_chain m K)).
    rewrite sub_ty_identity by (intro i; reflexivity). exact child_cell.
  - exact values.
Qed.

Definition composite_symbolic_hom fuel after m H :=
  composite_boundary fuel after m (generic 0 H)
    (Cel (composite_partner after m H) (var (S (S (shape_size H))))).

Definition composite_shallow_face (after : bool) m H (last : bool) :=
  let G := generic 0 H in let e := var (S (shape_size H)) in
  if after then (if last then e else src G m) else (if last then tgt G m else e).

Definition composite_symbolic_face fuel after m H last :=
  if pred (dim H) =? m then composite_shallow_face after m H last
  else composite_recursive_face fuel after m H last.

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
    - unfold composite_recursive_face, composite_child. fold i. unfold src, tgt.
      now rewrite composite_generic_face by lia. }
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
  induction fuel as [|fuel IH] in H, D |- *; intros enough cut directed gap lookup; [lia|].
  rewrite composite_result_last_face by assumption.
  destruct (composite_result_domain_data (S fuel) after m H directed) as [base level].
  assert (values : forall last, value_of D (composite_names after m H)
    (lower (shape_size H + 3) (composite_symbolic_face (S fuel) after m H last))
    (composite_lower_chain after m H last)).
  { intro last. unfold composite_symbolic_face.
    destruct (pred (dim H) =? m) eqn:same.
    - apply Nat.eqb_eq in same. apply composite_shallow_value; assumption || lia.
    - apply Nat.eqb_neq in same. apply composite_recursive_value; try assumption; [lia|].
      cbn zeta. apply IH.
      + rewrite composite_child_dimension. lia.
      + rewrite composite_child_dimension. lia.
      + now apply composite_child_directed.
      + now rewrite composite_child_gap, composite_child_inputs.
      + apply composite_now_lookup. }
  eapply one_cell; [exact base|apply values|apply values|].
  rewrite level. replace (S (pred (dim H))) with (dim H) by lia.
  now apply composite_template_exactly_one_ext.
Qed.
