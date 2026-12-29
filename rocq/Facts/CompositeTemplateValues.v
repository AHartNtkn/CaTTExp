(* Values of the lower composite coherences inside a generic [cmp_] diagram. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import
  CompositeScope CompositeTemplate CompositeTemplateChains FiniteSubstitution NamedScope
  NullaryWhiskCoherence ReflexivityTemplate RenamingSyntax.

Definition composite_child (H : hom) := upto (pred (dim H)) (generic 0 H).

Lemma composite_child_dimension H : dim (composite_child H) = pred (dim H).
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

Lemma composite_child_inputs H : length (inputs (composite_child H)) = length (inputs H).
Proof.
  unfold composite_child, inputs. change (base_of (upto (pred (dim H)) (generic 0 H))) with
    (base_of (generic 0 H)).
  destruct H as [[[Xs Z]|] g fs]; [|reflexivity].
  cbn [generic base_of inputs]. unfold vs. now rewrite length_map, length_seq.
Qed.

Lemma composite_child_gap H : gap_of (composite_child H) = gap_of H.
Proof. reflexivity. Qed.

Local Lemma lower_ty_all_to n A : all_to (lower_ty n A) <-> all_to A.
Proof. induction A; cbn [lower_ty ren_ty tr_ty all_to] in *; tauto. Qed.

Lemma composite_child_directed H :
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

Local Lemma lower_reversed_levels n offset :
  map (lower (n + offset)) (rev (vs 0 n)) = vs offset n.
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - unfold vs. now rewrite !length_map, length_rev, !length_map, !length_seq.
  - intros i inside.
    assert (lt : i < n).
    { unfold vs in inside. now rewrite length_map, length_rev, length_map, length_seq in inside. }
    change (nth i (map (lower (n + offset)) (rev (vs 0 n))) (var 0) = nth i (vs offset n) (var 0)).
    rewrite (nth_indep _ (var 0) (lower (n + offset) (var 0))) by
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


Local Lemma composite_apply_var_args fuel after inner_after m H K (D : look) s rho labels :
  all_to (ty_of H) -> m < dim H ->
  (forall c, D c = tyat (composite_template_context after m H) c) ->
  all_to (ty_of K) -> m < dim K -> gap_of K <= length (inputs K) ->
  (forall c, c < composite_output K <-> rho c < composite_output H) ->
  (forall c, In c (composite_names inner_after m K) -> In (rho c) (composite_names after m H)) ->
  map rho (composite_inputs K) = composite_inputs H ->
  (forall c, In c (composite_names inner_after m K) -> nth c s (var 0) = var (rho c)) ->
  Forall (fun c => c < composite_output K) labels ->
  the_cell (now (composite_template_context inner_after m K) (State var (composite_names inner_after m K)))
    (composite_names inner_after m K) (composite_template_result fuel inner_after m K)
    (map (composite_node K) labels) ->
  value_of D (composite_names after m H)
    (coh (composite_template_context inner_after m K) (composite_template_result fuel inner_after m K) s)
    (map (fun c => composite_node H (rho c)) labels).
Proof.
  intros directed cut lookup inner_directed inner_cut inner_gap rank names input_map args top child_cell.
  set (v := fun c => if c <? composite_output K then [composite_node H (rho c)] else [GE (rho c)]).
  assert (values : forall c, In c (composite_names inner_after m K) ->
    value_of D (composite_names after m H) (nth c s (var 0)) (v c)).
  { intros c inside. rewrite args by exact inside. unfold v.
    destruct (c <? composite_output K) eqn:kind.
    - apply Nat.ltb_lt in kind. eapply composite_node_value; try eassumption. now apply rank.
    - apply Nat.ltb_ge in kind. eapply composite_object_value; try eassumption.
      + specialize (rank c). lia.
      + now apply names. }
  assert (image_node : forall c, c < composite_output K ->
    image v (composite_node K c) = [composite_node H (rho c)]).
  { intros c vertex.
    assert (inputs : forall x, In x (composite_inputs K) -> v x = [GE (rho x)]).
    { intros x member. apply composite_input_bounds in member. unfold v.
      rewrite (Logic.proj2 (Nat.ltb_ge x (composite_output K)) ltac:(lia)). reflexivity. }
    unfold composite_node. rewrite <- input_map.
    apply image_map_edges; [exact inputs|].
    unfold v. rewrite (Logic.proj2 (Nat.ltb_lt c (composite_output K)) vertex), input_map. reflexivity. }
  assert (chain : flat_map (image v) (map (composite_node K) labels) =
      map (fun c => composite_node H (rho c)) labels).
  { clear child_cell. induction top as [|c labels vertex rest IH]; [reflexivity|].
    cbn [map flat_map]. now rewrite image_node, IH. }
  rewrite <- chain.
  eapply value_coh with (st := State var (composite_names inner_after m K)).
  - now apply composite_template_ct.
  - change (the_cell (now (composite_template_context inner_after m K) (State var (composite_names inner_after m K)))
      (composite_names inner_after m K) (sub_ty var (composite_template_result fuel inner_after m K))
      (map (composite_node K) labels)).
    rewrite sub_ty_identity by (intro i; reflexivity). exact child_cell.
  - exact values.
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
  set (K := composite_child H). intros child.
  assert (cut : m < dim H) by lia.
  assert (child_cut : m < dim K) by (unfold K; rewrite composite_child_dimension; lia).
  assert (child_gap : gap_of K <= length (inputs K)).
  { unfold K. now rewrite composite_child_inputs, composite_child_gap. }
  assert (child_directed : all_to (ty_of K)) by now apply composite_child_directed.
  set (rho := composite_child_arg last).
  set (labels := if dim K =? S m then [2;0] else [2]).
  assert (top : composite_top_chain m K = map (composite_node K) labels).
  { unfold labels, composite_top_chain. now destruct (dim K =? S m). }
  assert (packet : map (fun c => composite_node H (rho c)) labels = composite_lower_chain after m H last).
  { unfold labels, composite_lower_chain.
    rewrite (Logic.proj2 (Nat.eqb_neq (dim H) (S m)) ltac:(lia)).
    assert (same : (dim K =? S m) = (dim H =? S (S m))).
    { unfold K. rewrite composite_child_dimension. destruct (dim H); [lia|reflexivity]. }
    rewrite same. destruct (dim H =? S (S m)); now destruct last. }
  rewrite top in child. rewrite <- packet, composite_recursive_term by exact cut.
  eapply composite_apply_var_args; try eassumption.
  - intro c. unfold K, rho. apply composite_child_arg_vertex; [lia|change (0 < dim K); lia].
  - intros c inside. apply composite_names_in in inside. apply composite_names_in.
    apply composite_child_arg_bound; lia || assumption.
  - apply composite_child_input_map. lia.
  - intros c inside. apply composite_recursive_lookup. now apply composite_names_in in inside.
  - unfold labels, composite_output. destruct (dim K =? S m).
    + constructor; [lia|constructor; [lia|constructor]].
    + constructor; [lia|constructor].
Qed.

Definition composite_swapped_child m H := composite_partner false m H.

Lemma composite_swapped_child_dim m H :
  m < dim H -> dim (composite_swapped_child m H) = S m.
Proof.
  intro cut. unfold composite_swapped_child, composite_partner.
  rewrite with_face_dimension, upto_dimension, generic_dimension, Nat.min_l; lia.
Qed.

Local Lemma composite_swapped_child_size m H :
  m < dim H -> shape_size (composite_swapped_child m H) = shape_size (upto m H) + 2.
Proof.
  intro cut. unfold composite_swapped_child, composite_partner.
  rewrite reflexivity_generic_size_add_face, composite_generic_upto, reflexivity_generic_size; lia.
Qed.

Local Lemma composite_swapped_child_inputs m H :
  length (inputs (composite_swapped_child m H)) = length (inputs H).
Proof.
  destruct H as [[[Xs Z]|] g fs]; [|reflexivity].
  cbn [composite_swapped_child composite_partner with_face upto generic base_of inputs].
  unfold vs. now rewrite length_map, length_seq.
Qed.

Lemma composite_swapped_child_gap m H : gap_of (composite_swapped_child m H) = gap_of H.
Proof. reflexivity. Qed.

Lemma composite_swapped_child_arity m H :
  gap_of H <= length (inputs H) ->
  gap_of (composite_swapped_child m H) <= length (inputs (composite_swapped_child m H)).
Proof. now rewrite composite_swapped_child_gap, composite_swapped_child_inputs. Qed.

Lemma composite_swapped_child_directed m H :
  all_to (ty_of H) -> m < dim H -> all_to (ty_of (composite_swapped_child m H)).
Proof.
  intros directed cut. unfold composite_swapped_child, composite_partner.
  unfold composite_face_kind. rewrite reflexivity_type_add_face, composite_directed_kind by assumption.
  split; [reflexivity|].
  destruct (composite_carrier_data H m directed ltac:(lia)) as (_ & all_to' & _).
  now apply (lower_ty_all_to (shape_size H + 3)).
Qed.

Lemma composite_swapped_child_shape m H :
  m < dim H ->
  shape_args (composite_swapped_child m H) =
  vs 0 (shape_size (upto m H)) ++ [var (S (shape_size H)); var (shape_size (upto m H))].
Proof.
  intro cut. unfold composite_swapped_child, composite_partner.
  rewrite reflexivity_shape_args_add_face, composite_generic_upto, reflexivity_generic_args by lia.
  unfold src. now rewrite composite_generic_face by exact cut.
Qed.

Local Lemma composite_swapped_selected m H :
  dim H = S (S m) -> tgt (composite_child H) m = var (S (shape_size (upto m H))).
Proof.
  intro deep. unfold tgt, composite_child, upto. cbn [faces].
  rewrite nth_firstn.
  replace (m <? pred (dim H)) with true by (symmetry; apply Nat.ltb_lt; lia).
  now rewrite composite_generic_face by lia.
Qed.

Definition composite_swapped_face fuel m H (last : bool) :=
  let G := generic 0 H in let i := pred (dim H) in
  term (cmp_ fuel true m
    (Cel (composite_swapped_child m H) (var (S (S (shape_size H)))))
    (Cel (composite_child H) (if last then tgt G i else src G i))).

Definition composite_swapped_arg (last : bool) i :=
  match i with
  | 0 => composite_child_label last | 1 => 5 | 2 => 0 | 3 => 6 | 4 => 1
  | S (S (S (S (S i)))) => S (S (S (S (S (S (S i))))))
  end.

Local Definition swapped_args m H last :=
  [var (composite_child_label last); var 5; var 0; var 6; var 1] ++ vs 7 (shape_size (upto m H)).

Local Lemma composite_swapped_term fuel m H last :
  dim H = S (S m) ->
  lower (shape_size H + 3) (composite_swapped_face (S fuel) m H last) =
  coh (composite_template_context true m (composite_swapped_child m H))
    (composite_template_result fuel true m (composite_swapped_child m H)) (swapped_args m H last).
Proof.
  intro deep. unfold composite_swapped_face. rewrite composite_template_term.
  change (lower (shape_size H + 3)
      (coh (composite_template_context true m (composite_swapped_child m H))
       (composite_template_result fuel true m (composite_swapped_child m H))
       (rev (shape_args (composite_swapped_child m H) ++
         [var (S (S (shape_size H))); tgt (composite_child H) m;
          if last then tgt (generic 0 H) (pred (dim H)) else src (generic 0 H) (pred (dim H))]))) =
    coh (composite_template_context true m (composite_swapped_child m H))
      (composite_template_result fuel true m (composite_swapped_child m H)) (swapped_args m H last)).
  rewrite composite_swapped_selected, composite_child_level, composite_swapped_child_shape by (try exact deep; lia).
  rewrite !rev_app_distr. cbn [rev app].
  set (n := shape_size (upto m H)).
  assert (size : n + 4 = shape_size H).
  { unfold n. pose proof (composite_upto_size H m ltac:(lia)). lia. }
  assert (child_size : shape_size (composite_child H) = n + 2).
  { pose proof (composite_child_size H ltac:(lia)). lia. }
  change (coh (composite_template_context true m (composite_swapped_child m H))
      (composite_template_result fuel true m (composite_swapped_child m H))
      (map (lower (shape_size H + 3))
        ([var (if last then S (shape_size (composite_child H)) else shape_size (composite_child H));
          var (S n); var (S (S (shape_size H))); var n; var (S (shape_size H))] ++ rev (vs 0 n))) =
    coh (composite_template_context true m (composite_swapped_child m H))
      (composite_template_result fuel true m (composite_swapped_child m H)) (swapped_args m H last)).
  rewrite map_app. unfold swapped_args. fold n.
  replace (shape_size H + 3) with (n + 7) by lia.
  rewrite lower_reversed_levels.
  assert (face : lower (n + 7)
      (var (if last then S (shape_size (composite_child H)) else shape_size (composite_child H))) =
      var (composite_child_label last)).
  { unfold composite_child_label. destruct last; cbn [lower ren tr_tm]; f_equal; lia. }
  assert (outer_tgt : lower (n + 7) (var (S n)) = var 5) by (cbn [lower ren tr_tm]; f_equal; lia).
  assert (outer_f : lower (n + 7) (var (S (S (shape_size H)))) = var 0) by (cbn [lower ren tr_tm]; f_equal; lia).
  assert (outer_src : lower (n + 7) (var n) = var 6) by (cbn [lower ren tr_tm]; f_equal; lia).
  assert (outer_end : lower (n + 7) (var (S (shape_size H))) = var 1) by (cbn [lower ren tr_tm]; f_equal; lia).
  cbn [map]. now rewrite face, outer_tgt, outer_f, outer_src, outer_end.
Qed.

Local Lemma composite_swapped_arg_lookup m H last c :
  m < dim H -> c < shape_size (composite_swapped_child m H) + 3 ->
  nth c (swapped_args m H last) (var 0) = var (composite_swapped_arg last c).
Proof.
  intros cut inside. rewrite composite_swapped_child_size in inside by exact cut.
  destruct c as [|[|[|[|[|c]]]]]; try reflexivity.
  change (nth c (vs 7 (shape_size (upto m H))) (var 0) = var (7 + c)).
  apply vs_nth. lia.
Qed.

Local Lemma composite_swapped_arg_rank m H last c :
  dim H = S (S m) ->
  (c < composite_output (composite_swapped_child m H) <->
    composite_swapped_arg last c < composite_output H).
Proof.
  intro deep. unfold composite_output. rewrite composite_swapped_child_dim by lia.
  destruct c as [|[|[|[|[|c]]]]], last; cbn [composite_swapped_arg composite_child_label]; lia.
Qed.

Local Lemma composite_swapped_arg_bound m H last c :
  dim H = S (S m) -> c < shape_size (composite_swapped_child m H) + 3 ->
  composite_swapped_arg last c < shape_size H + 3.
Proof.
  intros deep inside. rewrite composite_swapped_child_size in inside by lia.
  pose proof (composite_upto_size H m ltac:(lia)).
  destruct c as [|[|[|[|[|c]]]]], last; cbn [composite_swapped_arg composite_child_label]; lia.
Qed.

Local Lemma composite_swapped_input_map m H last :
  dim H = S (S m) ->
  map (composite_swapped_arg last) (composite_inputs (composite_swapped_child m H)) = composite_inputs H.
Proof.
  intro deep. rewrite map_ext_in with (g := fun x => 2 + x).
  - unfold composite_inputs, composite_output.
    rewrite map_rev, composite_swapped_child_inputs, composite_swapped_child_dim by lia.
    replace (3 + 2 * dim H) with (S (S (3 + 2 * S m))) by lia.
    rewrite <- !seq_shift, !map_map. reflexivity.
  - intros x input. apply composite_input_bounds in input.
    unfold composite_output in input. rewrite composite_swapped_child_dim in input by lia.
    destruct x as [|[|[|[|[|x]]]]]; cbn [composite_swapped_arg]; try lia.
Qed.

Local Lemma composite_reverse_pair_cell D names A G F :
  the_cell D names A [G;F] -> the_cell D names A [F;G].
Proof.
  intros cell. inversion cell as [D' ns ins out z map|D' ns g B s t ins out a b z base source target chain|]; subst.
  - destruct map as ((c & same & _) & _). discriminate.
  - eapply one_cell; try eassumption.
    eapply composite_chain_reorder_top; [apply perm_swap|exact chain].
Qed.

Lemma composite_swapped_value fuel m H last (D : look) :
  all_to (ty_of H) -> gap_of H <= length (inputs H) -> dim H = S (S m) ->
  (forall c, D c = tyat (composite_template_context false m H) c) ->
  let F := composite_swapped_child m H in
  the_cell (now (composite_template_context true m F) (State var (composite_names true m F)))
    (composite_names true m F) (composite_template_result fuel true m F) (composite_top_chain m F) ->
  value_of D (composite_names false m H)
    (lower (shape_size H + 3) (composite_swapped_face (S fuel) m H last))
    (composite_lower_chain false m H last).
Proof.
  intros directed gap deep lookup. cbn zeta. set (F := composite_swapped_child m H).
  intros child. assert (cut : m < dim H) by lia.
  assert (inner_dim : dim F = S m) by now apply composite_swapped_child_dim.
  unfold composite_top_chain in child. rewrite inner_dim, Nat.eqb_refl in child.
  apply composite_reverse_pair_cell in child.
  set (rho := composite_swapped_arg last).
  assert (packet : map (fun c => composite_node H (rho c)) [0;2] = composite_lower_chain false m H last).
  { unfold composite_lower_chain. rewrite deep, Nat.eqb_refl.
    rewrite (Logic.proj2 (Nat.eqb_neq (S (S m)) (S m)) ltac:(lia)).
    unfold rho, composite_swapped_arg, composite_child_label. now destruct last. }
  rewrite <- packet, composite_swapped_term by exact deep.
  eapply composite_apply_var_args; try eassumption.
  - now apply composite_swapped_child_directed.
  - rewrite composite_swapped_child_dim by exact cut. lia.
  - now apply composite_swapped_child_arity.
  - intro c. now apply composite_swapped_arg_rank.
  - intros c inside. apply composite_names_in in inside. apply composite_names_in.
    exact (composite_swapped_arg_bound m H last c deep inside).
  - now apply composite_swapped_input_map.
  - intros c inside. apply composite_swapped_arg_lookup; [exact cut|now apply composite_names_in in inside].
  - unfold composite_output. rewrite composite_swapped_child_dim by exact cut. constructor; [lia|constructor; [lia|constructor]].
Qed.
