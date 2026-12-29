(* Chains at the one vertex of a generic [cmp_] diagram. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import BoundaryFaces CompositeScope CompositeTemplate
  ContractionReflexivityTyping GeneratorChecks NamedScope NullaryWhiskCoherence
  ReflexivityDeclarations ReflexivityTemplate.

Definition composite_names after m H := seq 0 (length (composite_template_context after m H)).
Definition composite_output H := 3 + 2 * dim H.
Definition composite_inputs H := rev (seq (S (composite_output H)) (length (inputs H))).
Definition composite_node H c := GN c (map GE (composite_inputs H)).

Lemma composite_names_in after m H c :
  In c (composite_names after m H) <-> c < shape_size H + 3.
Proof. unfold composite_names. rewrite in_seq, composite_template_context_length. lia. Qed.

Lemma composite_inputs_length H : length (composite_inputs H) = length (inputs H).
Proof. unfold composite_inputs. now rewrite length_rev, length_seq. Qed.

Lemma composite_input_bounds H c :
  In c (composite_inputs H) <-> composite_output H < c <= composite_output H + length (inputs H).
Proof. unfold composite_inputs. rewrite <- in_rev, in_seq. lia. Qed.

Lemma composite_directed_base H :
  all_to (ty_of H) -> exists Xs Z, base_of H = Some (Xs,Z).
Proof.
  destruct H as [b g fs]. induction fs as [|[[k s] t] fs IH] using rev_ind.
  - destruct b as [[Xs Z]|]; [now exists Xs, Z|contradiction].
  - change (all_to (ty_of (with_face (Hom b g fs) k s t)) ->
      exists Xs Z, b = Some (Xs,Z)).
    rewrite ReflexivityTemplate.reflexivity_type_add_face. intros [_ directed]. exact (IH directed).
Qed.

Lemma composite_width H :
  all_to (ty_of H) -> shape_size H + 3 = S (composite_output H + length (inputs H)).
Proof.
  intro directed. destruct (composite_directed_base H directed) as (Xs & Z & base).
  unfold shape_size, inputs, composite_output. rewrite base. lia.
Qed.

Local Lemma edge_degree_zero D Xs : sum (degree D) (map GE Xs) = 0.
Proof. rewrite (sum_map_edges (degree D) 0) by reflexivity. lia. Qed.

Local Lemma one_vertex_degree D Xs c :
  degree D (GN c (map GE Xs)) = levels (D c).
Proof.
  change (levels (D c) + sum (degree D) (map GE Xs) = levels (D c)).
  rewrite edge_degree_zero. lia.
Qed.

Local Lemma one_vertex_stands D Xs c g :
  g <= length Xs ->
  (0 < levels (D c) -> gap_of (view (D c)) = g) ->
  stands D g 0 (GN c (map GE Xs)).
Proof.
  intros bound gap. cbn [stands]. split.
  - destruct (levels (D c)) as [|d] eqn:dimension; [now left|right].
    rewrite gap by lia. rewrite firstn_map.
    rewrite (sum_map_edges leaves 1) by reflexivity.
    rewrite length_firstn, Nat.mul_1_r, Nat.min_l by exact bound. reflexivity.
  - lazymatch goal with |- ?walk 0 _ => set (go := walk) end.
    assert (edges : forall Xs offset, go offset (map GE Xs)).
    { intro roots. induction roots as [|i roots IH]; intros offset; [exact I|].
      change (True /\ go (offset+1) (map GE roots)). auto. }
    apply edges.
Qed.

Lemma one_vertex_boundary D Xs c k g A s t :
  D c = cell k g A (var s) (var t) ->
  boundary D (GN c (map GE Xs)) = [(false, GN t (map GE Xs)); (true, GN s (map GE Xs))].
Proof.
  intro lookup. rewrite boundary_with_empty_children.
  - rewrite lookup. cbn [view faces gap_of]. rewrite rev_app_distr.
    cbn [rev app]. rewrite firstn_map, edge_degree_zero. reflexivity.
  - apply Forall_map, Forall_forall. reflexivity.
Qed.

Local Lemma one_vertex_parts D Xs c k g A s t :
  D c = cell k g A (var s) (var t) ->
  part D false [GN c (map GE Xs)] = [GN t (map GE Xs)] /\
  part D true [GN c (map GE Xs)] = [GN s (map GE Xs)].
Proof.
  intro lookup. unfold part. cbn [flat_map].
  rewrite (one_vertex_boundary D Xs c k g A s t lookup). now split.
Qed.

Local Lemma one_vertex_only D names Xs Y :
  (forall c ins out, base_of (view (D c)) = Some (map var ins, var out) -> ins = Xs /\ out = Y) ->
  ~ In Y Xs ->
  forall G, piece D names G Xs Y -> 0 < degree D G ->
  exists c, G = GN c (map GE Xs) /\ In c names /\ degree D G = levels (D c).
Proof.
  intros vertex distinct G typed positive.
  inversion typed as [x included object|c ins out Gs leaves included output based directed forest]; subst.
  - cbn [degree] in positive. lia.
  - destruct (vertex _ _ _ based) as [-> _].
    assert (edges : Gs = map GE Xs).
    { assert (no_vertex : forall r, In r Xs -> forall j roots,
        base_of (view (D j)) <> Some (map var roots, var r)).
      { intros r input j roots unexpected.
        destruct (vertex _ _ _ unexpected) as [_ ->]. contradiction. }
      exact (Logic.proj1 (edge_forest_only _ _ _ _ _ no_vertex forest)). }
    subst Gs. exists c. now rewrite one_vertex_degree.
Qed.

Local Lemma one_vertex_exists D names Xs Y g c :
  Forall (fun X => In X names /\ D X = star) Xs -> In Y names -> In c names ->
  base_of (view (D c)) = Some (map var Xs, var Y) -> all_to (D c) ->
  g <= length Xs ->
  (0 < levels (D c) -> gap_of (view (D c)) = g) ->
  piece D names (GN c (map GE Xs)) Xs Y /\
  degree D (GN c (map GE Xs)) = levels (D c) /\
  stands D g 0 (GN c (map GE Xs)).
Proof.
  intros ins out declared base directed bound gap. split.
  - eapply piece_vertex; [exact declared|exact out|exact base|exact directed|].
    now apply edge_forest_exists.
  - split; [apply one_vertex_degree|now apply one_vertex_stands].
Qed.

Local Abbreviation count := (count_occ gcell_eq_dec).

Local Lemma part_count_pair D b F G z x :
  F <> G -> Forall (fun H => H = F \/ H = G) z ->
  count (part D b z) x =
  count z F * count (part D b [F]) x + count z G * count (part D b [G]) x.
Proof.
  intros distinct. induction 1 as [|H z [-> | ->] _ IH]; [reflexivity| |].
  all: rewrite part_cons, count_occ_app, IH.
  - rewrite (@count_occ_cons_eq _ _ _ F F), (@count_occ_cons_neq _ _ _ F G) by congruence. lia.
  - rewrite (@count_occ_cons_eq _ _ _ G G), (@count_occ_cons_neq _ _ _ G F) by congruence. lia.
Qed.

Local Lemma two_segment_unique D names g Xs Y d F G a b c :
  Forall (fun X => In X names) Xs -> In Y names ->
  (piece D names F Xs Y /\ degree D F = d /\ stands D g 0 F) ->
  (piece D names G Xs Y /\ degree D G = d /\ stands D g 0 G) ->
  (forall H, piece D names H Xs Y -> degree D H = d -> H = F \/ H = G) ->
  F <> G -> a <> b -> a <> c -> b <> c ->
  part D true [F] = [a] -> part D false [F] = [b] ->
  part D true [G] = [b] -> part D false [G] = [c] ->
  exactly_one (is_cell D names g Xs Y d [a] [c]) [F;G].
Proof.
  intros ins out first second only distinct ab ac bc fn fp gn gp.
  split.
  - split; [exact ins|]. split; [exact out|]. split.
    + now repeat (first [assumption | constructor]).
    + rewrite (part_cons D false F [G]), (part_cons D true F [G]), fn, fp, gn, gp.
      eapply Permutation_trans with (l' := [b;a;c]); [apply perm_skip, perm_swap|apply perm_swap].
  - intros z [_ [_ [valid balance]]].
    assert (generators : Forall (fun H => H = F \/ H = G) z).
    { eapply Forall_impl; [|exact valid]. intros H [piece [degree _]]. now apply only. }
    assert (left_count : count z F = 1).
    { pose proof (Logic.proj1 (Permutation_count_occ gcell_eq_dec _ _) balance a) as same.
      rewrite !count_occ_app, !(part_count_pair D _ F G z a distinct generators), fn, fp, gn, gp in same.
      rewrite !count_occ_cons_neq, !count_occ_cons_eq in same by congruence. cbn [count_occ] in same. lia. }
    assert (right_count : count z G = 1).
    { pose proof (Logic.proj1 (Permutation_count_occ gcell_eq_dec _ _) balance c) as same.
      rewrite !count_occ_app, !(part_count_pair D _ F G z c distinct generators), fn, fp, gn, gp in same.
      rewrite !count_occ_cons_neq, !count_occ_cons_eq in same by congruence. cbn [count_occ] in same. lia. }
    apply (Permutation_count_occ gcell_eq_dec). intros x.
    destruct (gcell_eq_dec x F) as [-> | not_F]; [now rewrite left_count, count_occ_cons_eq, count_occ_cons_neq by congruence|].
    destruct (gcell_eq_dec x G) as [-> | not_G]; [now rewrite right_count, count_occ_cons_neq, count_occ_cons_eq by congruence|].
    rewrite !count_occ_cons_neq by congruence. change (0 = count z x). symmetry. apply count_occ_not_In.
    intro member. rewrite Forall_forall in generators.
    now destruct (generators x member).
Qed.

Lemma composite_chain_common D names g Xs Y d a b common z :
  exactly_one (is_cell D names g Xs Y d a b) z ->
  exactly_one (is_cell D names g Xs Y d (a ++ common) (b ++ common)) z.
Proof.
  intros [[ins [out [formed balance]]] unique]. split.
  - repeat split; try assumption. rewrite !app_assoc. now apply Permutation_app_tail.
  - intros z' [ins' [out' [formed' balance']]]. apply unique.
    repeat split; try assumption. rewrite !app_assoc in balance'.
    now apply Permutation_app_inv_r in balance'.
Qed.

Lemma composite_chain_reorder D names g Xs Y d a a' b b' z :
  Permutation a a' -> Permutation b b' ->
  exactly_one (is_cell D names g Xs Y d a b) z ->
  exactly_one (is_cell D names g Xs Y d a' b') z.
Proof.
  intros source target [[ins [out [formed balance]]] unique]. split.
  - repeat split; try assumption. now rewrite <- source, <- target.
  - intros z' [ins' [out' [formed' balance']]]. apply unique.
    repeat split; try assumption. now rewrite source, target.
Qed.

Lemma composite_chain_reorder_top D names g Xs Y d a b z z' :
  Permutation z z' ->
  exactly_one (is_cell D names g Xs Y d a b) z ->
  exactly_one (is_cell D names g Xs Y d a b) z'.
Proof.
  intros same [[ins [out [formed balance]]] unique]. split.
  - repeat split; try assumption.
    + now rewrite <- same.
    + now unfold part; rewrite <- same.
  - intros z'' valid. transitivity z; [now symmetry|now apply unique].
Qed.

Local Lemma composite_directed_faces b g fs :
  all_to (ty_of (Hom b g fs)) ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs.
Proof.
  induction fs as [|[[k s] t] fs IH] using rev_ind; [now constructor|].
  change (all_to (ty_of (with_face (Hom b g fs) k s t)) ->
    Forall (fun f : kind * tm * tm => fst (fst f) = To) (fs ++ [(k,s,t)])).
  rewrite reflexivity_type_add_face. intros [-> directed].
  apply Forall_app. split; [now apply IH|now repeat constructor].
Qed.

Lemma composite_carrier_base_type H :
  all_to (ty_of H) ->
  composite_carrier H 0 = maps (map var (composite_inputs H)) (var (composite_output H)).
Proof.
  intro directed. destruct H as [b g fs].
  destruct (composite_directed_base (Hom b g fs) directed) as (Xs & Z & base).
  cbn [base_of] in base. subst b.
  set (H := Hom (Some (Xs,Z)) g fs) in *.
  set (B := Hom (Some (Xs,Z)) g []).
  unfold composite_carrier. rewrite composite_generic_upto by lia.
  change (upto 0 H) with B.
  assert (depth : shape_size H + 3 = shape_size B + composite_output H).
  { unfold B, H, shape_size, composite_output; cbn [base_of]. unfold dim. cbn [faces length]. lia. }
  rewrite depth, reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
  fold (reflexivity_shape_type B).
  destruct (reflexivity_shape_map_base Xs Z g) as (_ & map_type & _).
  fold B in map_type. rewrite map_type, reflexivity_map_indices_weaken, Nat.add_0_r.
  unfold reflexivity_map_indices, composite_inputs. reflexivity.
Qed.

Lemma composite_carrier_data H i :
  all_to (ty_of H) -> i <= dim H ->
  base_of (view (composite_carrier H i)) = Some (map var (composite_inputs H), var (composite_output H)) /\
  all_to (composite_carrier H i) /\ (0 < i -> gap_of (view (composite_carrier H i)) = gap_of H).
Proof.
  intros directed. induction i as [|i IH]; intro bound.
  - rewrite composite_carrier_base_type by exact directed. cbn [view base_of all_to]. intuition lia.
  - rewrite composite_carrier_step, composite_directed_kind by (try assumption; lia).
    destruct (IH ltac:(lia)) as (base & only_to & _).
    cbn [view base_of gap_of all_to]. now repeat split.
Qed.

Lemma composite_old_top_indices H i :
  i < dim H ->
  composite_src_index H i = 2 + 2 * (dim H - i) /\
  composite_tgt_index H i = 1 + 2 * (dim H - i).
Proof.
  intros inside. pose proof (composite_upto_size H i ltac:(lia)).
  unfold composite_src_index, composite_tgt_index. lia.
Qed.

Lemma composite_lookup_main_top after m H :
  all_to (ty_of H) -> m < dim H ->
  tyat (composite_template_context after m H) 2 =
    cell To (gap_of H) (composite_carrier H (Nat.pred (dim H))) (var 4) (var 3).
Proof.
  intros directed cut. rewrite composite_template_lookup_t by exact cut.
  assert (inside : pred (dim H) < dim H) by lia.
  replace (dim H) with (S (pred (dim H))) at 1 by lia.
  rewrite composite_carrier_step, composite_directed_kind by assumption.
  destruct (composite_old_top_indices H (pred (dim H)) inside) as [source target].
  rewrite source, target. now replace (dim H - pred (dim H)) with 1 by lia.
Qed.

Lemma composite_lookup_declarations after m H :
  all_to (ty_of H) -> m < dim H ->
  let D := tyat (composite_template_context after m H) in
  (forall c, c < composite_output H ->
    base_of (view (D c)) = Some (map var (composite_inputs H), var (composite_output H)) /\
    all_to (D c) /\
    (0 < levels (D c) -> gap_of (view (D c)) = gap_of H) /\
    (levels (D c) = dim H <-> c = 2 \/ (c = 0 /\ dim H = S m))) /\
  (forall c, composite_output H <= c -> D c = star).
Proof.
  intros directed cut. cbn zeta.
  destruct H as [b g fs].
  destruct (composite_directed_base (Hom b g fs) directed) as (Xs & Z & base).
  cbn [base_of] in base. subst b.
  set (H := Hom (Some (Xs,Z)) g fs) in *.
  set (P := [lower_ty (S (S (shape_size H))) (ty_of (composite_partner after m H));
             lower_ty (S (shape_size H)) (ty_of (upto m (generic 0 H)))]).
  pose proof (reflexivity_lookup_declarations P Xs Z g fs) as lookup.
  cbn zeta in lookup. fold H in lookup.
  assert (context : P ++ reflexivity_context H = composite_template_context after m H)
    by (unfold P; symmetry; apply composite_template_context_cons).
  rewrite context in lookup. cbn [P length] in lookup.
  change (2 + S (2 * dim H)) with (composite_output H) in lookup.
  change (length Xs) with (length (inputs H)) in lookup.
  fold (composite_inputs H) in lookup.
  destruct lookup as [old objects]. split; [|exact objects].
  intros [|[|c]] inside.
  - rewrite composite_template_lookup_f, composite_directed_kind by assumption.
    destruct (composite_carrier_data H m directed ltac:(lia)) as (base & only_to & _).
    cbn [view base_of all_to gap_of levels]. rewrite composite_carrier_levels by lia.
    intuition lia.
  - rewrite composite_template_lookup_new_end by exact cut.
    destruct (composite_carrier_data H m directed ltac:(lia)) as (base & only_to & gap).
    rewrite composite_carrier_levels by lia.
    intuition lia.
  - destruct (old (S (S c)) ltac:(lia)) as (base & directed' & _ & top & gap).
    specialize (directed' (composite_directed_faces _ _ _ directed)).
    intuition lia.
Qed.

Lemma composite_lookup_declarations_ext after m H (D : look) :
  all_to (ty_of H) -> m < dim H ->
  (forall c, D c = tyat (composite_template_context after m H) c) ->
  (forall c, c < composite_output H ->
    base_of (view (D c)) = Some (map var (composite_inputs H), var (composite_output H)) /\
    all_to (D c) /\
    (0 < levels (D c) -> gap_of (view (D c)) = gap_of H) /\
    (levels (D c) = dim H <-> c = 2 \/ (c = 0 /\ dim H = S m))) /\
  (forall c, composite_output H <= c -> D c = star).
Proof.
  intros directed cut lookup.
  destruct (composite_lookup_declarations after m H directed cut) as [vertices objects].
  split; intros c bound; rewrite lookup; [now apply vertices|now apply objects].
Qed.

Section Template.
Context (after : bool) (m : nat) (H : hom).
Context (directed : all_to (ty_of H)) (cut : m < dim H).

Context (D : look) (lookup : forall c, D c = tyat (composite_template_context after m H) c).
Let names := composite_names after m H.
Let Xs := composite_inputs H.
Let Y := composite_output H.
Let g := gap_of H.
Let node := composite_node H.

Local Lemma composite_objects : forall c, Y <= c -> D c = star.
Proof. exact (Logic.proj2 (composite_lookup_declarations_ext after m H D directed cut lookup)). Qed.

Local Lemma composite_inputs_declared : Forall (fun X => In X names /\ D X = star) Xs.
Proof.
  apply Forall_forall. intros c input.
  change (In c (composite_inputs H)) in input. apply composite_input_bounds in input.
  split.
  - unfold names. rewrite composite_names_in, composite_width by exact directed. lia.
  - apply composite_objects. unfold Y. lia.
Qed.

Local Lemma composite_output_declared : In Y names.
Proof.
  unfold names, Y. rewrite composite_names_in, composite_width by exact directed. lia.
Qed.

Local Lemma composite_vertex_member c : c < Y -> In c names.
Proof.
  unfold names, Y. intro inside. rewrite composite_names_in, composite_width by exact directed. lia.
Qed.

Local Lemma composite_vertex_base c ins out :
  base_of (view (D c)) = Some (map var ins, var out) -> ins = Xs /\ out = Y.
Proof.
  intro based. destruct (Nat.lt_ge_cases c Y) as [vertex | object].
  - destruct ((Logic.proj1 (composite_lookup_declarations_ext after m H D directed cut lookup)) c vertex)
      as (base & _). change (base_of (view (D c)) = Some (map var Xs, var Y)) in base.
    rewrite base in based. injection based as same <-. split; [|reflexivity].
    apply (f_equal (map (fun t => match t with var i => i | _ => 0 end))) in same.
    assert (map_var_inverse : forall l : list nat, map (fun t => match t with var i => i | _ => 0 end) (map var l) = l).
    { intro l. induction l; cbn [map]; congruence. }
    now rewrite !map_var_inverse in same.
  - rewrite composite_objects in based by lia. discriminate.
Qed.

Lemma composite_node_value c :
  c < Y -> value_of D names (var c) [node c].
Proof.
  intro vertex. apply value_var with (Y := Y).
  - now apply composite_vertex_member.
  - eapply Forall_impl; [|exact composite_inputs_declared]. intros x [declared _]; exact declared.
  - exact composite_output_declared.
  - exact (Logic.proj1 (Logic.proj1 (composite_lookup_declarations_ext after m H D directed cut lookup) c vertex)).
  - exact (Logic.proj1 (Logic.proj2 (Logic.proj1
      (composite_lookup_declarations_ext after m H D directed cut lookup) c vertex))).
Qed.

Lemma composite_object_value c :
  Y <= c -> In c names -> value_of D names (var c) [GE c].
Proof. intros object declared. apply value_ob; [exact declared|now apply composite_objects]. Qed.

Local Lemma composite_generator_exists (gap : g <= length (inputs H)) c :
  c < Y -> levels (D c) = dim H ->
  piece D names (node c) Xs Y /\ degree D (node c) = dim H /\ stands D g 0 (node c).
Proof.
  intros vertex top.
  destruct (Logic.proj1 (composite_lookup_declarations_ext after m H D directed cut lookup) c vertex) as
    (base & all_to' & at_gap & _).
  rewrite <- top. apply one_vertex_exists.
  - exact composite_inputs_declared.
  - exact composite_output_declared.
  - now apply composite_vertex_member.
  - exact base.
  - exact all_to'.
  - unfold Xs. now rewrite composite_inputs_length.
  - exact at_gap.
Qed.

Local Lemma composite_generator_only F :
  piece D names F Xs Y -> degree D F = dim H ->
  F = node 2 \/ (F = node 0 /\ dim H = S m).
Proof.
  intros typed top.
  assert (positive : 0 < degree D F) by lia.
  assert (separate : ~ In Y Xs).
  { unfold Xs, Y. rewrite composite_input_bounds. lia. }
  destruct (one_vertex_only D names Xs Y composite_vertex_base separate F typed positive) as
    (c & form & declared & degree_c).
  assert (vertex : c < Y).
  { destruct (Nat.lt_ge_cases c Y) as [small | large]; [exact small|].
    rewrite composite_objects in degree_c by lia. cbn [levels] in degree_c. lia. }
  destruct (Logic.proj1 (composite_lookup_declarations_ext after m H D directed cut lookup) c vertex)
    as (_ & _ & _ & levels_at_top).
  assert (top_c : levels (D c) = dim H) by lia.
  apply levels_at_top in top_c as [->|[-> equal]]; subst F.
  - now left.
  - now right.
Qed.

Local Lemma composite_main_generator (gap : g <= length (inputs H)) :
  piece D names (node 2) Xs Y /\ degree D (node 2) = dim H /\ stands D g 0 (node 2).
Proof.
  assert (inside : 2 < Y) by (unfold Y, composite_output; lia).
  apply composite_generator_exists; try assumption.
  apply (Logic.proj2 (Logic.proj2 (Logic.proj2 (Logic.proj2
    (Logic.proj1 (composite_lookup_declarations_ext after m H D directed cut lookup) 2 inside))))).
  now left.
Qed.

Local Lemma composite_partner_generator (gap : g <= length (inputs H)) :
  dim H = S m ->
  piece D names (node 0) Xs Y /\ degree D (node 0) = dim H /\ stands D g 0 (node 0).
Proof.
  intro same. assert (inside : 0 < Y) by (unfold Y, composite_output; lia).
  apply composite_generator_exists; try assumption.
  apply (Logic.proj2 (Logic.proj2 (Logic.proj2 (Logic.proj2
    (Logic.proj1 (composite_lookup_declarations_ext after m H D directed cut lookup) 0 inside))))).
  now right.
Qed.

Lemma composite_main_packets :
  part D false [node 2] = [node 3] /\ part D true [node 2] = [node 4].
Proof.
  unfold node, composite_node. eapply one_vertex_parts with (k := To)
    (g := g) (A := composite_carrier H (pred (dim H))).
  rewrite lookup. now apply composite_lookup_main_top.
Qed.

Lemma composite_partner_packets :
  dim H = S m ->
  part D false [node 0] = [node (if after then 1 else 4)] /\
  part D true [node 0] = [node (if after then 3 else 1)].
Proof.
  intro same. unfold node, composite_node.
  eapply one_vertex_parts with (k := To) (g := g) (A := composite_carrier H m).
  rewrite lookup, composite_template_lookup_f, composite_directed_kind by assumption.
  destruct (composite_old_top_indices H m cut) as [source target].
  rewrite source, target. replace (dim H - m) with 1 by lia. reflexivity.
Qed.

Lemma composite_two_top_chain :
  g <= length (inputs H) -> dim H = S m ->
  exactly_one (is_cell D names g Xs Y (dim H)
    [node (if after then 4 else 1)] [node (if after then 1 else 3)]) [node 2;node 0].
Proof.
  intros gap same.
  assert (ins : Forall (fun X => In X names) Xs).
  { eapply Forall_impl; [|exact composite_inputs_declared]. intros x [declared _]. exact declared. }
  assert (only : forall F, piece D names F Xs Y -> degree D F = dim H -> F = node 2 \/ F = node 0).
  { intros F typed degree_F. destruct (composite_generator_only F typed degree_F) as [->|[-> _]]; tauto. }
  destruct composite_main_packets as [mp mn].
  destruct (composite_partner_packets same) as [fp fn].
  pose proof composite_output_declared as out.
  pose proof (composite_main_generator gap) as main.
  pose proof (composite_partner_generator gap same) as partner.
  destruct after.
  - eapply (two_segment_unique _ _ _ _ _ _ _ _ _ (node 3)).
    + exact ins.
    + exact out.
    + exact main.
    + exact partner.
    + exact only.
    + discriminate.
    + discriminate.
    + discriminate.
    + discriminate.
    + exact mn.
    + exact mp.
    + exact fn.
    + exact fp.
  - eapply composite_chain_reorder_top with (z := [node 0;node 2]); [apply perm_swap|].
    eapply (two_segment_unique _ _ _ _ _ _ _ _ _ (node 4)).
    + exact ins.
    + exact out.
    + exact partner.
    + exact main.
    + intros F typed degree_F. destruct (only F typed degree_F) as [main_only | partner_only]; [now right|now left].
    + discriminate.
    + discriminate.
    + discriminate.
    + discriminate.
    + exact fn.
    + exact fp.
    + exact mn.
    + exact mp.
Qed.

Lemma composite_one_top_chain common :
  g <= length (inputs H) -> S m < dim H ->
  exactly_one (is_cell D names g Xs Y (dim H) ([node 4] ++ common) ([node 3] ++ common)) [node 2].
Proof.
  intros gap larger. apply composite_chain_common.
  destruct composite_main_packets as [mp mn].
  destruct (composite_main_generator gap) as (piece & degree_main & stands_main).
  eapply singleton_cell_unique.
  - eapply Forall_impl; [|exact composite_inputs_declared]. intros x [declared _]. exact declared.
  - exact composite_output_declared.
  - exact piece.
  - exact degree_main.
  - exact stands_main.
  - intros F typed degree_F. destruct (composite_generator_only F typed degree_F) as [->|[_ equal]];
      [reflexivity|lia].
  - exact mp.
  - exact mn.
  - discriminate.
Qed.
End Template.

Definition composite_top_chain m H :=
  if dim H =? S m then [composite_node H 2; composite_node H 0] else [composite_node H 2].

Definition composite_lower_chain (after : bool) m H (last : bool) :=
  if dim H =? S m then
    [composite_node H (if after then (if last then 1 else 4) else (if last then 3 else 1))]
  else
    [composite_node H (if last then 3 else 4)] ++
      (if dim H =? S (S m) then [composite_node H 0] else []).

Lemma composite_template_exactly_one_ext after m H (D : look) :
  all_to (ty_of H) -> m < dim H -> gap_of H <= length (inputs H) ->
  (forall c, D c = tyat (composite_template_context after m H) c) ->
  exactly_one (is_cell D (composite_names after m H)
    (gap_of H) (composite_inputs H) (composite_output H) (dim H)
    (composite_lower_chain after m H false) (composite_lower_chain after m H true))
    (composite_top_chain m H).
Proof.
  intros directed cut gap lookup. unfold composite_lower_chain, composite_top_chain.
  destruct (dim H =? S m) eqn:same.
  - apply Nat.eqb_eq in same. now apply composite_two_top_chain.
  - apply Nat.eqb_neq in same. apply composite_one_top_chain; assumption || lia.
Qed.


Lemma composite_template_exactly_one after m H :
  all_to (ty_of H) -> m < dim H -> gap_of H <= length (inputs H) ->
  exactly_one (is_cell (tyat (composite_template_context after m H)) (composite_names after m H)
    (gap_of H) (composite_inputs H) (composite_output H) (dim H)
    (composite_lower_chain after m H false) (composite_lower_chain after m H true))
    (composite_top_chain m H).
Proof. intros. now apply composite_template_exactly_one_ext. Qed.
