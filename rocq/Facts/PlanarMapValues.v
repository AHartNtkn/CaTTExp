(* Compare the semantic maps and piece points with kernel chains of degree zero. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Export PlanarActions.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.FreeStructure Require Import DirectedComplex PlanarPieces PlanarMaps.
From CaTTExp.Facts Require Import
  CoherenceDecision GeneratorGapUniqueness GeneratorWord KernelPieces
  PastingOrder PieceGapLabels TreeEnumeration.
From CaTTExp.FreeStructure Require Export PlanarRowReadout.
Import ListNotations.

Local Lemma sum_zero_iff {A} (weight : A -> nat) xs :
  fold_right (fun x n => weight x + n) 0 xs = 0 <->
  forall x, In x xs -> weight x = 0.
Proof.
  induction xs as [|x rest IH].
  - split; [now intros _ y []|reflexivity].
  - cbn [fold_right]. split.
    + intros zero y [<-|inside]; [lia|].
      apply IH; [lia|exact inside].
    + intros all. rewrite (all x (or_introl eq_refl)).
      replace (fold_right (fun x n => weight x + n) 0 rest) with 0; [reflexivity|].
      symmetry. apply IH. intros y inside. apply all. now right.
Qed.

Lemma zero_vertex_labels_iff D S label :
  zero_vertex_labels D S label <->
  vertex_assignment S label /\ degree D (relabel label S) = 0.
Proof.
  unfold zero_vertex_labels, vertex_assignment. rewrite relabel_degree.
  unfold assignment_degree. rewrite sum_zero_iff. firstorder.
Qed.

Local Lemma zero_assignment_fits D S label g :
  zero_vertex_labels D S label -> assignment_gap D S g label.
Proof.
  intros zero i V occurs. right. apply zero.
  apply gap_vertex_word in occurs.
  exact (Permutation_in V (word_vertices_exact S) occurs).
Qed.

Local Lemma relabel_equal_labels S label label' :
  relabel label S = relabel label' S ->
  forall V, In V (tree_vertices S) -> label (root V) = label' (root V).
Proof.
  induction S as [X|P g Y Ts IH] using nested_tree_ind.
  - now intros _ V [].
  - cbn [relabel tree_vertices].
    intros equal V [<-|inside]; injection equal as head children; [exact head|].
    apply in_flat_map in inside as (U & occurs & inside).
    rewrite Forall_forall in IH. apply (IH U occurs); [|exact inside].
    clear -Ts children occurs. induction Ts as [|W Ts IH]; [contradiction|].
    cbn [map] in children. injection children as head tail.
    destruct occurs as [<-|rest]; auto.
Qed.

Local Lemma map_var_injective ins ins' : map var ins = map var ins' -> ins = ins'.
Proof.
  intros same.
  apply (f_equal (map (fun t => match t with var n => n | _ => 0 end))) in same.
  rewrite !map_map in same.
  change (map (fun n : nat => n) ins = map (fun n : nat => n) ins') in same.
  now rewrite !map_id in same.
Qed.

Local Lemma vertex_cut_occurs S U T :
  In U (tree_vertices T) -> rooted_cut S U -> connected_subtree S T.
Proof.
  intros occurs cut. revert occurs.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - contradiction.
  - intros [<-|inside]; [now apply connected_at_root|].
    apply in_flat_map in inside as (V & child & inside).
    rewrite Forall_forall in IH. eapply connected_in_branch; [exact child|now apply IH].
Qed.

Local Lemma cut_children_at_roots Ts :
  rooted_cuts (map (fun T => Edge (root T)) Ts) Ts.
Proof. induction Ts; constructor; [apply cut_edge|assumption]. Qed.

Local Lemma single_vertex_generator_children Ts :
  generator_children (map (fun T => Edge (root T)) Ts) (map GE (map root Ts)).
Proof. induction Ts; constructor; [apply labels_edge|assumption]. Qed.

Section Maps.
Context (D : look) (T : tree) (ambient : planar D T).
Context (xs : list nat) (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (ins : list nat) (out : nat).

Theorem planar_map_chain_sound (f : planar_map D T ins out) :
  is_map D xs ins out (planar_map_chain D T ins out f).
Proof.
  destruct f as [S cut inputs output labels zero].
  unfold planar_map_chain. cbn. subst ins out.
  destruct (proj1 (zero_vertex_labels_iff D S labels) zero) as [assigned degree_zero].
  exists (relabel labels S). split; [reflexivity|]. split; [|exact degree_zero].
  apply (labelled_connected_piece D xs T S); [exact ambient| |exact cut|].
  - intros x occurs. exact (Permutation_in x names occurs).
  - now apply relabel_generator.
Qed.

Theorem planar_map_chain_complete z :
  is_map D xs ins out z ->
  exists f : planar_map D T ins out, planar_map_chain D T ins out f = z.
Proof.
  intros (G & -> & formed & zero).
  destruct (kernel_piece_support D xs T ambient
    (Permutation_NoDup (Permutation_sym names) distinct)
    (fun x occurs => Permutation_in x (Permutation_sym names) occurs) G ins out formed)
    as (S & cut & inputs & output & generator).
  destruct (proj1 (generator_relabel S G (connected_subtree_survivors_nodup S T xs cut names distinct))
    generator) as (labels & assigned & same).
  assert (valid : zero_vertex_labels D S labels).
  { apply zero_vertex_labels_iff. now rewrite same. }
  exists (Build_planar_map D T ins out S cut inputs output labels valid).
  unfold planar_map_chain. cbn. now rewrite same.
Qed.

Theorem planar_map_chain_equal (f f' : planar_map D T ins out) :
  planar_map_equal D T ins out f f' <->
  Permutation (planar_map_chain D T ins out f) (planar_map_chain D T ins out f').
Proof.
  destruct f as [S cut inputs output labels zero].
  destruct f' as [R cut' inputs' output' labels' zero'].
  unfold planar_map_equal, planar_map_chain. cbn. split.
  - intros [-> pointwise]. now rewrite (relabel_agrees R labels labels' pointwise).
  - intros permuted.
    assert (same : R = S).
    { eapply connected_subtree_inputs_unique; [|exact cut'|exact cut|congruence|congruence].
      exact (Permutation_NoDup (Permutation_sym names) distinct). }
    subst R. split; [reflexivity|].
    apply relabel_equal_labels. apply Permutation_length_1_inv in permuted.
    now injection permuted.
Qed.

Theorem planar_map_sc_iff :
  SC D xs (maps (map var ins) (var out)) <-> unique_planar_map D T ins out.
Proof.
  split.
  - intros (z & one). inversion one; subst.
    match goal with H : map var _ = map var _ |- _ =>
      apply map_var_injective in H; subst
    end.
    match goal with H : exactly_one _ z |- _ => destruct H as [valid unique] end.
    destruct (planar_map_chain_complete z valid) as (f & <-).
    exists f. intros f'. apply planar_map_chain_equal.
    apply unique, planar_map_chain_sound.
  - intros (f & unique). exists (planar_map_chain D T ins out f).
    apply one_map. split; [apply planar_map_chain_sound|].
    intros z valid. destruct (planar_map_chain_complete z valid) as (f' & <-).
    apply planar_map_chain_equal, unique.
Qed.

Theorem planar_map_sc_b_spec :
  raw_sc_b D xs (maps (map var ins) (var out)) = true <-> unique_planar_map D T ins out.
Proof.
  rewrite raw_sc_b_spec; [apply planar_map_sc_iff|exact distinct|].
  exists T. now split.
Qed.
End Maps.

Section MapVariables.
Context (D : look) (T : tree) (ambient : planar D T).
Context (xs : list nat) (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (ins : list nat) (out : nat).

Theorem planar_map_variable_value c :
  In c xs -> D c = maps (map var ins) (var out) ->
  exists f : planar_map D T ins out,
    planar_map_chain D T ins out f = [GN c (map GE ins)] /\
    value_of D xs (var c) (planar_map_chain D T ins out f).
Proof.
  intros declared type.
  pose proof (Permutation_in c (Permutation_sym names) declared) as in_tree.
  destruct (planar_declaration_site D T c ambient in_tree)
    as [impossible|(P & g & Y & Ts & occurs & shape & in_globe & _)].
  { rewrite type in impossible. discriminate. }
  pose proof (proj1 (globe_bases D g) _ P shape c in_globe) as base.
  rewrite type in base. cbn [view base_of] in base.
  injection base as inputs output.
  replace (map (fun T => var (root T)) Ts) with (map var (map root Ts)) in inputs by apply map_map.
  apply map_var_injective in inputs. subst ins.
  subst out.
  set (S := Vertex P g Y (map (fun T => Edge (root T)) Ts)).
  assert (cut : connected_subtree S T).
  { apply (vertex_cut_occurs S (Vertex P g Y Ts) T occurs), cut_vertex, cut_children_at_roots. }
  assert (cut_inputs : tree_inputs S = map root Ts).
  { unfold S. cbn [tree_inputs]. clear -Ts. induction Ts as [|U Us IH]; [reflexivity|].
    cbn [map flat_map tree_inputs]. now rewrite IH. }
  set (G := GN c (map GE (map root Ts))).
  assert (formed : piece D xs G (tree_inputs S) (root S)).
  { apply (labelled_connected_piece D xs T S); [exact ambient| |exact cut|].
    - intros n occurs_n. exact (Permutation_in n names occurs_n).
    - unfold G, S. constructor; [exact in_globe|apply single_vertex_generator_children]. }
  assert (zero : degree D G = 0).
  { unfold G. cbn [degree]. rewrite type. cbn [levels Nat.add].
    clear -Ts. induction Ts; [reflexivity|exact IHTs]. }
  assert (kernel_map : is_map D xs (map root Ts) Y [G]).
  { exists G. split; [reflexivity|]. split; [now rewrite <- cut_inputs|exact zero]. }
  destruct (planar_map_chain_complete D T ambient xs names distinct _ _ _ kernel_map) as (f & same).
  exists f. split; [exact same|]. rewrite same. apply value_var with (Y := Y).
  - exact declared.
  - apply Forall_forall. intros n occurs_n. apply (Permutation_in _ names).
    apply (proj2 (connected_subtree_properties D T S cut)), tree_inputs_declared.
    now rewrite cut_inputs.
  - apply (Permutation_in _ names).
    exact ((proj2 (connected_subtree_properties D T S cut)) _ (root_declared S)).
  - now rewrite type.
  - rewrite type. exact I.
Qed.
End MapVariables.

Section PiecePoints.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (xs : list nat) (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (g : nat) (bound : g <= length (tree_inputs S)).

Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation points := (connected_piece_cells D T ambient S cut g bound 0).

Theorem piece_point_chain_sound (x : points) :
  is_map D xs (tree_inputs S) (root S) (piece_point_chain D T S ambient cut g bound x).
Proof.
  destruct (piece_zero_cell_basis D S typed g bound x) as (a & zero & row).
  unfold piece_point_chain. rewrite row.
  set (G := piece_basis_generator D S typed g (fst x) a).
  pose proof (piece_basis_generator_spec D S typed g (fst x) a
    (connected_subtree_survivors_nodup S T xs cut names distinct)) as realized.
  exists G. split; [reflexivity|]. split.
  - apply (proj1 (proj2 (connected_piece_generator_realization D xs T S ambient typed g G
      names distinct cut) ltac:(now exists (fst x), a))).
  - now rewrite <- (proj2 (proj2 (generator_realization_facts D S typed g G (fst x) a realized))).
Qed.

Theorem piece_point_chain_complete z :
  is_map D xs (tree_inputs S) (root S) z ->
  exists x : points, piece_point_chain D T S ambient cut g bound x = z.
Proof.
  intros (G & -> & generator & zero).
  apply (piece_on_connected_subtree D xs T S G ambient names distinct cut) in generator.
  pose proof (connected_subtree_survivors_nodup S T xs cut names distinct) as cut_distinct.
  destruct (proj1 (generator_relabel S G cut_distinct) generator) as (label & assigned & <-).
  assert (zero_labels : zero_vertex_labels D S label).
  { apply zero_vertex_labels_iff. now split. }
  pose proof (zero_assignment_fits D S label g zero_labels) as fits.
  destruct (split_piece_labels D S typed g label assigned fits) as (fixed & active & realizes).
  assert (active_zero : dc_degree active = 0).
  { rewrite (piece_labels_degree D S typed g label fixed active assigned fits realizes).
    now rewrite <- relabel_degree. }
  exists (piece_zero_cell D S typed g bound fixed active active_zero).
  unfold piece_point_chain. rewrite piece_zero_cell_top. unfold piece_basis_chain. cbn [map fst].
  f_equal.
  eapply generator_realization_unique_generator;
    [apply piece_basis_generator_spec; exact cut_distinct|].
  exists label. split; [exact assigned|]. split; [exact fits|]. now split.
Qed.

Theorem piece_point_chain_equal (x y : points) :
  piece_cell_equal D S typed g bound 0 x y <->
  Permutation (piece_point_chain D T S ambient cut g bound x) (piece_point_chain D T S ambient cut g bound y).
Proof.
  rewrite piece_zero_cell_equal_iff. unfold piece_point_chain.
  destruct (piece_zero_cell_basis D S typed g bound x) as (a & _ & x_row).
  destruct (piece_zero_cell_basis D S typed g bound y) as (b & _ & y_row).
  rewrite x_row, y_row. unfold piece_basis_chain. cbn [map]. split.
  - intros [same_fixed same_active]. injection same_active as ->.
    now rewrite same_fixed.
  - intros same. apply Permutation_length_1_inv in same. injection same as same.
    assert (cut_distinct : NoDup (tree_vars S)).
    { exact (connected_subtree_survivors_nodup S T xs cut names distinct). }
    pose proof (piece_basis_generator_spec D S typed g (fst x) a cut_distinct) as left.
    pose proof (piece_basis_generator_spec D S typed g (fst y) b cut_distinct) as right.
    rewrite same in right.
    destruct (generator_realization_unique_pair D S typed g _ _ _ _ _ left right)
      as [same_fixed same_active]. now subst b.
Qed.
Theorem semantic_map_as_piece_point (f : planar_map D T (tree_inputs S) (root S)) :
  exists x : points, piece_point_chain D T S ambient cut g bound x = planar_map_chain D T (tree_inputs S) (root S) f.
Proof.
  apply piece_point_chain_complete, planar_map_chain_sound; assumption.
Qed.

Theorem piece_point_as_semantic_map (x : points) :
  exists f : planar_map D T (tree_inputs S) (root S),
    planar_map_chain D T (tree_inputs S) (root S) f = piece_point_chain D T S ambient cut g bound x.
Proof.
  apply (planar_map_chain_complete D T ambient xs names distinct), piece_point_chain_sound.
Qed.

Theorem unique_planar_map_iff_unique_piece_point :
  unique_planar_map D T (tree_inputs S) (root S) <->
  exists x : points, forall y : points, piece_cell_equal D S typed g bound 0 x y.
Proof.
  split.
  - intros (f & unique).
    destruct (semantic_map_as_piece_point f) as (x & chain_x).
    exists x. intro y.
    destruct (piece_point_as_semantic_map y) as (f' & chain_y).
    apply piece_point_chain_equal. rewrite chain_x, <- chain_y.
    apply (planar_map_chain_equal D T xs names distinct), unique.
  - intros (x & unique).
    destruct (piece_point_as_semantic_map x) as (f & chain_x).
    exists f. intro f'.
    destruct (semantic_map_as_piece_point f') as (y & chain_y).
    apply (planar_map_chain_equal D T xs names distinct). rewrite chain_x, <- chain_y.
    now apply piece_point_chain_equal.
Qed.
End PiecePoints.
