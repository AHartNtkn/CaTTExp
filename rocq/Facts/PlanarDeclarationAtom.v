(* A declaration is realized by an atom of its one-vertex source piece. *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lia Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import BasisAtoms DirectedComplex GlobeComplex Nu PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import PlanarMapSubstitution CompositeTemplateChains KernelPieces PastingOrder TreeEnumeration PlanarMapValues
  GeneratorGapUniqueness GeneratorWord PieceGapLabels PlanarImageRows PlanarDeclarationRows PlanarImageFunctor
  PlanarSemanticDiagram TypedPieceFillers.
Import ListNotations.

Local Lemma declaration_rows_below_name A a b ins i side :
  i < levels A -> declaration_rows A a ins i side = declaration_rows A b ins i side.
Proof.
  destruct A as [|? ?|? ? B t u]; cbn [levels]; try lia.
  intros below. destruct t, u; cbn [declaration_rows]; try reflexivity.
  rewrite (proj2 (Nat.compare_lt_iff _ _) below). reflexivity.
Qed.

Section LocalGlobe.
Context (D : look) (T : tree) (ambient : planar D T) (xs : list nat)
  (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (P : globe) (g Y : nat) (Ts : list tree).
Context (vertex : In (Vertex P g Y Ts) (tree_vertices T)).
Context (globe : globular D g (maps (map var (map root Ts)) (var Y)) P).
Local Abbreviation ins := (map root Ts).
Local Definition source_vertex := Vertex P g Y (map (fun R => Edge (root R)) Ts).
Local Lemma source_cut : connected_subtree source_vertex T.
Proof.
  apply (PlanarMapValues.vertex_cut_occurs source_vertex (Vertex P g Y Ts) T vertex).
  apply cut_vertex, PlanarMapValues.cut_children_at_roots.
Qed.

Local Lemma source_inputs : tree_inputs source_vertex = ins.
Proof.
  unfold source_vertex. cbn [tree_inputs]. clear -Ts.
  induction Ts as [|U Us IH]; [reflexivity|].
  cbn [map flat_map tree_inputs]. now rewrite IH.
Qed.

Local Abbreviation shaped := (proj1 (connected_subtree_properties D T source_vertex source_cut) ambient).
Local Lemma source_declared : incl (tree_vars source_vertex) xs.
Proof.
  intros x occurs. apply (Permutation_in x names).
  apply (proj2 (connected_subtree_properties D T source_vertex source_cut)), occurs.
Qed.

Local Lemma source_gap : g <= length (tree_inputs source_vertex).
Proof.
  rewrite source_inputs, length_map.
  pose proof shaped as formed.
  unfold source_vertex in formed. inversion formed as [|? ? ? ? ? gap ? ?].
  now rewrite length_map in gap.
Qed.

Local Lemma local_base c : In c (globe_vars P) ->
  base_of (view (D c)) = Some (map var ins, var Y).
Proof. apply (proj1 (globe_bases D g) _ P globe). Qed.

Local Lemma local_declared c : In c (globe_vars P) -> In c xs.
Proof. intro occurs. apply source_declared. right. apply in_or_app. now left. Qed.

Local Lemma local_label_piece c : In c (globe_vars P) -> piece D xs (GN c (map GE ins)) ins Y.
Proof.
  intros local. rewrite <- source_inputs at 2.
  apply (labelled_connected_piece D xs T source_vertex (GN c (map GE ins)) ambient).
  - intros n occurs. exact (Permutation_in n names occurs).
  - exact source_cut.
  - constructor; [exact local|apply PlanarMapValues.single_vertex_generator_children].
Qed.

Local Lemma local_label_degree c : degree D (GN c (map GE ins)) = levels (D c).
Proof. apply CompositeTemplateChains.one_vertex_degree. Qed.

Local Lemma local_is_directed c : In c (globe_vars P) -> all_to (D c).
Proof. exact (proj1 (KernelPieces.globe_labels_directed D g) _ P globe I c). Qed.

Local Lemma local_label_top c : In c (globe_vars P) ->
  forall side, declaration_rows (D c) c ins (levels (D c)) side = [GN c (map GE ins)].
Proof.
  intros local side. destruct (D c) as [|inputs output|k h A t u] eqn:type.
  - pose proof (local_is_directed c local) as impossible. now rewrite type in impossible.
  - reflexivity.
  - destruct (PastingOrder.globe_cell_order D g _ _ P c k h A t u globe local type)
      as (a & b & -> & -> & _).
    cbn [levels declaration_rows]. now rewrite Nat.compare_refl.
Qed.

Local Lemma local_label_truncated c : In c (globe_vars P) ->
  forall i side, levels (D c) < i -> declaration_rows (D c) c ins i side = [].
Proof.
  intros local i side above. destruct (D c) as [|inputs output|k h A t u] eqn:type.
  - pose proof (local_is_directed c local) as impossible. now rewrite type in impossible.
  - destruct i; [lia|reflexivity].
  - destruct (PastingOrder.globe_cell_order D g _ _ P c k h A t u globe local type)
      as (a & b & -> & -> & _).
    cbn [levels declaration_rows] in *. now rewrite (proj2 (Nat.compare_gt_iff _ _) above).
Qed.

Local Lemma local_label_zero c : In c (globe_vars P) ->
  forall side, is_map D xs ins Y (declaration_rows (D c) c ins 0 side).
Proof.
  remember (levels (D c)) as n eqn:height. revert c height.
  induction n as [n IH] using lt_wf_ind. intros c height local side.
  destruct (D c) as [|inputs output|k h A t u] eqn:type.
  - pose proof (local_is_directed c local) as impossible. now rewrite type in impossible.
  - exists (GN c (map GE ins)). split; [reflexivity|]. split.
    + now apply local_label_piece.
    + now rewrite local_label_degree, type.
  - destruct (PastingOrder.globe_cell_order D g _ _ P c k h A t u globe local type)
      as (a & b & -> & -> & -> & ha & hb & ta & tb & _).
    cbn [levels declaration_rows] in *.
    destruct side.
    + rewrite <- tb. eapply (IH (levels A)); [lia|now rewrite tb|exact hb].
    + rewrite <- ta. eapply (IH (levels A)); [lia|now rewrite ta|exact ha].
Qed.

Local Lemma local_label_positive c : In c (globe_vars P) ->
  forall i side, is_cell D xs g ins Y (S i)
    (declaration_rows (D c) c ins i false) (declaration_rows (D c) c ins i true)
    (declaration_rows (D c) c ins (S i) side).
Proof.
  assert (pasted : pasting D xs) by (exists T; now split).
  assert (inputs : Forall (fun X => In X xs) ins).
  { rewrite <- source_inputs. apply Forall_forall. intros X occurs.
    apply source_declared, tree_inputs_declared, occurs. }
  assert (output : In Y xs) by (apply source_declared; now left).
  remember (levels (D c)) as n eqn:height. revert c height.
  induction n as [n IH] using lt_wf_ind. intros c height local i side.
  destruct (D c) as [|args res|k h A t u] eqn:type.
  - pose proof (local_is_directed c local) as impossible. now rewrite type in impossible.
  - cbn [declaration_rows point_rows]. repeat split; try assumption; [constructor|].
    now destruct i.
  - assert (directed : k = To) by
      (pose proof (local_is_directed c local) as yes; now rewrite type in yes; apply yes).
    subst k.
    destruct (PastingOrder.globe_cell_order D g _ _ P c To h A t u globe local type)
      as (a & b & -> & -> & -> & ha & hb & ta & tb & _).
    cbn [levels] in height.
    assert (less : levels A < n) by lia.
    cbn [declaration_rows].
    destruct (Nat.compare (S i) (S (levels A))) eqn:cmp.
    + apply Nat.compare_eq_iff in cmp. injection cmp as ->.
      rewrite (proj2 (Nat.compare_lt_iff (levels A) (S (levels A))) ltac:(lia)).
      pose proof (local_label_top a ha false) as left. rewrite ta in left.
      pose proof (local_label_top b hb true) as right. rewrite tb in right.
      rewrite left, right.
      eapply declaration_directed_chain; [exact pasted|now apply local_declared|exact type|].
      pose proof (local_base c local) as base. now rewrite type in base.
    + apply Nat.compare_lt_iff in cmp.
      rewrite (proj2 (Nat.compare_lt_iff i (S (levels A))) ltac:(lia)).
      destruct side.
      * rewrite (declaration_rows_below_name A a b ins i false) by lia.
        rewrite <- tb. eapply (IH (levels A)); [lia|now rewrite tb|exact hb].
      * rewrite (declaration_rows_below_name A b a ins i true) by lia.
        rewrite <- ta. eapply (IH (levels A)); [lia|now rewrite ta|exact ha].
    + apply Nat.compare_gt_iff in cmp.
      assert (not_below : (i < S (levels A)) -> False) by lia.
      destruct (Nat.compare i (S (levels A))) eqn:at_i.
      * repeat split; try assumption; [constructor|reflexivity].
      * apply Nat.compare_lt_iff in at_i. contradiction.
      * repeat split; try assumption; [constructor|reflexivity].
Qed.

Local Lemma local_name_rows_distinct c :
  In c (globe_vars P) -> forall i, i < levels (D c) ->
  exists a b, a <> b /\
    declaration_rows (D c) c ins i false = [GN a (map GE ins)] /\
    declaration_rows (D c) c ins i true = [GN b (map GE ins)].
Proof.
  assert (globe_distinct : NoDup (globe_vars P)).
  { pose proof (connected_subtree_survivors_nodup source_vertex T xs source_cut names distinct) as nd.
    unfold source_vertex in nd. cbn [tree_vars] in nd.
    inversion nd as [|? ? ? tail]. eapply NoDup_app_remove_r in tail. exact tail. }
  remember (levels (D c)) as n eqn:height. revert c height.
  induction n as [n IH] using lt_wf_ind. intros c height local i below.
  destruct (D c) as [|args res|k h A t u] eqn:type; cbn [levels] in *; try lia.
  destruct (PastingOrder.globe_cell_order D g _ _ P c k h A t u globe local type)
    as (a & b & -> & -> & -> & ha & hb & ta & tb & left & right).
  cbn [declaration_rows]. rewrite (proj2 (Nat.compare_lt_iff i (S (levels A))) ltac:(lia)).
  destruct (Nat.eq_dec i (levels A)) as [->|other].
  - exists a, b. split.
    + pose proof (declaration_rank_after (globe_vars P) a c globe_distinct left).
      pose proof (declaration_rank_after (globe_vars P) c b globe_distinct right).
      intros ->. lia.
    + pose proof (local_label_top a ha false) as at_a. rewrite ta in at_a.
      pose proof (local_label_top b hb true) as at_b. rewrite tb in at_b.
      now split.
  - rewrite (declaration_rows_below_name A b a ins i true) by lia.
    pose proof (IH (levels A) ltac:(lia) a ltac:(now rewrite ta) ha i ltac:(lia)) as rows.
    now rewrite ta in rows.
Qed.

Theorem local_declaration_atom c :
  In c (globe_vars P) ->
  exists b : dc_basis (piece_complex D source_vertex shaped g),
  exists x : connected_piece_cells D T ambient source_vertex source_cut g source_gap (levels (D c)),
    dc_degree b = levels (D c) /\
    basis_atom (piece_complex D source_vertex shaped g) b (proj1_sig (snd x)) /\
    forall i side, semantic_piece_row D T source_vertex ambient source_cut g source_gap _ x i side =
      declaration_rows (D c) c ins i side.
Proof.
  intros local.
  set (rows := declaration_rows (D c) c ins).
  set (K := piece_complex D source_vertex shaped g).
  assert (points : forall side, exists p : connected_piece_cells D T ambient source_vertex source_cut g source_gap 0,
    piece_point_chain D T source_vertex ambient source_cut g source_gap p = rows 0 side).
  { intros side. apply (piece_point_chain_complete D T source_vertex ambient source_cut xs names distinct).
    rewrite source_inputs. exact (local_label_zero c local side). }
  assert (formed : forall i side, is_cell D xs g (tree_inputs source_vertex) (root source_vertex) (S i)
    (rows i false) (rows i true) (rows (S i) side)).
  { rewrite source_inputs. exact (local_label_positive c local). }
  destruct (points false) as (p & p_row).
  destruct (points true) as (q & q_row).
  assert (same : fst p = fst q).
  { eapply (piece_zero_endpoint_components D T source_vertex xs distinct ambient source_cut names
      g source_gap p q). rewrite p_row, q_row. exact (formed 0 false). }
  set (R := fun a G => generator_realizes_piece D source_vertex shaped g G (fst p) a).
  assert (represented : forall i side, exists bs, Forall2 R bs (rows i side)).
  { induction i as [|i IH].
    - intros []; unfold R.
      + rewrite same, <- q_row. exists (proj1_sig (snd q) 0 false). apply piece_basis_chain_spec; exact (connected_subtree_survivors_nodup source_vertex T xs source_cut names distinct).
      + rewrite <- p_row. exists (proj1_sig (snd p) 0 false). apply piece_basis_chain_spec; exact (connected_subtree_survivors_nodup source_vertex T xs source_cut names distinct).
    - intros side.
      destruct (IH false) as (bs & source). destruct (IH true) as (bt & target).
      eapply (kernel_piece_row_component D T source_vertex ambient source_cut xs names distinct
        g (fst p) i bs bt (rows i false) (rows i true));
        [exact source|exact target|apply formed]. }
  destruct (reconstruct_piece_from_rows D T source_vertex ambient source_cut xs names distinct
    g source_gap (fst p) (levels (D c)) rows) as (x & component & exact_rows).
  - exact represented.
  - rewrite source_inputs. exact (local_label_zero c local).
  - exact formed.
  - unfold rows. rewrite !local_label_top by exact local. reflexivity.
  - exact (local_label_truncated c local).
  - pose proof (PlanarImageRows.semantic_row_relation D T source_vertex ambient source_cut xs names distinct
      g source_gap (levels (D c)) x (levels (D c)) false) as neg.
    rewrite exact_rows in neg. unfold rows in neg. rewrite local_label_top in neg by exact local.
    inversion neg as [|b G rest gs represents tail]; subst G gs.
    inversion tail; subst rest.
    assert (grade : dc_degree b = levels (D c)).
    { rewrite (proj2 (proj2 (generator_realization_facts D source_vertex shaped g _ (fst x) b represents))).
      apply local_label_degree. }
    exists b, x. split; [exact grade|]. split; [|exact exact_rows].
    subst K. constructor.
    + rewrite grade. exact (proj2_sig (snd x)).
    + intro side. rewrite grade.
      pose proof (PlanarImageRows.semantic_row_relation D T source_vertex ambient source_cut xs names distinct
        g source_gap (levels (D c)) x (levels (D c)) side) as other.
      rewrite exact_rows in other. unfold rows in other. rewrite local_label_top in other by exact local.
      inversion other as [|d G rest gs match_d remaining]; subst G gs.
      inversion remaining; subst rest.
      assert (d = b).
      { exact (proj2 (generator_realization_unique_pair D source_vertex shaped g _ (fst x) d
          (fst x) b match_d represents)). }
      now subst d.
    + intros i below a occurs neg_pos. rewrite grade in below.
      destruct (local_name_rows_distinct c local i below) as (u & v & neq & left & right).
      assert (row_member : forall side,
        In a (proj1_sig (snd x) i side) ->
        In (piece_basis_generator D source_vertex shaped g (fst x) a) (rows i side)).
      { intros side member. rewrite <- exact_rows. unfold semantic_piece_row, piece_basis_chain.
        now apply in_map. }
      pose proof (row_member false occurs) as one. pose proof (row_member true neg_pos) as two.
      unfold rows in one, two. rewrite left in one. rewrite right in two.
      destruct one as [one|[]], two as [two|[]].
      congruence.
Qed.
Theorem corolla_basis_declaration (typed : planar D source_vertex)
    (unique_names : NoDup (tree_vars source_vertex)) h fixed
    (b : dc_basis (piece_complex D source_vertex typed h)) :
  exists c, In c (globe_vars P) /\
    piece_basis_generator D source_vertex typed h fixed b = GN c (map GE ins) /\
    dc_degree b = levels (D c) /\
    (0 < dc_degree b -> h = g).
Proof.
  set (G := piece_basis_generator D source_vertex typed h fixed b).
  pose proof (piece_basis_generator_spec D source_vertex typed h fixed b unique_names) as realizes.
  destruct (generator_realization_facts D source_vertex typed h G fixed b realizes)
    as (labels & stands_G & degree_G).
  set (label := piece_label_assignment D source_vertex typed h fixed b).
  assert (generator : G = GN (label Y) (map GE ins)).
  { change (relabel label source_vertex = GN (label Y) (map GE ins)).
    unfold source_vertex. cbn [relabel]. now rewrite !map_map. }
  rewrite generator in labels, stands_G, degree_G.
  inversion labels as [|? ? ? ? c Gs local children]; subst c.
  exists (label Y). split; [exact local|]. split; [exact generator|].
  rewrite CompositeTemplateChains.one_vertex_degree in degree_G. split; [exact degree_G|].
  intro positive. rewrite degree_G in positive.
  assert (globe_shape : globular D g (maps (map var ins) (var Y)) P).
  { pose proof (Forall_inv (tree_vertices_typed D source_vertex typed)) as shape.
    cbn [source_vertex vertex_globular root] in shape. now rewrite map_map in shape. }
  destruct (globular_local_faces D g _ P globe_shape (label Y) local)
    as [maps_type|(A & s & t & cell_type & _)].
  - rewrite maps_type in positive. inversion positive.
  - destruct stands_G as [[zero|at_gap] _]; [lia|].
    rewrite cell_type in at_gap. change (sum leaves (firstn g (map GE ins)) = h) in at_gap.
    assert (sum_edges : forall inputs, sum leaves (map GE inputs) = length inputs).
    { induction inputs as [|X inputs IH]; [reflexivity|].
      change (S (sum leaves (map GE inputs)) = S (length inputs)). now rewrite IH. }
    rewrite firstn_map, sum_edges, length_firstn in at_gap.
    assert (bounded : g <= length ins).
    { unfold source_vertex in typed. inversion typed as [|? ? ? ? ? gap ? ?].
      now rewrite !length_map in gap |- *. }
    lia.
Qed.

(* Every positive basis coordinate on the corolla lies at its parent gap. *)
Theorem local_corolla_positive_basis_gap (typed : planar D source_vertex)
    (unique_names : NoDup (tree_vars source_vertex)) h (fixed : piece_components D source_vertex typed h)
    (b : dc_basis (piece_complex D source_vertex typed h)) :
  0 < dc_degree b -> h = g.
Proof.
  destruct (corolla_basis_declaration typed unique_names h fixed b) as (c & local & generator & degree & gap).
  exact gap.
Qed.

(* At the parent gap the declaration associated with the top generator
   reconstructs both the fixed labels and the atom table. *)
Theorem local_corolla_atom_classification fixed
    (b : dc_basis (piece_complex D source_vertex shaped g))
    (z : table (piece_complex D source_vertex shaped g))
    (atom : basis_atom (piece_complex D source_vertex shaped g) b z) :
  exists c, In c (globe_vars P) /\ dc_degree b = levels (D c) /\
  exists x : connected_piece_cells D T ambient source_vertex source_cut g source_gap (levels (D c)),
    fst x = fixed /\
    basis_atom (piece_complex D source_vertex shaped g) b (proj1_sig (snd x)) /\
    table_eq (piece_complex D source_vertex shaped g) z (proj1_sig (snd x)) /\
    forall i side, semantic_piece_row D T source_vertex ambient source_cut g source_gap _ x i side =
      declaration_rows (D c) c ins i side.
Proof.
  pose proof (connected_subtree_survivors_nodup source_vertex T xs source_cut names distinct)
    as unique_names.
  destruct (corolla_basis_declaration shaped unique_names g fixed b)
    as (c & local & generator & degree & _).
  destruct (local_declaration_atom c local) as (q & x & q_degree & q_atom & rows).
  assert (q_top : piece_basis_generator D source_vertex shaped g (fst x) q = GN c (map GE ins)).
  { pose proof (rows (levels (D c)) false) as row.
    pose proof (atom_top _ _ _ q_atom false) as top.
    rewrite q_degree in top.
    unfold semantic_piece_row, piece_basis_chain in row.
    rewrite top, (local_label_top c local false) in row.
    exact (f_equal (hd (GE 0)) row). }
  pose proof (piece_basis_generator_spec D source_vertex shaped g (fst x) q unique_names)
    as realized_x.
  pose proof (piece_basis_generator_spec D source_vertex shaped g fixed b unique_names)
    as realized_z.
  rewrite q_top in realized_x. rewrite generator in realized_z.
  destruct (generator_realization_unique_pair D source_vertex shaped g _ (fst x) q
    fixed b realized_x realized_z) as (component & same_basis).
  subst q. exists c. split; [exact local|]. split; [exact degree|].
  exists x. split; [exact component|]. split; [exact q_atom|]. split; [|exact rows].
  eapply basis_atom_unique; [apply piece_basis_eq_dec|exact atom|exact q_atom].
Qed.
End LocalGlobe.

Theorem planar_declaration_atom D T (ambient : planar D T) xs
    (names : Permutation (tree_vars T) xs) (distinct : NoDup xs) c ins out :
  In c xs -> base_of (view (D c)) = Some (map var ins, var out) ->
  exists S (cut : connected_subtree S T) g (bound : g <= length (tree_inputs S)),
    tree_inputs S = ins /\ root S = out /\
    exists b : dc_basis (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g),
    exists x : connected_piece_cells D T ambient S cut g bound (levels (D c)),
      dc_degree b = levels (D c) /\
      basis_atom (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g)
        b (proj1_sig (snd x)) /\
      forall i side, semantic_piece_row D T S ambient cut g bound _ x i side =
        declaration_rows (D c) c ins i side.
Proof.
  intros declared base.
  pose proof (Permutation_in c (Permutation_sym names) declared) as occurrence.
  destruct (planar_declaration_site D T c ambient occurrence)
    as [object|(P & g & Y & Ts & vertex & globe & local & _)].
  { rewrite object in base. discriminate. }
  replace (map (fun U => var (root U)) Ts) with (map var (map root Ts)) in globe by apply map_map.
  pose proof (local_base D P g Y Ts globe c local) as shape.
  rewrite base in shape. injection shape as inputs output.
  apply PlanarMapSubstitution.map_var_names_injective in inputs. subst ins out.
  exists (source_vertex P g Y Ts), (source_cut T P g Y Ts vertex), g.
  exists (source_gap D T ambient P g Y Ts vertex).
  split; [apply source_inputs|]. split; [reflexivity|].
  exact (local_declaration_atom D T ambient xs names distinct P g Y Ts vertex globe c local).
Qed.

Theorem semantic_diagram_declaration_atom_action D E T U
    (ambient : planar D T) (target : planar E U) xs ys
    (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct : NoDup xs) (distinct' : NoDup ys) rho rows
    (diagram : planar_semantic_diagram D E xs ys U target rho rows) c ins out :
  In c xs -> base_of (view (D c)) = Some (map var ins, var out) -> all_to (D c) ->
  exists S (cut : connected_subtree S T) g (bound : g <= length (tree_inputs S)),
    tree_inputs S = ins /\ root S = out /\
    exists b : dc_basis (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g),
    exists x : connected_piece_cells D T ambient S cut g bound (levels (D c)),
      dc_degree b = levels (D c) /\
      basis_atom (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g)
        b (proj1_sig (snd x)) /\
      exists V (cut' : connected_subtree V U) (bound' : g <= length (tree_inputs V)),
        tree_inputs V = map rho ins /\ root V = rho out /\
        exists y : connected_piece_cells E U target V cut' g bound' (levels (D c)),
          planar_piece_action D E T U S V ambient target cut cut' g bound bound'
            (diagram_top D rows) _ x y /\
          forall i side, Permutation (semantic_piece_row E U V target cut' g bound' _ y i side)
            (rows c i side).
Proof.
  intros declared base directed.
  destruct (planar_declaration_atom D T ambient xs names distinct c ins out declared base)
    as (S & cut & g & bound & inputs & output & b & x & grade & atom & canonical).
  exists S, cut, g, bound. split; [exact inputs|]. split; [exact output|].
  exists b, x. split; [exact grade|]. split; [exact atom|].
  destruct (semantic_diagram_action D E T U S ambient target cut xs ys names names' distinct distinct'
    rho rows diagram g bound _ x) as (V & cut' & bound' & incoming & outgoing & y & acted).
  exists V, cut', bound'. rewrite <- inputs, <- output.
  split; [exact incoming|]. split; [exact outgoing|].
  exists y. split; [exact acted|].
  eapply (semantic_diagram_agrees_on_declaration_cell D E T U S V ambient target cut cut'
    xs ys names names' distinct' rho rows diagram g bound bound' c out x y); try eassumption.
  - now rewrite inputs.
  - intros i side. now rewrite inputs.
Qed.
