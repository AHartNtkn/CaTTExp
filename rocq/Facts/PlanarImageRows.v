(* Apply a declaration image to all rows of a connected piece. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex Nu PlanarMaps PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import GeneratorChecks GeneratorGapUniqueness KernelChainBridge KernelPieces
  BoundaryFaces ChainCorrespondence PieceBoundary PieceFillers TypedPieceFillers PlanarMapValues MapPreservingImageAssignment
  PlanarMapSubstitution CellImageBoundary.
From CaTTExp.FreeStructure Require Export PlanarRowReadout.
Import ListNotations.
Local Close Scope Z_scope.

Section Rows.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (xs : list nat) (names : Permutation (tree_vars T) xs) (distinct : NoDup xs).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).

Local Lemma semantic_row_relation n (x : cells n) i side :
  Forall2 (fun a G => generator_realizes_piece D S typed g G (fst x) a)
    (proj1_sig (snd x) i side) (semantic_piece_row D T S ambient cut g bound n x i side).
Proof.
  apply piece_basis_chain_spec.
  exact (connected_subtree_survivors_nodup S T xs cut names distinct).
Qed.

Theorem semantic_piece_row_cell n (x : cells n) i side :
  is_cell D xs g (tree_inputs S) (root S) (Datatypes.S i)
    (semantic_piece_row D T S ambient cut g bound n x i false) (semantic_piece_row D T S ambient cut g bound n x i true)
    (semantic_piece_row D T S ambient cut g bound n x (Datatypes.S i) side).
Proof.
  pose proof (connected_subtree_survivors_nodup S T xs cut names distinct) as cut_distinct.
  set (R := fun a G => generator_realizes_piece D S typed g G (fst x) a).
  assert (boundary : forall a G, R a G -> generator_boundary_matches D K R a G).
  { intros a G realized.
    destruct (piece_boundary_occurrences D S typed g G (fst x) a cut_distinct realized)
      as (faces & permuted & paired).
    eapply occurrence_matching_boundary;
      [exact (piece_basis_eq_dec D S typed g)|exact permuted|].
    eapply Forall2_impl; [|exact paired]. now intros [sign H] [c coefficient]. }
  assert (declared : incl (tree_vars S) xs).
  { intros a occurs. apply (Permutation_in a names).
    exact (proj2 (connected_subtree_properties D T S cut) a occurs). }
  unfold is_cell. repeat split.
  - apply Forall_forall. intros X occurs. apply declared, tree_inputs_declared, occurs.
  - apply declared, root_declared.
  - pose proof (semantic_row_relation n x (Datatypes.S i) side) as related.
    pose proof (nu_grade K n _ (proj2_sig (snd x)) (Datatypes.S i) side) as grade.
    induction related as [|a G bs z realized tail IH]; [constructor|].
    inversion grade as [|? ? at_degree tail_grade]; subst.
    constructor; [|now apply IH].
    assert (shaped : piece D xs G (tree_inputs S) (root S) /\ stands D g 0 G).
    { apply (proj2 (connected_piece_generator_realization D xs T S ambient typed g G
        names distinct cut)). now exists (fst x), a. }
    destruct shaped as [shape gap]. split; [exact shape|]. split; [|exact gap].
    rewrite <- (proj2 (proj2 (generator_realization_facts D S typed g G (fst x) a realized))).
    exact at_degree.
  - apply (proj1 (related_boundary_equation D K R boundary (piece_basis_eq_dec D S typed g)
      (fun a b G x' y' => proj2 (generator_realization_unique_pair D S typed g G
        (fst x) a (fst x) b x' y'))
      (fun a G H => generator_realization_unique_generator D S typed g G H (fst x) a)
      _ _ _ _ _ _ (semantic_row_relation n x (Datatypes.S i) side)
      (semantic_row_relation n x i false) (semantic_row_relation n x i true))).
    apply (nu_boundary K n _ (proj2_sig (snd x)) i side).
Qed.
End Rows.

Lemma planar_piece_inputs_are_objects D S :
  planar D S -> Forall (fun X => D X = star) (tree_inputs S).
Proof.
  induction S as [X|P g Y Ts IH] using nested_tree_ind.
  - inversion 1. now repeat constructor.
  - inversion 1 as [|? ? ? ? ? ? ? planar_children]; subst.
    apply Forall_forall. intros X occurs.
    apply in_flat_map in occurs as (T & present & inside).
    pose proof (proj1 (Forall_forall _ _) IH T present
      (proj1 (Forall_forall _ _) planar_children T present)) as inputs.
    exact (proj1 (Forall_forall _ _) inputs X inside).
Qed.

Section TargetRows.
Context (E : look) (U V : tree) (ambient : planar E U) (cut : connected_subtree V U).
Context (ys : list nat) (names : Permutation (tree_vars U) ys) (distinct : NoDup ys).
Context (g : nat).
Local Abbreviation typed := (proj1 (connected_subtree_properties E U V cut) ambient).
Local Abbreviation K := (piece_complex E V typed g).
Local Definition realizes component (a : dc_basis K) G :=
  generator_realizes_piece E V typed g G component a.

Lemma kernel_piece_row_component component i bs bt a b z :
  Forall2 (realizes component) bs a -> Forall2 (realizes component) bt b ->
  is_cell E ys g (tree_inputs V) (root V) (S i) a b z ->
  exists row, Forall2 (realizes component) row z.
Proof.
  intros source target formed.
  eapply (kernel_solution_stays_in_component E ys g (tree_inputs V) (root V) i K
    realizes (piece_components_eq_dec E V typed g));
    [| | |exact distinct| |exact source|exact target|exact formed].
  - intros G [shape [_ in_gap]].
    exact (proj1 (connected_piece_generator_realization E ys U V ambient typed g G
      names distinct cut) (conj shape in_gap)).
  - intros c c' b' b'' G left right.
    exact (proj1 (generator_realization_unique_pair E V typed g G c b' c' b'' left right)).
  - intros c a' G realized.
    pose proof (connected_subtree_survivors_nodup V U ys cut names distinct) as cut_distinct.
    destruct (piece_boundary_occurrences E V typed g G c a' cut_distinct realized)
      as (faces & permuted & paired).
    eapply occurrence_matching_boundary;
      [exact (piece_basis_eq_dec E V typed g)|exact permuted|].
    eapply Forall2_impl; [|exact paired]. now intros [sign H] [b' coefficient].
  - exists U. now split.
Qed.
End TargetRows.

Section ImageRows.
Context (D E : look) (T U S : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (target_names : Permutation (tree_vars U) ys) (distinct : NoDup xs) (target_distinct : NoDup ys).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Context (rho : nat -> nat) (v : nat -> list gcell).
Context (assignment : map_preserving_generator_image_assignment D xs E ys rho v).
Context (boundaries : forall c, In c xs -> PlanarAssignments.local_name_image_boundary D E v c).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).

Definition image_piece_row n (x : cells n) i side : list gcell :=
  flat_map (image v) (semantic_piece_row D T S ambient cut g bound n x i side).

Theorem image_piece_zero_row_map n (x : cells n) side :
  is_map E ys (map rho (tree_inputs S)) (rho (root S)) (image_piece_row n x 0 side).
Proof.
  set (p0 := (fst x, nu_face _ n 0 side (snd x)) : cells 0).
  assert (at_zero : piece_point_chain D T S ambient cut g bound p0 =
    semantic_piece_row D T S ambient cut g bound n x 0 side) by reflexivity.
  unfold image_piece_row. rewrite <- at_zero.
  apply (map_image_preserves D E xs ys rho v).
  - exact (map_preserving_maps D xs E ys rho v assignment).
  - now apply piece_point_chain_sound.
Qed.

Theorem image_piece_positive_row_cell n (x : cells n) i side :
  is_cell E ys g (map rho (tree_inputs S)) (rho (root S)) (Datatypes.S i)
    (image_piece_row n x i false) (image_piece_row n x i true)
    (image_piece_row n x (Datatypes.S i) side).
Proof.
  unfold image_piece_row. apply (image_is_cell_from_local_boundaries D E xs ys rho v).
  - exact (map_preserving_generators D xs E ys rho v assignment).
  - exact boundaries.
  - exact (planar_piece_inputs_are_objects D S typed).
  - exact (planar_root D S typed).
  - apply (semantic_piece_row_cell D T S ambient cut xs names distinct g bound).
Qed.

Theorem image_piece_rows_in_component n (x : cells n) V
    (connected : connected_subtree V U)
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S))
    component
    (points : forall side, exists bs,
      Forall2 (fun a G => generator_realizes_piece E V
        (proj1 (connected_subtree_properties E U V connected) target) g G component a)
        bs (image_piece_row n x 0 side)) :
  forall i side, exists bs,
    Forall2 (fun a G => generator_realizes_piece E V
      (proj1 (connected_subtree_properties E U V connected) target) g G component a)
      bs (image_piece_row n x i side).
Proof.
  induction i as [|i IH]; [exact points|].
  intro side.
  destruct (IH false) as (bs & first). destruct (IH true) as (bt & second).
  eapply (kernel_piece_row_component E U V target connected ys target_names target_distinct g
    component i bs bt (image_piece_row n x i false) (image_piece_row n x i true));
    [exact first|exact second|].
  rewrite inputs, output. apply image_piece_positive_row_cell.
Qed.
Theorem image_piece_has_target_rows n (x : cells n) :
  exists V (connected : connected_subtree V U)
    (target_bound : g <= length (tree_inputs V)),
    tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S) /\
    exists p : connected_piece_cells E U target V connected g target_bound 0,
      piece_point_chain E U V target connected g target_bound p = image_piece_row n x 0 false /\
      forall i side, exists bs,
        Forall2 (fun a G => generator_realizes_piece E V
          (proj1 (connected_subtree_properties E U V connected) target) g G (fst p) a)
          bs (image_piece_row n x i side).
Proof.
  pose proof (image_piece_zero_row_map n x false) as source.
  destruct (planar_map_chain_complete E U target ys target_names target_distinct _ _ _ source)
    as ([V connected inputs output labels zero] & _).
  assert (target_bound : g <= length (tree_inputs V)).
  { rewrite inputs, length_map. exact bound. }
  exists V, connected, target_bound. split; [exact inputs|]. split; [exact output|].
  assert (point : forall side, exists p,
    piece_point_chain E U V target connected g target_bound p = image_piece_row n x 0 side).
  { intro side. apply (piece_point_chain_complete E U V target connected ys target_names target_distinct).
    rewrite inputs, output. apply image_piece_zero_row_map. }
  destruct (point false) as (p & source_row). destruct (point true) as (q & target_row).
  assert (same : fst p = fst q).
  { eapply (piece_zero_endpoint_components E U V ys target_distinct target connected target_names
      g target_bound p q).
    rewrite source_row, target_row, inputs, output.
    exact (image_piece_positive_row_cell n x 0 false). }
  exists p. split; [exact source_row|].
  apply (image_piece_rows_in_component n x V connected inputs output).
  intros [].
  - rewrite same, <- target_row. exists (proj1_sig (snd q) 0 false).
    apply piece_basis_chain_spec.
    exact (connected_subtree_survivors_nodup V U ys connected target_names target_distinct).
  - rewrite <- source_row. exists (proj1_sig (snd p) 0 false).
    apply piece_basis_chain_spec.
    exact (connected_subtree_survivors_nodup V U ys connected target_names target_distinct).
Qed.
End ImageRows.

(* The basis of a finite piece can be searched without choosing witnesses
   from propositions. Each generator has at most one coordinate in a component. *)
Local Definition enumerate_vertex D V (typed : vertex_globular D V) :
    list (dc_basis (vertex_complex D V typed)).
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  exact (GlobeComplex.enumerate_basis (globe_vars P)).
Defined.

Local Lemma enumerate_vertex_complete D V typed a : In a (enumerate_vertex D V typed).
Proof. destruct V; [contradiction|apply GlobeComplex.enumerate_basis_complete]. Qed.

Local Fixpoint enumerate_tensor D vs : forall typed,
    list (dc_basis (tensor_product (vertex_complexes D vs typed))) :=
  match vs as vs return forall typed,
      list (dc_basis (tensor_product (vertex_complexes D vs typed))) with
  | [] => fun _ => [tt]
  | V :: rest => fun typed =>
      list_prod (enumerate_vertex D V (Forall_inv typed))
        (enumerate_tensor D rest (Forall_inv_tail typed))
  end.

Local Lemma enumerate_tensor_complete D vs typed a : In a (enumerate_tensor D vs typed).
Proof.
  revert typed a. induction vs as [|V vs IH].
  - intros typed []. now left.
  - intros typed [a rest]. apply in_prod_iff. split; [apply enumerate_vertex_complete|apply IH].
Qed.

Section DecodeRows.
Context (E : look) (V : tree) (typed : planar E V) (g : nat).
Context (distinct : NoDup (tree_vars V)).
Context (component : piece_components E V typed g).
Local Abbreviation K := (piece_complex E V typed g).
Local Definition represents a G := generator_realizes_piece E V typed g G component a.
Local Definition generator_of := piece_basis_generator E V typed g component.

Definition decode_piece_row (z : list gcell) : list (dc_basis K) :=
  flat_map (fun G =>
    match find (fun a => if gcell_eq_dec (generator_of a) G then true else false)
      (enumerate_tensor E (gap_factors V g) (gap_factors_typed E V g typed)) with
    | Some a => [a]
    | None => []
    end) z.

Lemma decode_piece_row_exact bs z :
  Forall2 represents bs z -> decode_piece_row z = bs.
Proof.
  induction 1 as [|a G bs z represented related IH]; [reflexivity|].
  unfold decode_piece_row. cbn [flat_map].
  match goal with
  | |- (match ?lookup with _ => _ end) ++ _ = _ =>
      destruct lookup as [found|] eqn:result
  end.
  - assert (same : generator_of found = G).
    { apply find_some in result as [_ yes].
      destruct (gcell_eq_dec (generator_of found) G); [assumption|discriminate]. }
    assert (known : represents found G).
    { rewrite <- same. apply piece_basis_generator_spec, distinct. }
    assert (found = a).
    { exact (proj2 (generator_realization_unique_pair E V typed g G component found
        component a known represented)). }
    subst found. now rewrite <- IH.
  - exfalso.
    assert (same : generator_of a = G).
    { eapply generator_realization_unique_generator;
        [apply piece_basis_generator_spec, distinct|exact represented]. }
    pose proof (find_none _ _ result a (enumerate_tensor_complete E _ _ a)) as no.
    change ((if gcell_eq_dec (generator_of a) G then true else false) = false) in no.
    rewrite same in no. now destruct (gcell_eq_dec G G).
Qed.

Lemma decode_piece_row_realizes z :
  (exists bs, Forall2 represents bs z) -> Forall2 represents (decode_piece_row z) z.
Proof. intros (bs & related). now rewrite (decode_piece_row_exact bs z related). Qed.
End DecodeRows.

Section ReconstructTable.
Context (E : look) (U V : tree) (ambient : planar E U) (cut : connected_subtree V U).
Context (ys : list nat) (names : Permutation (tree_vars U) ys) (distinct : NoDup ys).
Context (g : nat) (bound : g <= length (tree_inputs V)).
Local Abbreviation typed := (proj1 (connected_subtree_properties E U V cut) ambient).
Local Abbreviation K := (piece_complex E V typed g).
Local Abbreviation cells := (connected_piece_cells E U ambient V cut g bound).
Context (component : piece_components E V typed g).
Local Definition related a G := generator_realizes_piece E V typed g G component a.
Local Lemma cut_distinct : NoDup (tree_vars V).
Proof. exact (connected_subtree_survivors_nodup V U ys cut names distinct). Qed.

Theorem reconstruct_piece_from_rows n (rows : nat -> bool -> list gcell) :
  (forall i side, exists bs, Forall2 related bs (rows i side)) ->
  (forall side, is_map E ys (tree_inputs V) (root V) (rows 0 side)) ->
  (forall i side, is_cell E ys g (tree_inputs V) (root V) (S i)
    (rows i false) (rows i true) (rows (S i) side)) ->
  Permutation (rows n false) (rows n true) ->
  (forall i side, n < i -> rows i side = []) ->
  exists y : cells n, fst y = component /\
    forall i side, semantic_piece_row E U V ambient cut g bound n y i side = rows i side.
Proof.
  intros represented zero positive top truncated.
  set (decoded := fun i side => decode_piece_row E V typed g component (rows i side)).
  assert (decoded_rel : forall i side, Forall2 related (decoded i side) (rows i side)).
  { intros. apply decode_piece_row_realizes; [exact cut_distinct|apply represented]. }
  assert (same_basis : forall a b G, related a G -> related b G -> a = b).
  { intros a b G left right.
    exact (proj2 (generator_realization_unique_pair E V typed g G component a component b left right)). }
  assert (same_generator : forall a G H, related a G -> related a H -> G = H).
  { intros a G H. apply generator_realization_unique_generator. }
  assert (boundary : forall a G, related a G -> generator_boundary_matches E K related a G).
  { intros. eapply PieceFillers.component_boundary; eassumption. }
  assert (cell : nu_cell K n decoded).
  { constructor.
    - intros i side.
      assert (grade : Forall (fun G => degree E G = i) (rows i side)).
      { destruct i as [|i].
        - destruct (zero side) as (G & -> & _ & deg). now repeat constructor.
        - destruct (positive i side) as (_ & _ & formed & _).
          eapply Forall_impl; [|exact formed]. now intros G (_ & deg & _). }
      pose proof (decoded_rel i side) as correspondence.
      induction correspondence as [|a G bs z matched tail IH]; [constructor|].
      inversion grade as [|? ? degree tail_grade]; subst.
      constructor; [|now apply IH].
      now rewrite (proj2 (proj2 (generator_realization_facts E V typed g G component a matched))).
    - intro side. destruct (zero side) as (G & singleton & _ & grade).
      pose proof (decoded_rel 0 side) as correspondence. rewrite singleton in correspondence.
      inversion correspondence as [|a ? bs ? matched tail]; subst.
      inversion tail; subst.
      unfold row. rewrite <- H, evaluate_positive_cons, Z.add_0_r.
      apply piece_zero_augmentation.
      now rewrite (proj2 (proj2 (generator_realization_facts E V typed g G component a matched))).
    - intros i side test.
      pose proof (proj2 (related_boundary_equation E K related boundary
        (piece_basis_eq_dec E V typed g) same_basis same_generator _ _ _ _ _ _
        (decoded_rel (S i) side) (decoded_rel i false) (decoded_rel i true))) as reflects.
      apply reflects. exact (proj2 (proj2 (proj2 (positive i side)))).
    - intro test. unfold row; apply (proj2 (positive_chain_equiv (piece_basis_eq_dec E V typed g) _ _)).
      eapply (proj2 (related_chain_permutation_iff related same_basis same_generator _ _ _ _
        (decoded_rel n false) (decoded_rel n true))). exact top.
    - intros i side above. unfold decoded. now rewrite truncated. }
  exists (component, exist _ decoded cell). split; [reflexivity|].
  intros i side. unfold semantic_piece_row; cbn [fst snd proj1_sig].
  induction (decoded_rel i side) as [|a G bs z matched tail IH]; [reflexivity|].
  cbn [piece_basis_chain map]. f_equal; [|exact IH].
  eapply same_generator; [apply piece_basis_generator_spec, cut_distinct|exact matched].
Qed.
End ReconstructTable.

Section ImageCell.
Context (D E : look) (T U S : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (target_names : Permutation (tree_vars U) ys) (distinct : NoDup xs) (target_distinct : NoDup ys).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Context (rho : nat -> nat) (v : nat -> list gcell).
Context (assignment : map_preserving_generator_image_assignment D xs E ys rho v).
Context (boundaries : forall c, In c xs -> PlanarAssignments.local_name_image_boundary D E v c).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).


Theorem image_piece_cell_at_cut n (x : cells n) V
    (cut' : connected_subtree V U) (bound' : g <= length (tree_inputs V))
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) :
    exists y : connected_piece_cells E U target V cut' g bound' n,
      forall i side, semantic_piece_row E U V target cut' g bound' n y i side =
        image_piece_row D T S ambient cut g bound v n x i side.
Proof.
  set (rows := image_piece_row D T S ambient cut g bound v n x).
  assert (point : forall side, exists p : connected_piece_cells E U target V cut' g bound' 0,
    piece_point_chain E U V target cut' g bound' p = rows 0 side).
  { intro side. apply (piece_point_chain_complete E U V target cut' ys target_names target_distinct).
    rewrite inputs, output. exact (image_piece_zero_row_map D E T S ambient cut xs ys
      names distinct g bound rho v assignment n x side). }
  destruct (point false) as (p & p_row). destruct (point true) as (q & q_row).
  assert (positive : forall i side, is_cell E ys g (tree_inputs V) (root V) (Datatypes.S i)
    (rows i false) (rows i true) (rows (Datatypes.S i) side)).
  { rewrite inputs, output. exact (image_piece_positive_row_cell D E T S ambient cut xs ys
      names distinct g bound rho v assignment boundaries n x). }
  assert (same : fst p = fst q).
  { eapply (piece_zero_endpoint_components E U V ys target_distinct target cut' target_names g bound' p q).
    rewrite p_row, q_row. exact (positive 0 false). }
  assert (represented : forall i side, exists bs,
    Forall2 (fun a G => generator_realizes_piece E V (proj1 (connected_subtree_properties E U V cut') target) g G (fst p) a) bs (rows i side)).
  { apply (image_piece_rows_in_component D E T U S ambient target cut xs ys names target_names
      distinct target_distinct g bound rho v assignment boundaries n x V cut' inputs output).
    intros [].
    - fold rows. rewrite same, <- q_row. exists (proj1_sig (snd q) 0 false).
      apply piece_basis_chain_spec. exact (connected_subtree_survivors_nodup V U ys cut' target_names target_distinct).
    - fold rows. rewrite <- p_row. exists (proj1_sig (snd p) 0 false).
      apply piece_basis_chain_spec. exact (connected_subtree_survivors_nodup V U ys cut' target_names target_distinct). }
  destruct (reconstruct_piece_from_rows E U V target cut' ys target_names target_distinct g bound'
    (fst p) n rows) as (y & _ & row_equal).
  - exact represented.
  - rewrite inputs, output. exact (image_piece_zero_row_map D E T S ambient cut xs ys
      names distinct g bound rho v assignment n x).
  - exact positive.
  - unfold rows, image_piece_row, semantic_piece_row, piece_basis_chain.
    apply Permutation_flat_map, Permutation_map.
    apply (proj1 (positive_chain_equiv (piece_basis_eq_dec D S typed g) _ _)).
    exact (nu_top _ _ _ (proj2_sig (snd x))).
  - intros i side above. unfold rows, image_piece_row, semantic_piece_row.
    now rewrite (nu_truncate _ _ _ (proj2_sig (snd x)) i side above).
  - now exists y.
Qed.

Theorem image_piece_cell_exists n (x : cells n) :
  exists V (connected : connected_subtree V U)
    (target_bound : g <= length (tree_inputs V)),
    tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S) /\
    exists y : connected_piece_cells E U target V connected g target_bound n,
      forall i side, semantic_piece_row E U V target connected g target_bound n y i side =
        image_piece_row D T S ambient cut g bound v n x i side.
Proof.
  pose proof (image_piece_zero_row_map D E T S ambient cut xs ys names distinct
    g bound rho v assignment n x false) as point.
  destruct (planar_map_chain_complete E U target ys target_names target_distinct _ _ _ point)
    as ([V connected inputs output labels zero] & _).
  assert (target_bound : g <= length (tree_inputs V)).
  { rewrite inputs, length_map. exact bound. }
  exists V, connected, target_bound. split; [exact inputs|]. split; [exact output|].
  apply image_piece_cell_at_cut; assumption.
Qed.
End ImageCell.

Theorem semantic_piece_rows_determine_cell D T S (ambient : planar D T)
    (cut : connected_subtree S T) xs (names : Permutation (tree_vars T) xs)
    (distinct : NoDup xs) g bound n
    (x y : connected_piece_cells D T ambient S cut g bound n) :
  (forall i side, Permutation (semantic_piece_row D T S ambient cut g bound n x i side)
    (semantic_piece_row D T S ambient cut g bound n y i side)) ->
  piece_cell_equal D S (proj1 (connected_subtree_properties D T S cut) ambient) g bound n x y.
Proof.
  intros rows.
  set (typed := proj1 (connected_subtree_properties D T S cut) ambient).
  set (x0 := (fst x, nu_face _ n 0 false (snd x)) :
    connected_piece_cells D T ambient S cut g bound 0).
  set (y0 := (fst y, nu_face _ n 0 false (snd y)) :
    connected_piece_cells D T ambient S cut g bound 0).
  assert (point_eq : piece_cell_equal D S typed g bound 0 x0 y0).
  { apply (proj2 (piece_point_chain_equal D T S ambient cut xs names distinct g bound x0 y0)).
    exact (rows 0 false). }
  unfold x0, y0 in point_eq.
  destruct x as [c x], y as [d y]. cbn [x0 y0 piece_cell_equal fst snd] in *.
  destruct point_eq as [fixed _]. change (c = d) in fixed. subst c. split; [reflexivity|].
  intros i side test. unfold row.
  apply (proj2 (positive_chain_equiv (piece_basis_eq_dec D S typed g) _ _)).
  pose proof (semantic_row_relation D T S ambient cut xs names distinct g bound n (d,x) i side) as first.
  pose proof (semantic_row_relation D T S ambient cut xs names distinct g bound n (d,y) i side) as second.
  cbn [fst snd] in first, second.
  set (R := fun a G => generator_realizes_piece D S typed g G d a).
  assert (basis_unique : forall a b G, R a G -> R b G -> a = b).
  { intros a b G left right.
    exact (proj2 (generator_realization_unique_pair D S typed g G d a d b left right)). }
  assert (generator_unique : forall a G H, R a G -> R a H -> G = H).
  { intros a G H. apply generator_realization_unique_generator. }
  apply (proj2 (related_chain_permutation_iff R basis_unique generator_unique _ _ _ _ first second)).
  apply rows.
Qed.
