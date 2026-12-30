(* Typed degree-one kernel values lift to actual fillers on a common component. *)
From Stdlib Require Import Lists.List Lia Sorting.Permutation ZArith.BinInt.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces.
From CaTTExp.Facts Require Import AssignedCoherenceArguments BoundaryFaces ChainCorrespondence KernelChainBridge PieceFillers
  GeneratorGapUniqueness KernelPieces PlanarMapSubstitution PlanarMapValues Presupposition ResultTypeFormation
  TypedArgumentCertificates TypedAssignedValues TypedPlanarMapValues
  TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.
Local Close Scope Z_scope.

Section DegreeZeroComponents.
Context (D : look) (T S : tree) (xs : list nat) (distinct : NoDup xs).
Context (ambient : planar D T) (cut : connected_subtree S T).
Context (names : Permutation (tree_vars T) xs).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation points := (cells 0).
Local Abbreviation read := (piece_point_chain D T S ambient cut g bound).

Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation component := (piece_components D S typed g).
Local Definition located (p : component * dc_basis K) G :=
  generator_realizes_piece D S typed g G (fst p) (snd p).

Local Lemma tag_related fixed top chain :
  Forall2 (fun b G => generator_realizes_piece D S typed g G fixed b) top chain ->
  Forall2 located (map (fun b => (fixed,b)) top) chain.
Proof. induction 1; cbn [map]; constructor; assumption. Qed.

Local Lemma signed_boundary_tags fixed z :
  Forall (fun G => exists p, located p G) z ->
  exists positive negative,
    Forall2 located positive (part D false z) /\
    Forall2 located negative (part D true z) /\
    (fold_right (fun p n => ((if piece_components_eq_dec D S typed g (fst p) fixed
        then dc_augmentation (snd p) else 0%Z) + n)%Z) 0%Z positive =
     fold_right (fun p n => ((if piece_components_eq_dec D S typed g (fst p) fixed
        then dc_augmentation (snd p) else 0%Z) + n)%Z) 0%Z negative).
Proof.
  intros formed.
  set (weight := fun p : component * dc_basis K =>
    if piece_components_eq_dec D S typed g (fst p) fixed then dc_augmentation (snd p) else 0%Z).
  change (exists positive negative, Forall2 located positive (part D false z) /\
    Forall2 located negative (part D true z) /\
    fold_right (fun p n => (weight p + n)%Z) 0%Z positive =
    fold_right (fun p n => (weight p + n)%Z) 0%Z negative).
  induction formed as [|G z [[c b] realized] _ [positive [negative [pos [neg cut_balance]]]]].
  - exists [], []. repeat constructor.
  - destruct (PieceFillers.component_boundary D T S ambient cut xs names distinct
      g c b G realized) as (pos_head & neg_head & pos_matches & neg_matches & balance).
    assert (tag_weight : forall bs, fold_right (fun p n => (weight p + n)%Z) 0%Z (map (fun b => (c,b)) bs) =
      if piece_components_eq_dec D S typed g c fixed
      then evaluate (positive_chain bs) dc_augmentation else 0%Z).
    { induction bs as [|d ds IH].
      - cbn. now destruct (piece_components_eq_dec D S typed g c fixed).
      - cbn [map fold_right].
        rewrite IH. unfold weight. cbn [fst snd].
        destruct (piece_components_eq_dec D S typed g c fixed); [now rewrite evaluate_positive_cons|reflexivity]. }
    exists (map (fun b => (c,b)) pos_head ++ positive), (map (fun b => (c,b)) neg_head ++ negative).
    split.
    + rewrite part_cons. apply Forall2_app; [|exact pos].
      now apply tag_related.
    + split.
      * rewrite part_cons. apply Forall2_app; [|exact neg].
        now apply tag_related.
      * rewrite !fold_right_app.
        assert (sum_tail : forall bs n,
          fold_right (fun p v => (weight p + v)%Z) n bs =
          (fold_right (fun p v => (weight p + v)%Z) 0%Z bs + n)%Z).
        { induction bs; intros; cbn [fold_right]; [lia|rewrite IHbs; lia]. }
        rewrite (sum_tail (map (fun b => (c,b)) pos_head)), (sum_tail (map (fun b => (c,b)) neg_head)), !tag_weight.
        specialize (balance dc_augmentation). rewrite dc_augmentation_boundary in balance.
        destruct (piece_components_eq_dec D S typed g c fixed); lia.
Qed.

Theorem piece_zero_endpoint_components (x y : points) z :
  is_cell D xs g (tree_inputs S) (root S) 1 (read x) (read y) z ->
  fst x = fst y.
Proof.
  intros (_ & _ & pieces & balance).
  assert (all : Forall (fun G => exists p, located p G) z).
  { eapply Forall_impl; [|exact pieces]. intros G (shape & _ & gap).
    destruct (Logic.proj1 (connected_piece_generator_realization D xs T S ambient typed g G
      names distinct cut) (conj shape gap)) as (c & b & realized).
    now exists (c,b). }
  destruct x as [c x], y as [d y]. cbn [fst snd] in *.
  destruct (signed_boundary_tags c z all) as (positive & negative & pos & neg & signed).
  set (weight := fun p : component * dc_basis K =>
    if piece_components_eq_dec D S typed g (fst p) c then dc_augmentation (snd p) else 0%Z).
  set (total := fun chain => fold_right (fun p n => (weight p + n)%Z) 0%Z chain).
  change (total positive = total negative) in signed.
  pose proof (PieceFillers.kernel_top_spec D T S ambient cut xs names distinct g bound 0 (c,x)) as source.
  pose proof (PieceFillers.kernel_top_spec D T S ambient cut xs names distinct g bound 0 (d,y)) as target.
  change (Forall2 (fun b G => generator_realizes_piece D S typed g G c b) (proj1_sig x 0 false) (read (c,x))) in source.
  change (Forall2 (fun b G => generator_realizes_piece D S typed g G d b) (proj1_sig y 0 false) (read (d,y))) in target.
  assert (pair_unique : forall p p' G, located p G -> located p' G -> p = p').
  { intros [c' b] [d' b'] G left right.
    destruct (generator_realization_unique_pair D S typed g G c' b d' b' left right) as [-> ->].
    reflexivity. }
  assert (label_unique : forall p G G', located p G -> located p G' -> G = G').
  { intros [fixed b] G G' left right. eapply generator_realization_unique_generator; eassumption. }
  assert (tags : Permutation
    (positive ++ map (fun b => (c,b)) (proj1_sig x 0 false))
    (negative ++ map (fun b => (d,b)) (proj1_sig y 0 false))).
  { eapply (Logic.proj2 (related_chain_permutation_iff located pair_unique label_unique _ _ _ _
      (Forall2_app pos (tag_related _ _ _ source)) (Forall2_app neg (tag_related _ _ _ target)))).
    exact balance. }
  assert (sum_same : forall a b, Permutation a b -> total a = total b).
  { intros a b same. unfold total. induction same; cbn [fold_right]; lia. }
  assert (sum_app : forall a b, total (a ++ b) = (total a + total b)%Z).
  { intros a b. unfold total. induction a; cbn [app fold_right]; lia. }
  assert (sum_tag : forall fixed bs, total (map (fun b => (fixed,b)) bs) =
    if piece_components_eq_dec D S typed g fixed c then evaluate (positive_chain bs) dc_augmentation else 0%Z).
  { intros fixed bs. unfold total. induction bs; cbn [map fold_right].
    - now destruct (piece_components_eq_dec D S typed g fixed c).
    - rewrite IHbs. unfold weight. cbn [fst snd].
      destruct (piece_components_eq_dec D S typed g fixed c); [now rewrite evaluate_positive_cons|reflexivity]. }
  pose proof (sum_same _ _ tags) as aug.
  rewrite !sum_app, signed, !sum_tag in aug.
  destruct (piece_components_eq_dec D S typed g c c) as [_|impossible]; [|contradiction].
  destruct (piece_components_eq_dec D S typed g d c) as [same|different]; [now symmetry|].
  pose proof (nu_augment K 0 (proj1_sig x) (proj2_sig x) false) as unit.
  change (evaluate (positive_chain (proj1_sig x 0 false)) dc_augmentation = 1%Z) in unit.
  lia.
Qed.

End DegreeZeroComponents.

Section TypedDegreeOne.
Context (Σ : list opaque) (Γ : list ty) (T S : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ambient : planar D T) (cut : connected_subtree S T).
Context (names : Permutation (tree_vars T) xs).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation points := (cells 0).
Local Abbreviation read := (piece_point_chain D T S ambient cut g bound).
Local Abbreviation A := (maps (map var (tree_inputs S)) (var (root S))).

Theorem degree_zero_endpoint_components (x y : points) z :
  is_cell D xs g (tree_inputs S) (root S) 1 (read x) (read y) z ->
  fst x = fst y.
Proof.
  apply (piece_zero_endpoint_components D T S xs (seq_NoDup (length Γ) 0)
    ambient cut names g bound).
Qed.

Local Theorem typed_directed_piece_filler_with_lower_rows_or_zero k B t l r (x y : cells k) :
  levels B = k ->
  base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
  definitions_ok Σ ->
  derivable Σ (j_tm Γ t (cell To g B l r)) ->
  operation_free t -> operation_free l -> operation_free r ->
  value_of D xs l (PlanarRowReadout.kernel_top D T S ambient cut g bound k x) -> value_of D xs r (PlanarRowReadout.kernel_top D T S ambient cut g bound k y) ->
  k = 0 \/ fst x = fst y ->
  parallel_below (piece_complex D S typed g) k (proj1_sig (snd x)) (proj1_sig (snd y)) ->
  exists z (w : cells (Datatypes.S k)),
    assigned_value_of D xs t z /\
    piece_cell_filler D S typed g bound k x y w /\
    Forall2 (fun b G => generator_realizes_piece D S typed g G (fst x) b)
      (proj1_sig (snd w) (Datatypes.S k) false) z.
Proof.
  intros grade expected_base checked term free free_l free_r point_l point_r component_case parallel.
  assert (diagram : pasting D xs) by now exists T.
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked diagram term free)
    as (z & certificate & ins & out & a & b & base & value_l & value_r & top).
  rewrite expected_base in base. injection base as same_inputs <-.
  apply PlanarMapSubstitution.map_var_names_injective in same_inputs. subst ins.
  pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked term)) as type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ type) as [typed_l typed_r].
  assert (same_l : Permutation a (PlanarRowReadout.kernel_top D T S ambient cut g bound k x)).
  { exact (typed_operation_free_value_unique Σ Γ l B D xs a (PlanarRowReadout.kernel_top D T S ambient cut g bound k x) checked typed_l free_l value_l point_l). }
  assert (same_r : Permutation b (PlanarRowReadout.kernel_top D T S ambient cut g bound k y)).
  { exact (typed_operation_free_value_unique Σ Γ r B D xs b (PlanarRowReadout.kernel_top D T S ambient cut g bound k y) checked typed_r free_r value_r point_r). }
  assert (forms : is_cell D xs g (tree_inputs S) (root S) (Datatypes.S k) (PlanarRowReadout.kernel_top D T S ambient cut g bound k x) (PlanarRowReadout.kernel_top D T S ambient cut g bound k y) z).
  { rewrite grade in top. eapply AssignedCoherenceArguments.image_cell_endpoints_permutation;
      [exact same_l|exact same_r|exact top]. }
  assert (same_component : fst x = fst y).
  { destruct component_case as [->|same]; [eapply degree_zero_endpoint_components; exact forms|exact same]. }
  destruct x as [c x], y as [d y]. cbn [fst] in same_component. subst d.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (PieceFillers.kernel_top_spec D T S ambient cut xs names distinct g bound k (c,x)) as source.
  pose proof (PieceFillers.kernel_top_spec D T S ambient cut xs names distinct g bound k (c,y)) as target.
  destruct (Logic.proj2 (connected_piece_filler_iff D T S ambient cut xs names distinct g bound
    c k x y _ _ source target z) (conj parallel forms))
    as (w & filling & realized).
  now exists z, w.
Qed.

Theorem typed_directed_piece_filler_with_lower_rows k B t l r (x y : cells k) :
  levels B = k ->
  base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
  definitions_ok Σ ->
  derivable Σ (j_tm Γ t (cell To g B l r)) ->
  operation_free t -> operation_free l -> operation_free r ->
  value_of D xs l (PlanarRowReadout.kernel_top D T S ambient cut g bound k x) -> value_of D xs r (PlanarRowReadout.kernel_top D T S ambient cut g bound k y) ->
  fst x = fst y ->
  parallel_below (piece_complex D S typed g) k (proj1_sig (snd x)) (proj1_sig (snd y)) ->
  exists z (w : cells (Datatypes.S k)),
    assigned_value_of D xs t z /\
    piece_cell_filler D S typed g bound k x y w /\
    Forall2 (fun b G => generator_realizes_piece D S typed g G (fst x) b)
      (proj1_sig (snd w) (Datatypes.S k) false) z.
Proof.
  intros grade base checked term free free_l free_r left right component_eq lower_rows.
  eapply typed_directed_piece_filler_with_lower_rows_or_zero; try eassumption.
  now right.
Qed.

Theorem typed_directed_piece_filler t l r (x y : points) :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ t (cell To g A l r)) ->
  operation_free t -> operation_free l -> operation_free r ->
  value_of D xs l (read x) -> value_of D xs r (read y) ->
  exists z (w : cells 1),
    assigned_value_of D xs t z /\
    piece_cell_filler D S typed g bound 0 x y w /\
    Forall2 (fun b G => generator_realizes_piece D S typed g G (fst x) b)
      (proj1_sig (snd w) 1 false) z.
Proof.
  intros checked term free free_l free_r point_l point_r.
  eapply (typed_directed_piece_filler_with_lower_rows_or_zero 0 A t l r x y);
    try reflexivity; try eassumption.
  - now left.
  - intros i side test impossible. lia.
Qed.
End TypedDegreeOne.
