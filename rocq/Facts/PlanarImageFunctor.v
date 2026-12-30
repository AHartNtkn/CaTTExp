(* Functoriality of the planar action, expressed on the kernel rows of each piece. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarComplexOrder.
From CaTTExp.Facts Require Import GeneratorChecks CellImageBoundary ImageBoundary ImageNodeBoundary KernelPieces CoherenceDomain PlanarCellImage GeneratorGapUniqueness PlanarImageRows ImageAssociativity
  MapPreservingImageAssignment.
Import ListNotations.

Section PieceOperations.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).

Definition planar_piece_face n k side (x : cells n) : cells k :=
  (fst x, nu_face K n k side (snd x)).

Definition planar_piece_identity n (x : cells n) : cells (Datatypes.S n) :=
  (fst x, nu_identity K n (snd x)).

Definition planar_piece_matches n k (x y : cells n) : Prop :=
  fst x = fst y /\ matches K k (proj1_sig (snd x)) (proj1_sig (snd y)).

Definition planar_piece_compose n k below (x y : cells n)
    (matching : planar_piece_matches n k x y) : cells n :=
  (fst x, nu_compose K n k below (snd x) (snd y) (proj2 matching)).

Lemma planar_piece_matches_iff n k (x y : cells n) :
  planar_piece_matches n k x y <->
  piece_cell_equal D S typed g bound k (planar_piece_face n k true x)
    (planar_piece_face n k false y).
Proof. reflexivity. Qed.

Lemma planar_piece_face_row n k side (x : cells n) i s :
  read k (planar_piece_face n k side x) i s =
    match Nat.compare i k with
    | Lt => read n x i s
    | Datatypes.Eq => read n x k side
    | Gt => []
    end.
Proof.
  unfold semantic_piece_row, planar_piece_face, nu_face, face.
  cbn [fst snd proj1_sig]. now destruct (Nat.compare i k).
Qed.

Lemma planar_piece_identity_row n (x : cells n) i side :
  read (Datatypes.S n) (planar_piece_identity n x) i side = read n x i side.
Proof. reflexivity. Qed.

Lemma planar_piece_compose_row n k below (x y : cells n) matching i side :
  read n (planar_piece_compose n k below x y matching) i side =
    match Nat.compare i k with
    | Lt => read n x i side
    | Datatypes.Eq => if side then read n y k true else read n x k false
    | Gt => read n x i side ++ read n y i side
    end.
Proof.
  destruct x as [c x], y as [d y].
  pose proof (proj1 matching) as same. change (c = d) in same. subst d.
  unfold planar_piece_compose, semantic_piece_row, nu_compose, compose.
  cbn [fst snd proj1_sig]. destruct (Nat.compare i k); [now destruct side|reflexivity|].
  unfold piece_basis_chain. apply map_app.
Qed.

Lemma semantic_rows_respect_piece_equal n (x y : cells n) :
  piece_cell_equal D S typed g bound n x y ->
  forall i side, Permutation (read n x i side) (read n y i side).
Proof.
  destruct x as [c x], y as [d y]. intros [same rows] i side.
  change (c = d) in same. subst d. apply Permutation_map.
  apply (proj1 (positive_chain_equiv (piece_basis_eq_dec D S typed g) _ _)).
  intro test. exact (rows i side test).
Qed.
End PieceOperations.

Section Action.
Context (D E : look) (T U S V : tree)
  (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Context (v : nat -> list gcell).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).
Local Abbreviation read' := (semantic_piece_row E U V target cut' g bound').
Local Abbreviation typed' := (proj1 (connected_subtree_properties E U V cut') target).

Definition planar_piece_action n (x : cells n) (y : cells' n) : Prop :=
  forall i side, Permutation (read' n y i side) (flat_map (image v) (read n x i side)).

Lemma planar_piece_action_faces n k side (x : cells n) (y : cells' n) :
  planar_piece_action n x y ->
  planar_piece_action k (planar_piece_face D T S ambient cut g bound n k side x)
    (planar_piece_face E U V target cut' g bound' n k side y).
Proof.
  intros acts i s. rewrite !planar_piece_face_row.
  destruct (Nat.compare i k); try apply acts. reflexivity.
Qed.

Lemma planar_piece_action_identities n (x : cells n) (y : cells' n) :
  planar_piece_action n x y ->
  planar_piece_action (Datatypes.S n) (planar_piece_identity D T S ambient cut g bound n x)
    (planar_piece_identity E U V target cut' g bound' n y).
Proof. exact (fun acts => acts). Qed.

Lemma planar_piece_action_extensional n (x x' : cells n) (y y' : cells' n) :
  piece_cell_equal D S (proj1 (connected_subtree_properties D T S cut) ambient) g bound n x x' ->
  piece_cell_equal E V typed' g bound' n y y' ->
  planar_piece_action n x y -> planar_piece_action n x' y'.
Proof.
  intros xsame ysame acts i side.
  transitivity (read' n y i side); [symmetry; now apply semantic_rows_respect_piece_equal|].
  transitivity (flat_map (image v) (read n x i side)); [apply acts|].
  apply Permutation_flat_map. now apply semantic_rows_respect_piece_equal.
Qed.

Context (ys : list nat) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys).

Lemma planar_piece_action_single_valued n (x : cells n) (y z : cells' n) :
  planar_piece_action n x y -> planar_piece_action n x z ->
  piece_cell_equal E V typed' g bound' n y z.
Proof.
  intros first second.
  apply (semantic_piece_rows_determine_cell E U V target cut' ys names' distinct').
  intros i side. etransitivity; [apply first|symmetry; apply second].
Qed.

Lemma planar_piece_action_matching n k (x z : cells n) (y w : cells' n) :
  planar_piece_action n x y -> planar_piece_action n z w ->
  planar_piece_matches D T S ambient cut g bound n k x z ->
  planar_piece_matches E U V target cut' g bound' n k y w.
Proof.
  intros first second matching. apply planar_piece_matches_iff.
  eapply planar_piece_action_single_valued.
  - apply planar_piece_action_faces, first.
  - intros i side. pose proof (planar_piece_action_faces n k false z w second i side) as acted.
    etransitivity; [exact acted|]. apply Permutation_flat_map.
    symmetry. apply semantic_rows_respect_piece_equal.
    now apply planar_piece_matches_iff.
Qed.

Lemma planar_piece_action_composition n k below (x z : cells n) (y w : cells' n)
    (source_match : planar_piece_matches D T S ambient cut g bound n k x z)
    (target_match : planar_piece_matches E U V target cut' g bound' n k y w) :
  planar_piece_action n x y -> planar_piece_action n z w ->
  planar_piece_action n (planar_piece_compose D T S ambient cut g bound n k below x z source_match)
    (planar_piece_compose E U V target cut' g bound' n k below y w target_match).
Proof.
  intros first second i side. rewrite !planar_piece_compose_row.
  destruct (Nat.compare i k); [destruct side; auto|apply first|].
  rewrite flat_map_app. now apply Permutation_app.
Qed.
End Action.

Lemma semantic_piece_row_is_formed D T S ambient cut xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs) g bound n
    (x : connected_piece_cells D T ambient S cut g bound n) i side :
  Forall (fun G => piece D xs G (tree_inputs S) (root S))
    (semantic_piece_row D T S ambient cut g bound n x i side).
Proof.
  pose proof (PlanarImageRows.semantic_row_relation D T S ambient cut xs names distinct g bound n x i side)
    as related.
  induction related as [|a G bs zs represented tail IH]; [constructor|].
  constructor; [|exact IH].
  apply (proj1 (proj2 (connected_piece_generator_realization D xs T S ambient
    (proj1 (connected_subtree_properties D T S cut) ambient) g G names distinct cut)
    ltac:(now exists (fst x), a))).
Qed.

Theorem planar_piece_action_successive D E F T U W S V P
    (ambient : planar D T) (middle : planar E U) (target : planar F W)
    (cut : connected_subtree S T) (cut' : connected_subtree V U) (cut'' : connected_subtree P W)
    xs ys zs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    g bound bound' bound'' rho sigma v w n
    (x : connected_piece_cells D T ambient S cut g bound n)
    (y : connected_piece_cells E U middle V cut' g bound' n)
    (z : connected_piece_cells F W target P cut'' g bound'' n) :
  generator_image_assignment D xs E ys rho v ->
  generator_image_assignment E ys F zs sigma w ->
  planar_piece_action D E T U S V ambient middle cut cut' g bound bound' v n x y ->
  planar_piece_action E F U W V P middle target cut' cut'' g bound' bound'' w n y z ->
  planar_piece_action D F T W S P ambient target cut cut'' g bound bound''
    (compose_image_assignment w v) n x z.
Proof.
  intros first second maps_first maps_second i side.
  transitivity (flat_map (image w) (semantic_piece_row E U V middle cut' g bound' n y i side)).
  - apply maps_second.
  - transitivity (flat_map (image w) (flat_map (image v)
      (semantic_piece_row D T S ambient cut g bound n x i side))).
    + apply Permutation_flat_map, maps_first.
    + apply (image_compose_piece_chain D E F xs ys zs rho sigma v w (tree_inputs S) (root S));
      [exists T; now split|exact first|exact second|].
      now apply (semantic_piece_row_is_formed D T S ambient cut xs names distinct g bound n).
Qed.

Definition identity_on_declarations D xs v : Prop :=
  (forall X, In X xs -> D X = star -> v X = [GE X]) /\
  (forall c ins out, In c xs -> base_of (view (D c)) = Some (map var ins, var out) ->
    all_to (D c) -> v c = [GN c (map GE ins)]).

Local Fixpoint graft_children (Gs Ks : list gcell) : list gcell * list gcell :=
  match Gs with
  | [] => ([], Ks)
  | G :: Gs =>
      let '(G', Ks') := graft G Ks in
      let '(Gs', Ks'') := graft_children Gs Ks' in
      (G' :: Gs', Ks'')
  end.

Local Lemma graft_edge_children args names rest :
  length names = length args ->
  graft_children (map GE names) (args ++ rest) = (args, rest).
Proof.
  revert args rest. induction names as [|X names IH]; intros [|G args] rest same; try discriminate.
  - reflexivity.
  - cbn [map app graft_children graft]. rewrite IH by now injection same. reflexivity.
Qed.

Local Definition image_arguments v Gs :=
  fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]] (map (image v) Gs).

Lemma identity_image_piece D xs v :
  identity_on_declarations D xs v ->
  (forall G ins out, piece D xs G ins out -> image v G = [G]) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> image_arguments v Gs = [Gs]).
Proof.
  intros [objects generators]. apply piece_pieces_ind.
  - intros X known object. exact (objects X known object).
  - intros c ins out Gs leaves known output base directed children IH.
    change (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_arguments v Gs))
      (v c) = [GN c Gs]).
    rewrite (generators c ins out known base directed), IH.
    cbn [flat_map map app]. f_equal.
    change (fst (let '(Gs', Ks') := graft_children (map GE ins) Gs in (GN c Gs', Ks')) = GN c Gs).
    assert (width : length ins = length Gs).
    { rewrite <- (PlanarCellImage.forest_length D xs Gs leaves ins children).
      reflexivity. }
    pose proof (graft_edge_children Gs ins [] width) as grafted.
    rewrite app_nil_r in grafted. now rewrite grafted.
  - reflexivity.
  - intros G Gs ins ins' X Xs head IH_head tail IH_tail.
    change (flat_map (fun K => map (cons K) (image_arguments v Gs)) (image v G) = [G :: Gs]).
    now rewrite IH_head, IH_tail.
Qed.

Theorem planar_piece_action_assignment_identity D T S (ambient : planar D T)
    (cut : connected_subtree S T) xs (names : Permutation (tree_vars T) xs)
    (distinct : NoDup xs) g bound v n (x : connected_piece_cells D T ambient S cut g bound n) :
  identity_on_declarations D xs v ->
  planar_piece_action D D T T S S ambient ambient cut cut g bound bound v n x x.
Proof.
  intros identity i side.
  pose proof (semantic_piece_row_is_formed D T S ambient cut xs names distinct g bound n x i side)
    as formed.
  induction formed as [|G gs piece_G tail IH]; [reflexivity|].
  cbn [flat_map].
  rewrite (proj1 (identity_image_piece D xs v identity) _ _ _ piece_G).
  now constructor.
Qed.

Theorem local_name_image_boundary_composite D E F xs ys zs rho sigma v w :
  pasting D xs ->
  generator_image_assignment D xs E ys rho v ->
  generator_image_assignment E ys F zs sigma w ->
  (forall c, In c xs -> local_name_image_boundary D E v c) ->
  (forall c, In c ys -> local_name_image_boundary E F w c) ->
  forall c, In c xs -> local_name_image_boundary D F (compose_image_assignment w v) c.
Proof.
  intros pasted first second first_boundary second_boundary c declared test.
  assert (boundaries : Forall (image_generator_boundary E F w) (v c)).
  { destruct (pasting_lookup_classification D xs pasted c declared)
      as [object|(ins & out & base & directed)].
    - destruct (generator_object_image D xs E ys rho v first c declared object)
        as (known & typed & ->).
      constructor; [|constructor].
      eapply (image_piece_boundary E F ys zs sigma w second second_boundary _ [rho c] (rho c) 0 0).
      + now constructor.
      + exact I.
    - pose proof (generator_chain_image D xs E ys rho v first c ins out declared base directed) as chain.
      eapply Forall_impl; [|exact chain]. intros G [formed [_ gap]].
      eapply (image_piece_boundary E F ys zs sigma w second second_boundary); eassumption. }
  unfold compose_image_assignment at 1.
  rewrite (image_chain_boundary E F w (v c) boundaries test).
  unfold extend_image. rewrite evaluate_extend.
  rewrite (first_boundary c declared).
  unfold local_name_image_boundary.
  rewrite !evaluate_extend. apply evaluate_agree.
  intros a coefficient present. unfold compose_image_assignment.
  symmetry. apply evaluate_image_chain.
Qed.

Definition planar_identity_assignment (D : look) (c : nat) : list gcell :=
  match base_of (view (D c)) with
  | None => [GE c]
  | Some (ins, _) =>
      match Decide.names ins with
      | Some names => [GN c (map GE names)]
      | None => []
      end
  end.

Lemma planar_identity_on_declarations D xs :
  identity_on_declarations D xs (planar_identity_assignment D).
Proof.
  split.
  - intros X _ object. unfold planar_identity_assignment. now rewrite object.
  - intros c ins out _ base _. unfold planar_identity_assignment.
    now rewrite base, names_vars.
Qed.

Theorem planar_piece_action_identity D T S (ambient : planar D T)
    (cut : connected_subtree S T) xs (names : Permutation (tree_vars T) xs)
    (distinct : NoDup xs) g bound n (x : connected_piece_cells D T ambient S cut g bound n) :
  planar_piece_action D D T T S S ambient ambient cut cut g bound bound
    (planar_identity_assignment D) n x x.
Proof.
  apply (planar_piece_action_assignment_identity D T S ambient cut xs names distinct).
  apply planar_identity_on_declarations.
Qed.
