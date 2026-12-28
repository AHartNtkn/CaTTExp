(* The kernel and tensor boundaries pair their occurrences in a fixed component. *)
From Stdlib Require Import ZArith.BinInt setoid_ring.ZArithRing.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex PlanarPieces.
From CaTTExp.Facts Require Import BoundarySlots BoundaryWord BoundaryRelabel
  BoundaryCoordinates PastingOrder GeneratorWord PieceGapLabels GeneratorGapUniqueness.
Import ListNotations.

Local Lemma changed_here label Y next : label_change label Y next Y = next.
Proof. unfold label_change. now rewrite Nat.eqb_refl. Qed.

Local Lemma changed_elsewhere label Y next Z :
  Z <> Y -> label_change label Y next Z = label Z.
Proof. intros different. apply Nat.eqb_neq in different. unfold label_change. now rewrite different. Qed.

Local Lemma distinct_keys {A} (key : A -> nat) entries a b :
  NoDup (map key entries) -> In a entries -> In b entries -> key a = key b -> a = b.
Proof.
  induction entries as [|v entries IH]; [contradiction|].
  intros distinct ina inb equal. inversion distinct as [|? ? absent tail]; subst.
  destruct ina as [<-|ina], inb as [<-|inb]; [reflexivity| | |now apply IH].
  - exfalso. apply absent. rewrite equal. now apply in_map.
  - exfalso. apply absent. rewrite <- equal. now apply in_map.
Qed.

Local Lemma distinct_keys_filter {A} (key : A -> nat) keep entries :
  NoDup (map key entries) -> NoDup (map key (filter keep entries)).
Proof.
  induction entries as [|v entries IH]; [now constructor|].
  intros distinct. inversion distinct as [|? ? absent tail]; subst.
  cbn [filter]. destruct (keep v); [|now apply IH].
  cbn [map]. constructor; [|now apply IH].
  intros inside. apply absent. apply in_map_iff in inside as (w & <- & kept).
  apply filter_In in kept as [inside _]. now apply in_map.
Qed.

Local Lemma active_roots_nodup T g :
  NoDup (tree_vars T) -> NoDup (map root (gap_factors T g)).
Proof.
  intros distinct. unfold gap_factors. rewrite map_map.
  apply distinct_keys_filter. now apply gap_roots_nodup.
Qed.

Local Lemma active_word_changes D T (typed : planar D T) g label :
  vertex_assignment T label -> assignment_gap D T g label ->
  word_changes D label false (vertex_word T) =
  word_changes D label false (gap_factors T g).
Proof.
  intros assigned fits. unfold vertex_word, gap_factors.
  rewrite <- (gap_vertices_exact 0 (input_word T)) at 1. fold (gap_vertices T).
  apply word_changes_filter. intros [i V] present inactive.
  exact (inactive_vertex_degree D T typed g label i V assigned fits present inactive).
Qed.

Local Lemma change_outside_word label Y next vs :
  ~ In Y (map root vs) ->
  map (fun V => label_change label Y next (root V)) vs = map (fun V => label (root V)) vs.
Proof.
  intros absent. apply map_ext_in. intros V present. apply changed_elsewhere.
  intros same. apply absent. rewrite <- same. now apply in_map.
Qed.

Local Definition changed_coordinates label vs (change : signed_change) :=
  let '(s,Y,next) := change in
  (map (fun V => label_change label Y next (root V)) vs, boundary_coefficient s).

Local Lemma word_changes_coordinates D label vs negative :
  NoDup (map root vs) ->
  map (changed_coordinates label vs) (word_changes D label negative vs) =
  coordinate_boundary D negative (map (fun V => label (root V)) vs).
Proof.
  revert negative. induction vs as [|V vs IH]; intros negative distinct; [reflexivity|].
  inversion distinct as [|? ? absent tail]; subst.
  cbn [word_changes map coordinate_boundary]. rewrite map_app, map_map. f_equal.
  - apply map_ext. intros [s next]. cbn [changed_coordinates map].
    now rewrite changed_here, change_outside_word.
  - rewrite <- IH by exact tail. rewrite map_map.
    apply map_ext_in. intros [[s Y] next] occurs. cbn [changed_coordinates map].
    apply word_changes_roots in occurs.
    rewrite changed_elsewhere; [reflexivity|]. intro same. now apply absent; rewrite same.
Qed.

Local Lemma change_origin D label vs negative s Y next :
  In (s,Y,next) (word_changes D label negative vs) ->
  exists V k, In V vs /\ root V = Y /\ In (k,next) (name_boundary D (label Y)).
Proof.
  revert negative. induction vs as [|V vs IH]; intros negative changes; [contradiction|].
  cbn [word_changes] in changes. apply in_app_or in changes as [head|tail].
  - apply in_map_iff in head as ((k,c) & same & inside). injection same as _ <- <-.
    exists V, k. repeat split; assumption || now left.
  - destruct (IH _ tail) as (W & k & inside & at_root & face).
    exists W, k. repeat split; assumption || now right.
Qed.

Local Lemma change_name_valid D V label k next :
  vertex_globular D V -> In (label (root V)) (vertex_variables V) ->
  In (k,next) (name_boundary D (label (root V))) ->
  In next (vertex_variables V).
Proof.
  destruct V as [X|P h Y Ts]; [contradiction|].
  cbn [vertex_globular root vertex_variables]. intros globe assigned face.
  destruct (globular_local_faces _ _ _ _ globe _ assigned)
    as [base|(A & a & b & positive & _ & _ & left & right & _)].
  - unfold name_boundary in face. now rewrite base in face.
  - unfold name_boundary in face. rewrite positive in face.
    destruct face as [same|[same|[]]]; injection same as _ <-; assumption.
Qed.

Local Lemma change_realizes D T (typed : planar D T) g label fixed active s Y next b :
  NoDup (tree_vars T) -> vertex_assignment T label -> assignment_gap D T g label ->
  realizes_piece_labels D T typed g label fixed active ->
  In (s,Y,next) (word_changes D label false (gap_factors T g)) ->
  piece_basis_names D T typed g b =
    map (fun V => label_change label Y next (root V)) (gap_factors T g) ->
  generator_realizes_piece D T typed g (relabel (label_change label Y next) T) fixed b.
Proof.
  intros distinct assigned fits [fixed_names _] occurs names.
  destruct (change_origin _ _ _ _ _ _ _ occurs) as (V & k & active_V & at_root & face).
  subst Y. apply gap_factors_spec in active_V as [positioned _].
  assert (vertex_V : In V (tree_vertices T)).
  { apply (Permutation_in V (word_vertices_exact T)). exact (gap_vertex_word T g V positioned). }
  assert (valid_next : In next (vertex_variables V)).
  { eapply change_name_valid; [|exact (assigned V vertex_V)|exact face].
    exact (gap_vertex_typed D T g V typed positioned). }
  assert (same_position : forall i W, In (i,W) (gap_vertices T) ->
    root W = root V -> (i,W) = (g,V)).
  { intros i W inside same. eapply (distinct_keys (fun iv : nat * tree => root (snd iv)) (gap_vertices T));
      [now apply gap_roots_nodup|exact inside|exact positioned|exact same]. }
  exists (label_change label (root V) next). split.
  - intros W vertex_W. destruct (Nat.eq_dec (root W) (root V)) as [same|different].
    + pose proof (distinct_keys root (tree_vertices T) W V
        (vertex_roots_nodup T distinct) vertex_W vertex_V same) as ->.
      now rewrite changed_here.
    + now rewrite changed_elsewhere; [apply assigned|].
  - split.
    + intros i W positioned_W. destruct (Nat.eq_dec (root W) (root V)) as [same|different].
      * left. now injection (same_position i W positioned_W same).
      * rewrite changed_elsewhere by exact different. now apply fits.
    + split; [|reflexivity]. split; [|exact names].
      rewrite fixed_names. apply map_ext_in. intros W fixed_W. symmetry. apply changed_elsewhere.
      intros same. apply gap_fixed_spec in fixed_W as (i & positioned_W & _ & outside).
      apply outside. now injection (same_position i W positioned_W same).
Qed.

Local Lemma match_projection {A B C E} (f : A -> C) (h : B -> C)
    (m : A -> E) (R : E -> B -> Prop) xs ys :
  map f xs = map h ys ->
  (forall x y, In x xs -> f x = h y -> R (m x) y) ->
  Forall2 R (map m xs) ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] same related;
    try discriminate; [constructor|].
  injection same as head tail. constructor; [apply related; [now left|exact head]|].
  apply IH; [exact tail|]. intros x' y' inside equal. apply related; [now right|exact equal].
Qed.

Theorem piece_boundary_occurrences D T (typed : planar D T) g G fixed active :
  NoDup (tree_vars T) ->
  generator_realizes_piece D T typed g G fixed active ->
  exists faces, Permutation (boundary D G) faces /\
    Forall2 (fun '(s,H) '(b,k) =>
      k = boundary_coefficient s /\ generator_realizes_piece D T typed g H fixed b)
      faces (dc_boundary active).
Proof.
  intros distinct (label & assigned & fits & realizes & <-).
  set (changes := word_changes D label false (gap_factors T g)).
  exists (map (apply_change label T) changes). split.
  - unfold changes. rewrite <- (active_word_changes D T typed g label assigned fits).
    apply Permutation_sym. now apply kernel_boundary_word.
  - eapply (match_projection (changed_coordinates label (gap_factors T g))
      (fun '(b,k) => (piece_basis_names D T typed g b,k))).
    + unfold changes. rewrite word_changes_coordinates by now apply active_roots_nodup.
      destruct realizes as [_ active_names]. rewrite <- active_names.
      unfold piece_basis_names, piece_complex.
      rewrite <- tensor_boundary_coordinate with (negative := false).
      apply map_ext. intros [b k]. cbn [boundary_coefficient]. now rewrite Z.mul_1_l.
    + intros [[s Y] next] [b k] member same. cbn [apply_change changed_coordinates] in *.
      injection same as names coefficient. split; [symmetry; exact coefficient|].
      apply (change_realizes D T typed g label fixed active s Y next b distinct assigned fits realizes member).
      symmetry. exact names.
Qed.
