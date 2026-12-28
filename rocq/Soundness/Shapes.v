(* The cube category of theorem-r-proof.md, §1. A word lists the output
   coordinates of a map in one kind of interval. An output is either a
   fixed end or a retained input. Retained inputs occur in increasing
   order. The two kinds of interval have independent words. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia Logic.Eqdep_dec.
Import ListNotations.

Inductive Coordinate : Type :=
| FixedEnd (positive : bool)
| Retained (index : nat).

Definition substitute_coordinate (input : list Coordinate) (c : Coordinate) :
  Coordinate :=
  match c with
  | FixedEnd e => FixedEnd e
  | Retained i => nth i input (FixedEnd false)
  end.

Definition compose_words (outer inner : list Coordinate) : list Coordinate :=
  map (substitute_coordinate inner) outer.

Definition coordinate_bound (n : nat) (c : Coordinate) : bool :=
  match c with
  | FixedEnd _ => true
  | Retained i => i <? n
  end.

Definition coordinate_before (c d : Coordinate) : bool :=
  match c, d with
  | Retained i, Retained j => i <? j
  | _, _ => true
  end.

Fixpoint coordinates_ordered (word : list Coordinate) : bool :=
  match word with
  | [] => true
  | c :: tail =>
      forallb (coordinate_before c) tail && coordinates_ordered tail
  end.

Definition word_valid (n m : nat) (word : list Coordinate) : bool :=
  (length word =? m) && forallb (coordinate_bound n) word &&
  coordinates_ordered word.

Record CoordinateMap (n m : nat) : Type := {
  coordinate_word : list Coordinate;
  coordinate_valid : word_valid n m coordinate_word = true;
}.

Arguments coordinate_word {_ _} _.
Arguments coordinate_valid {_ _} _.

Lemma coordinate_map_ext {n m} (f g : CoordinateMap n m) :
  coordinate_word f = coordinate_word g -> f = g.
Proof.
  destruct f as [f hf], g as [g hg]; cbn. intros ->.
  f_equal. apply UIP_dec. decide equality.
Qed.

Lemma nth_error_map_at {A B} (f : A -> B) l i (b : B) :
  nth_error (map f l) i = Some b <->
  exists a, nth_error l i = Some a /\ f a = b.
Proof.
  rewrite nth_error_map. destruct (nth_error l i); cbn; split;
    intros H; try discriminate.
  - inversion H. eauto.
  - destruct H as [a' [[= <-] ->]]. reflexivity.
  - destruct H as [? [H _]]. discriminate.
Qed.

Lemma coordinate_bounds_spec n word :
  forallb (coordinate_bound n) word = true <->
  forall p i, nth_error word p = Some (Retained i) -> i < n.
Proof.
  rewrite forallb_forall. split.
  - intros H p i at_i. apply Nat.ltb_lt. change (coordinate_bound n (Retained i) = true). apply H.
    now apply nth_error_In in at_i.
  - intros H [e | i] inside; cbn; [reflexivity|].
    apply In_nth_error in inside as [p at_i].
    apply Nat.ltb_lt. eauto.
Qed.

Lemma coordinates_ordered_spec word :
  coordinates_ordered word = true <->
  forall p q i j, p < q ->
    nth_error word p = Some (Retained i) ->
    nth_error word q = Some (Retained j) ->
    i < j.
Proof.
  induction word as [| c word IH].
  - split; [| reflexivity].
    intros _ [|p] q i j pq at_i; discriminate.
  - cbn. rewrite andb_true_iff, forallb_forall, IH. split.
    + intros [head tail] [|p] [|q] i j pq at_i at_j; try lia; cbn in *.
      * injection at_i as ->. apply Nat.ltb_lt.
        change (coordinate_before (Retained i) (Retained j) = true). apply head. eapply nth_error_In. exact at_j.
      * apply (tail p q i j); [lia|exact at_i|exact at_j].
    + intros H. split.
      * intros d inside. destruct c as [e|i], d as [e'|j];
          cbn; try reflexivity.
        apply In_nth_error in inside as [q at_j]. apply Nat.ltb_lt.
        specialize (H 0 (S q) i j). cbn in H. apply H; [lia|reflexivity|exact at_j].
      * intros p q i j pq at_i at_j.
        specialize (H (S p) (S q) i j). cbn in H. apply H; [lia|exact at_i|exact at_j].
Qed.

Lemma word_valid_spec n m word :
  word_valid n m word = true <->
  length word = m /\
  (forall p i, nth_error word p = Some (Retained i) -> i < n) /\
  (forall p q i j, p < q ->
    nth_error word p = Some (Retained i) ->
    nth_error word q = Some (Retained j) ->
    i < j).
Proof.
  unfold word_valid. rewrite !andb_true_iff, Nat.eqb_eq,
    coordinate_bounds_spec, coordinates_ordered_spec. tauto.
Qed.

Lemma coordinate_length {n m} (f : CoordinateMap n m) :
  length (coordinate_word f) = m.
Proof. exact (proj1 (proj1 (word_valid_spec _ _ _) (coordinate_valid f))). Qed.

Lemma coordinate_index {n m} (f : CoordinateMap n m) p i :
  nth_error (coordinate_word f) p = Some (Retained i) -> i < n.
Proof.
  exact (proj1 (proj2 (proj1 (word_valid_spec _ _ _) (coordinate_valid f))) p i).
Qed.

Lemma coordinate_order {n m} (f : CoordinateMap n m) p q i j :
  p < q ->
  nth_error (coordinate_word f) p = Some (Retained i) ->
  nth_error (coordinate_word f) q = Some (Retained j) ->
  i < j.
Proof.
  exact (proj2 (proj2 (proj1 (word_valid_spec _ _ _) (coordinate_valid f))) p q i j).
Qed.

Definition identity_word (n : nat) : list Coordinate := map Retained (seq 0 n).

Lemma identity_word_at n p :
  p < n -> nth_error (identity_word n) p = Some (Retained p).
Proof.
  intros lt. unfold identity_word. rewrite nth_error_map.
  assert (H : nth_error (seq 0 n) p = Some p).
  { rewrite <- (@seq_nth n 0 p 0 lt) at 2.
    apply nth_error_nth'. now rewrite length_seq. }
  now rewrite H.
Qed.

Lemma identity_word_index n p i :
  nth_error (identity_word n) p = Some (Retained i) -> i = p /\ p < n.
Proof.
  intros at_i.
  assert (lt : p < n).
  { rewrite <- (length_seq n 0), <- (length_map Retained).
    apply nth_error_Some. unfold identity_word in at_i. congruence. }
  rewrite identity_word_at in at_i by exact lt. split; [congruence|exact lt].
Qed.

Definition coordinate_id n : CoordinateMap n n.
Proof.
  refine {| coordinate_word := identity_word n |}. apply word_valid_spec.
  split; [unfold identity_word; now rewrite length_map, length_seq|]. split.
  - intros p i at_i. apply identity_word_index in at_i as [-> ?]. assumption.
  - intros p q i j pq at_i at_j. apply identity_word_index in at_i as [-> _].
    apply identity_word_index in at_j as [-> _]. exact pq.
Defined.

Lemma substitute_retained {n m} (f : CoordinateMap n m) i :
  i < m ->
  nth_error (coordinate_word f) i =
    Some (substitute_coordinate (coordinate_word f) (Retained i)).
Proof.
  intros lt. cbn. apply nth_error_nth'. now rewrite coordinate_length.
Qed.

Definition coordinate_comp {n m k} (g : CoordinateMap m k)
  (f : CoordinateMap n m) : CoordinateMap n k.
Proof.
  refine {| coordinate_word := compose_words (coordinate_word g) (coordinate_word f) |}.
  apply word_valid_spec. unfold compose_words.
  split; [now rewrite length_map, coordinate_length|]. split.
  - intros p i at_i. apply nth_error_map_at in at_i as [[e|r] [at_r res]];
      [discriminate|].
    apply (coordinate_index f r). rewrite substitute_retained by
      (eapply coordinate_index; exact at_r). now rewrite res.
  - intros p q i j pq at_i at_j.
    apply nth_error_map_at in at_i as [[e|r] [at_r eq_i]]; [discriminate|].
    apply nth_error_map_at in at_j as [[e|s] [at_s eq_j]]; [discriminate|].
    apply (coordinate_order f r s).
    + eapply coordinate_order; eassumption.
    + rewrite substitute_retained by (eapply coordinate_index; exact at_r).
      now rewrite eq_i.
    + rewrite substitute_retained by (eapply coordinate_index; exact at_s).
      now rewrite eq_j.
Defined.

Lemma substitute_identity n c :
  coordinate_bound n c = true ->
  substitute_coordinate (identity_word n) c = c.
Proof.
  destruct c as [e|i]; [reflexivity|]. cbn. intros lt. apply Nat.ltb_lt in lt.
  exact (@nth_error_nth _ _ _ _ (FixedEnd false) (identity_word_at n i lt)).
Qed.

Lemma coordinate_comp_id_right {n m} (f : CoordinateMap n m) :
  coordinate_comp f (coordinate_id n) = f.
Proof.
  apply coordinate_map_ext. cbn. unfold compose_words.
  rewrite <- (map_id (coordinate_word f)) at 2. apply map_ext_in.
  intros c inside. apply substitute_identity.
  pose proof (coordinate_valid f) as H. unfold word_valid in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. now apply H.
Qed.

Lemma coordinate_comp_id_left {n m} (f : CoordinateMap n m) :
  coordinate_comp (coordinate_id m) f = f.
Proof.
  apply coordinate_map_ext. apply nth_error_ext. intro i.
  change (nth_error (compose_words (identity_word m) (coordinate_word f)) i =
    nth_error (coordinate_word f) i).
  destruct (Nat.lt_ge_cases i m) as [lt | ge].
  - unfold compose_words. rewrite nth_error_map, identity_word_at by exact lt.
    symmetry. now apply substitute_retained.
  - assert (H : nth_error (identity_word m) i = None).
    { apply nth_error_None. unfold identity_word. now rewrite length_map, length_seq. }
    unfold compose_words. rewrite nth_error_map, H. symmetry.
    apply nth_error_None. now rewrite coordinate_length.
Qed.

Lemma coordinate_comp_assoc {n m k l} (h : CoordinateMap k l)
  (g : CoordinateMap m k) (f : CoordinateMap n m) :
  coordinate_comp h (coordinate_comp g f) =
  coordinate_comp (coordinate_comp h g) f.
Proof.
  apply coordinate_map_ext. cbn. unfold compose_words.
  rewrite map_map. apply map_ext_in. intros [e|i] inside; [reflexivity|].
  apply In_nth_error in inside as [p at_i].
  pose proof (coordinate_index h p i at_i) as lt.
  change (nth i (map (substitute_coordinate (coordinate_word f)) (coordinate_word g))
            (FixedEnd false) =
    substitute_coordinate (coordinate_word f) (nth i (coordinate_word g) (FixedEnd false))).
  exact (@map_nth _ _ (substitute_coordinate (coordinate_word f))
    (coordinate_word g) (FixedEnd false) i).
Qed.

Record Shape : Type := {
  span_count : nat;
  interval_count : nat;
}.

Definition point_shape := {| span_count := 0; interval_count := 0 |}.
Definition shape_degree (J : Shape) : nat := span_count J + interval_count J.

Record ShapeMap (J K : Shape) : Type := {
  span_coordinates : CoordinateMap (span_count J) (span_count K);
  interval_coordinates : CoordinateMap (interval_count J) (interval_count K);
}.

Arguments span_coordinates {_ _} _.
Arguments interval_coordinates {_ _} _.

Lemma shape_map_ext {J K} (f g : ShapeMap J K) :
  span_coordinates f = span_coordinates g ->
  interval_coordinates f = interval_coordinates g -> f = g.
Proof. destruct f, g; cbn. now intros -> ->. Qed.

Definition shape_id J : ShapeMap J J :=
  {| span_coordinates := coordinate_id (span_count J);
     interval_coordinates := coordinate_id (interval_count J) |}.

Definition shape_comp {J K L} (g : ShapeMap K L) (f : ShapeMap J K) : ShapeMap J L :=
  {| span_coordinates := coordinate_comp (span_coordinates g) (span_coordinates f);
     interval_coordinates := coordinate_comp (interval_coordinates g) (interval_coordinates f) |}.

Lemma shape_comp_id_right {J K} (f : ShapeMap J K) :
  shape_comp f (shape_id J) = f.
Proof. apply shape_map_ext; apply coordinate_comp_id_right. Qed.

Lemma shape_comp_id_left {J K} (f : ShapeMap J K) :
  shape_comp (shape_id K) f = f.
Proof. apply shape_map_ext; apply coordinate_comp_id_left. Qed.

Lemma shape_comp_assoc {J K L M} (h : ShapeMap L M) (g : ShapeMap K L)
  (f : ShapeMap J K) :
  shape_comp h (shape_comp g f) = shape_comp (shape_comp h g) f.
Proof. apply shape_map_ext; apply coordinate_comp_assoc. Qed.

(* The intermediate cube has exactly the coordinates retained by the map. *)
Fixpoint retained_indices (word : list Coordinate) : list nat :=
  match word with
  | [] => []
  | FixedEnd _ :: tail => retained_indices tail
  | Retained i :: tail => i :: retained_indices tail
  end.

Fixpoint end_pattern (word : list Coordinate) : list (option bool) :=
  match word with
  | [] => []
  | FixedEnd e :: tail => Some e :: end_pattern tail
  | Retained _ :: tail => None :: end_pattern tail
  end.

Fixpoint reindex_word (start : nat) (word : list Coordinate) : list Coordinate :=
  match word with
  | [] => []
  | FixedEnd e :: tail => FixedEnd e :: reindex_word start tail
  | Retained _ :: tail => Retained start :: reindex_word (S start) tail
  end.

Lemma word_ext_indices_pattern left right :
  retained_indices left = retained_indices right ->
  end_pattern left = end_pattern right ->
  left = right.
Proof.
  revert right. induction left as [| [e|i] left IH];
    intros [| [e'|i'] right] indices pattern; cbn in *; try discriminate.
  - reflexivity.
  - injection pattern as <- pattern. now rewrite (IH right indices pattern).
  - injection indices as <- indices. injection pattern as pattern.
    now rewrite (IH right indices pattern).
Qed.

Lemma bounds_projected_word n word :
  forallb (coordinate_bound n) (map Retained (retained_indices word)) =
  forallb (coordinate_bound n) word.
Proof. induction word as [| [e|i] word IH]; cbn; now rewrite ?IH. Qed.

Lemma before_projected_word c word :
  forallb (coordinate_before c) (map Retained (retained_indices word)) =
  forallb (coordinate_before c) word.
Proof.
  destruct c; induction word as [| [e|i] word IH]; cbn; now rewrite ?IH, ?andb_true_l.
Qed.

Lemma ordered_projected_word word :
  coordinates_ordered (map Retained (retained_indices word)) =
  coordinates_ordered word.
Proof.
  induction word as [| [e|i] word IH]; cbn; [reflexivity| |].
  - rewrite IH. assert (H : forallb (coordinate_before (FixedEnd e)) word = true).
    { apply forallb_forall. intros [e' | i] _; reflexivity. } now rewrite H.
  - now rewrite before_projected_word, IH.
Qed.

Lemma valid_projected_word n m word :
  word_valid n m word = true ->
  word_valid n (length (retained_indices word)) (map Retained (retained_indices word)) = true.
Proof.
  unfold word_valid. rewrite length_map, Nat.eqb_refl, bounds_projected_word,
    ordered_projected_word. cbn. rewrite !andb_true_iff. tauto.
Qed.

Lemma reindex_word_length start word :
  length (reindex_word start word) = length word.
Proof.
  revert start. induction word as [| [e|i] word IH]; intro start; cbn;
    now rewrite ?IH.
Qed.

Lemma reindex_word_indices start word :
  retained_indices (reindex_word start word) = seq start (length (retained_indices word)).
Proof.
  revert start. induction word as [| [e|i] word IH]; intro start; cbn;
    now rewrite ?IH.
Qed.

Lemma reindex_word_pattern start word :
  end_pattern (reindex_word start word) = end_pattern word.
Proof.
  revert start. induction word as [| [e|i] word IH]; intro start; cbn;
    now rewrite ?IH.
Qed.

Lemma valid_reindexed_word m word :
  length word = m ->
  word_valid (length (retained_indices word)) m (reindex_word 0 word) = true.
Proof.
  intros len. unfold word_valid. rewrite reindex_word_length, len, Nat.eqb_refl.
  rewrite <- bounds_projected_word, <- ordered_projected_word, reindex_word_indices.
  pose proof (coordinate_valid (coordinate_id (length (retained_indices word)))) as valid.
  unfold word_valid in valid. change (map Retained (seq 0 (length (retained_indices word)))) with
    (identity_word (length (retained_indices word))).
  apply andb_true_iff in valid as [valid ord].
  apply andb_true_iff in valid as [_ bound]. change (coordinate_word (coordinate_id (length (retained_indices word)))) with
    (identity_word (length (retained_indices word))) in bound, ord.
  now rewrite bound, ord.
Qed.

Definition IsCoordinateProjection {n m} (f : CoordinateMap n m) : Prop :=
  coordinate_word f = map Retained (retained_indices (coordinate_word f)).

Definition IsCoordinateFace {n m} (f : CoordinateMap n m) : Prop :=
  retained_indices (coordinate_word f) = seq 0 n.

Definition coordinate_middle {n m} (f : CoordinateMap n m) : nat :=
  length (retained_indices (coordinate_word f)).

Definition coordinate_projection {n m} (f : CoordinateMap n m) :
  CoordinateMap n (coordinate_middle f) :=
  {| coordinate_word := map Retained (retained_indices (coordinate_word f));
     coordinate_valid := valid_projected_word _ _ _ (coordinate_valid f) |}.

Definition coordinate_face {n m} (f : CoordinateMap n m) :
  CoordinateMap (coordinate_middle f) m :=
  {| coordinate_word := reindex_word 0 (coordinate_word f);
     coordinate_valid := valid_reindexed_word _ _ (coordinate_length f) |}.

Lemma indices_of_projection_word indices :
  retained_indices (map Retained indices) = indices.
Proof. induction indices; cbn; now rewrite ?IHindices. Qed.

Lemma coordinate_projection_is_projection {n m} (f : CoordinateMap n m) :
  IsCoordinateProjection (coordinate_projection f).
Proof. unfold IsCoordinateProjection. cbn. now rewrite indices_of_projection_word. Qed.

Lemma coordinate_face_is_face {n m} (f : CoordinateMap n m) :
  IsCoordinateFace (coordinate_face f).
Proof. unfold IsCoordinateFace, coordinate_middle. cbn. apply reindex_word_indices. Qed.

Lemma skipn_next_coordinate i (word : list Coordinate) :
  skipn (S i) word = tl (skipn i word).
Proof. revert word. induction i; intros [|c word]; cbn; rewrite ?skipn_nil; auto. exact (IHi word). Qed.

Lemma nth_coordinate_skipn i (word : list Coordinate) default :
  nth i word default = hd default (skipn i word).
Proof. revert word. induction i; intros [|c word]; cbn; auto. Qed.

Lemma compose_reindexed_word word input start :
  skipn start input = map Retained (retained_indices word) ->
  compose_words (reindex_word start word) input = word.
Proof.
  revert input start. induction word as [| [e|i] word IH];
    intros input start H; [reflexivity| |].
  - cbn. f_equal. now apply IH.
  - cbn. f_equal.
    + now rewrite nth_coordinate_skipn, H.
    + apply IH. now rewrite skipn_next_coordinate, H.
Qed.

Lemma coordinate_factorization {n m} (f : CoordinateMap n m) :
  coordinate_comp (coordinate_face f) (coordinate_projection f) = f.
Proof. apply coordinate_map_ext. cbn. now apply compose_reindexed_word. Qed.

Lemma indices_compose_words outer inner :
  retained_indices (compose_words outer inner) =
  retained_indices (compose_words (map Retained (retained_indices outer)) inner).
Proof.
  induction outer as [| [e|i] outer IH]; cbn; try assumption; [reflexivity|].
  unfold compose_words in IH. destruct (nth i inner (FixedEnd false)); cbn; now rewrite IH.
Qed.

Lemma pattern_compose_projection {n l m} (face : CoordinateMap l m)
  (projection : CoordinateMap n l) :
  IsCoordinateProjection projection ->
  end_pattern (coordinate_word (coordinate_comp face projection)) =
  end_pattern (coordinate_word face).
Proof.
  intros proj. cbn. unfold compose_words.
  assert (bound := coordinate_valid face). unfold word_valid in bound.
  apply andb_true_iff in bound as [bound _].
  apply andb_true_iff in bound as [_ bound]. revert bound.
  induction (coordinate_word face) as [|[e|i] word IH]; cbn; [reflexivity| |].
  - intros H. f_equal. now apply IH.
  - rewrite andb_true_iff. intros [lt tail]. change ((i <? l) = true) in lt.
    apply Nat.ltb_lt in lt.
    assert (cell : exists j, nth i (coordinate_word projection) (FixedEnd false) = Retained j).
    { pose proof (coordinate_length projection) as len.
      unfold IsCoordinateProjection in proj. rewrite proj in len at 1.
      rewrite length_map in len. rewrite proj.
      rewrite <- len in lt.
      exists (nth i (retained_indices (coordinate_word projection)) 0).
      apply nth_error_nth. rewrite nth_error_map.
      rewrite (nth_error_nth' _ 0 lt).
      reflexivity. }
    destruct cell as [j ->]. cbn. f_equal. now apply IH.
Qed.

Lemma indices_compose_face {n l m} (face : CoordinateMap l m)
  (projection : CoordinateMap n l) :
  IsCoordinateFace face ->
  retained_indices (coordinate_word (coordinate_comp face projection)) =
  retained_indices (coordinate_word projection).
Proof.
  unfold IsCoordinateFace. intro is_face. cbn.
  rewrite indices_compose_words, is_face.
  change (retained_indices (coordinate_word (coordinate_comp (coordinate_id l) projection)) =
    retained_indices (coordinate_word projection)).
  now rewrite coordinate_comp_id_left.
Qed.

Lemma coordinate_factorization_unique {n l m} (p : CoordinateMap n l)
  (d : CoordinateMap l m) (f : CoordinateMap n m) :
  IsCoordinateProjection p -> IsCoordinateFace d -> coordinate_comp d p = f ->
  coordinate_middle f = l /\
  coordinate_word (coordinate_projection f) = coordinate_word p /\
  coordinate_word (coordinate_face f) = coordinate_word d.
Proof.
  intros proj face <-.
  pose proof (indices_compose_face d p face) as indices.
  pose proof (pattern_compose_projection d p proj) as pattern.
  pose proof (coordinate_length p) as len.
  unfold IsCoordinateProjection in proj. rewrite proj in len at 1.
  rewrite length_map in len. split.
  { unfold coordinate_middle. now rewrite indices. }
  split.
  - change (map Retained (retained_indices (coordinate_word (coordinate_comp d p))) =
      coordinate_word p). now rewrite indices, <- proj.
  - apply word_ext_indices_pattern.
    + change (retained_indices (reindex_word 0 (coordinate_word (coordinate_comp d p))) =
        retained_indices (coordinate_word d)).
      rewrite reindex_word_indices, indices, len. symmetry. exact face.
    + change (end_pattern (reindex_word 0 (coordinate_word (coordinate_comp d p))) =
        end_pattern (coordinate_word d)).
      now rewrite reindex_word_pattern.
Qed.

Definition IsShapeProjection {J K} (f : ShapeMap J K) : Prop :=
  IsCoordinateProjection (span_coordinates f) /\
  IsCoordinateProjection (interval_coordinates f).

Definition IsShapeFace {J K} (f : ShapeMap J K) : Prop :=
  IsCoordinateFace (span_coordinates f) /\
  IsCoordinateFace (interval_coordinates f).

Definition shape_middle {J K} (f : ShapeMap J K) : Shape :=
  {| span_count := coordinate_middle (span_coordinates f);
     interval_count := coordinate_middle (interval_coordinates f) |}.

Definition shape_projection {J K} (f : ShapeMap J K) : ShapeMap J (shape_middle f) :=
  Build_ShapeMap J (shape_middle f) (coordinate_projection (span_coordinates f))
    (coordinate_projection (interval_coordinates f)).

Definition shape_face {J K} (f : ShapeMap J K) : ShapeMap (shape_middle f) K :=
  Build_ShapeMap (shape_middle f) K (coordinate_face (span_coordinates f))
    (coordinate_face (interval_coordinates f)).

Lemma shape_projection_is_projection {J K} (f : ShapeMap J K) :
  IsShapeProjection (shape_projection f).
Proof. split; apply coordinate_projection_is_projection. Qed.

Lemma shape_face_is_face {J K} (f : ShapeMap J K) :
  IsShapeFace (shape_face f).
Proof. split; apply coordinate_face_is_face. Qed.

Lemma shape_factorization {J K} (f : ShapeMap J K) :
  shape_comp (shape_face f) (shape_projection f) = f.
Proof. apply shape_map_ext; apply coordinate_factorization. Qed.

Definition transport_shape {J K : Shape} (e : J = K) : ShapeMap J K :=
  match e with eq_refl => shape_id J end.

Lemma shape_factorization_compare J L' L K (e : L' = L)
  (p' : ShapeMap J L') (d' : ShapeMap L' K)
  (p : ShapeMap J L) (d : ShapeMap L K) :
  coordinate_word (span_coordinates p') = coordinate_word (span_coordinates p) ->
  coordinate_word (interval_coordinates p') = coordinate_word (interval_coordinates p) ->
  coordinate_word (span_coordinates d') = coordinate_word (span_coordinates d) ->
  coordinate_word (interval_coordinates d') = coordinate_word (interval_coordinates d) ->
  shape_comp (transport_shape e) p' = p /\ shape_comp d (transport_shape e) = d'.
Proof.
  destruct e. cbn. rewrite shape_comp_id_left, shape_comp_id_right.
  intros ps pi ds di. split.
  - apply shape_map_ext; now apply coordinate_map_ext.
  - symmetry. apply shape_map_ext; now apply coordinate_map_ext.
Qed.

Theorem shape_factorization_unique {J L K} (p : ShapeMap J L)
  (d : ShapeMap L K) (f : ShapeMap J K) :
  IsShapeProjection p -> IsShapeFace d -> shape_comp d p = f ->
  exists e : shape_middle f = L,
    shape_comp (transport_shape e) (shape_projection f) = p /\
    shape_comp d (transport_shape e) = shape_face f.
Proof.
  intros [ps pi] [ds di] eq_f.
  pose proof (f_equal (@span_coordinates J K) eq_f) as eq_fs.
  pose proof (f_equal (@interval_coordinates J K) eq_f) as eq_fi.
  destruct (coordinate_factorization_unique _ _ _ ps ds eq_fs) as [es [eps eds]].
  destruct (coordinate_factorization_unique _ _ _ pi di eq_fi) as [ei [epi edi]].
  assert (e : shape_middle f = L).
  { unfold shape_middle. rewrite es, ei. now destruct L. }
  exists e. now apply shape_factorization_compare.
Qed.

(* Single-coordinate generators. Adding a retained coordinate before both
   words moves an insertion or deletion one place to the right. *)
Definition shift_coordinate (c : Coordinate) : Coordinate :=
  match c with
  | FixedEnd e => FixedEnd e
  | Retained i => Retained (S i)
  end.

Lemma shifted_bound n word :
  forallb (coordinate_bound (S n)) (map shift_coordinate word) =
  forallb (coordinate_bound n) word.
Proof. induction word as [| [e|i] word IH]; cbn; now rewrite ?IH. Qed.

Lemma shifted_before c word :
  forallb (coordinate_before (shift_coordinate c)) (map shift_coordinate word) =
  forallb (coordinate_before c) word.
Proof. induction word as [| [e|i] word IH]; cbn; destruct c; now rewrite ?IH. Qed.

Lemma shifted_order word :
  coordinates_ordered (map shift_coordinate word) = coordinates_ordered word.
Proof. induction word; cbn; now rewrite ?shifted_before, ?IHword. Qed.

Lemma zero_before_shifted word :
  forallb (coordinate_before (Retained 0)) (map shift_coordinate word) = true.
Proof. induction word as [| [e|i] word IH]; cbn; now rewrite ?IH. Qed.

Lemma shifted_word_valid n m word :
  word_valid (S n) m (map shift_coordinate word) = word_valid n m word.
Proof. unfold word_valid. now rewrite length_map, shifted_bound, shifted_order. Qed.

Definition coordinate_lift {n m} (f : CoordinateMap n m) : CoordinateMap (S n) (S m).
Proof.
  refine {| coordinate_word := Retained 0 :: map shift_coordinate (coordinate_word f) |}.
  unfold word_valid. cbn. rewrite length_map, shifted_bound, zero_before_shifted,
    shifted_order.
  apply coordinate_valid.
Defined.

Definition coordinate_delete_first n : CoordinateMap (S n) n.
Proof.
  refine {| coordinate_word := map shift_coordinate (identity_word n) |}.
  rewrite shifted_word_valid. apply (coordinate_valid (coordinate_id n)).
Defined.

Lemma fixed_end_head_valid n m e word :
  word_valid n (S m) (FixedEnd e :: word) = word_valid n m word.
Proof.
  unfold word_valid. cbn.
  assert (H : forallb (coordinate_before (FixedEnd e)) word = true).
  { apply forallb_forall. now intros [e'|i] _. }
  now rewrite H.
Qed.

Definition coordinate_insert_first n (e : bool) : CoordinateMap n (S n).
Proof.
  refine {| coordinate_word := FixedEnd e :: identity_word n |}.
  rewrite fixed_end_head_valid. apply (coordinate_valid (coordinate_id n)).
Defined.

Lemma identity_word_succ n :
  identity_word (S n) = Retained 0 :: map shift_coordinate (identity_word n).
Proof.
  unfold identity_word. cbn. f_equal. rewrite map_map.
  replace (seq 1 n) with (map S (seq 0 n)).
  - now rewrite map_map.
  - apply seq_shift.
Qed.

Lemma coordinate_lift_id n :
  coordinate_lift (coordinate_id n) = coordinate_id (S n).
Proof.
  apply coordinate_map_ext.
  change (Retained 0 :: map shift_coordinate (identity_word n) = identity_word (S n)).
  symmetry. apply identity_word_succ.
Qed.

Lemma coordinate_lift_comp {n m k} (g : CoordinateMap m k) (f : CoordinateMap n m) :
  coordinate_lift (coordinate_comp g f) =
  coordinate_comp (coordinate_lift g) (coordinate_lift f).
Proof.
  apply coordinate_map_ext. cbn. f_equal. unfold compose_words. rewrite !map_map.
  apply map_ext. intros [e|i]; [reflexivity|].
  cbn. symmetry. exact (@map_nth _ _ shift_coordinate (coordinate_word f) (FixedEnd false) i).
Qed.

Inductive CoordinateGenerator : forall n m, CoordinateMap n m -> Prop :=
| delete_first_generator n : CoordinateGenerator (S n) n (coordinate_delete_first n)
| insert_first_generator n e : CoordinateGenerator n (S n) (coordinate_insert_first n e)
| lift_generator n m (f : CoordinateMap n m) :
    CoordinateGenerator n m f -> CoordinateGenerator (S n) (S m) (coordinate_lift f).

Inductive GeneratedCoordinateMap : forall n m, CoordinateMap n m -> Prop :=
| generated_coordinate_identity n : GeneratedCoordinateMap n n (coordinate_id n)
| generated_one_coordinate n m (f : CoordinateMap n m) :
    CoordinateGenerator n m f -> GeneratedCoordinateMap n m f
| generated_coordinate_comp n m k (g : CoordinateMap m k) (f : CoordinateMap n m) :
    GeneratedCoordinateMap m k g -> GeneratedCoordinateMap n m f ->
    GeneratedCoordinateMap n k (coordinate_comp g f).

Lemma generated_coordinate_lift {n m} (f : CoordinateMap n m) :
  GeneratedCoordinateMap n m f ->
  GeneratedCoordinateMap (S n) (S m) (coordinate_lift f).
Proof.
  induction 1.
  - rewrite coordinate_lift_id. constructor.
  - apply generated_one_coordinate. now apply lift_generator.
  - rewrite coordinate_lift_comp. now apply generated_coordinate_comp.
Qed.

Lemma positive_word_unshift word :
  ~ In (Retained 0) word -> exists tail, map shift_coordinate tail = word.
Proof.
  induction word as [|[e|[|i]] word IH]; intro positive.
  - now exists [].
  - assert (H : ~ In (Retained 0) word) by (intro H; apply positive; now right).
    destruct (IH H) as [tail eq]. exists (FixedEnd e :: tail). cbn. now rewrite eq.
  - exfalso. apply positive. now left.
  - assert (H : ~ In (Retained 0) word) by (intro H; apply positive; now right).
    destruct (IH H) as [tail eq]. exists (Retained i :: tail). cbn. now rewrite eq.
Qed.

Lemma unshift_valid n m word :
  word_valid (S n) m (map shift_coordinate word) = true ->
  word_valid n m word = true.
Proof. now rewrite shifted_word_valid. Qed.

Lemma coordinate_delete_first_comp {n m} (f : CoordinateMap n m) :
  coordinate_word (coordinate_comp f (coordinate_delete_first n)) =
  map shift_coordinate (coordinate_word f).
Proof.
  cbn. unfold compose_words. apply map_ext_in. intros [e|i] inside; [reflexivity|].
  apply In_nth_error in inside as [p at_i].
  pose proof (coordinate_index f _ _ at_i) as lt.
  change (nth i (map shift_coordinate (identity_word n)) (shift_coordinate (FixedEnd false)) = Retained (S i)).
  rewrite (@map_nth _ _ shift_coordinate (identity_word n) (FixedEnd false) i).
  now rewrite (@nth_error_nth _ _ _ _ (FixedEnd false) (identity_word_at n i lt)).
Qed.

Lemma coordinate_insert_first_comp {n m} (f : CoordinateMap n m) e :
  coordinate_word (coordinate_comp (coordinate_insert_first m e) f) =
  FixedEnd e :: coordinate_word f.
Proof.
  change (FixedEnd e :: coordinate_word (coordinate_comp (coordinate_id m) f) =
    FixedEnd e :: coordinate_word f).
  now rewrite coordinate_comp_id_left.
Qed.

Lemma no_zero_after_head n m i word :
  word_valid n m (Retained i :: word) = true -> ~ In (Retained 0) word.
Proof.
  intros valid inside. apply word_valid_spec in valid as [_ [_ ordered]].
  apply In_nth_error in inside as [j at_j].
  specialize (ordered 0 (S j) i 0 (Nat.lt_0_succ j) eq_refl at_j). lia.
Qed.

Theorem coordinate_maps_generated n m (f : CoordinateMap n m) :
  GeneratedCoordinateMap n m f.
Proof.
  revert m f. induction n as [|n IHn]; intros m f.
  - induction m as [|m IHm].
    + assert (f = coordinate_id 0) as ->.
      { apply coordinate_map_ext. pose proof (coordinate_length f) as len.
        now destruct (coordinate_word f). }
      constructor.
    + destruct (coordinate_word f) as [|[e|i] word] eqn:word_f.
      * pose proof (coordinate_length f) as len. rewrite word_f in len. discriminate.
      * assert (tail : word_valid 0 m word = true).
        { rewrite <- (fixed_end_head_valid 0 m e). rewrite <- word_f. apply coordinate_valid. }
        pose (g := Build_CoordinateMap 0 m word tail).
        assert (f = coordinate_comp (coordinate_insert_first m e) g) as ->.
        { apply coordinate_map_ext. now rewrite coordinate_insert_first_comp, word_f. }
        apply generated_coordinate_comp.
        -- apply generated_one_coordinate. constructor.
        -- apply IHm.
      * assert (lt : i < 0).
        { apply (coordinate_index f 0 i). now rewrite word_f. }
        lia.
  - induction m as [|m IHm].
    + assert (empty : coordinate_word f = []).
      { pose proof (coordinate_length f) as len. now destruct (coordinate_word f). }
      pose (g := Build_CoordinateMap n 0 [] eq_refl).
      assert (f = coordinate_comp g (coordinate_delete_first n)) as ->.
      { apply coordinate_map_ext. exact empty. }
      apply generated_coordinate_comp.
      * apply IHn.
      * apply generated_one_coordinate. constructor.
    + destruct (coordinate_word f) as [|[e|[|i]] word] eqn:word_f.
      * pose proof (coordinate_length f) as len. rewrite word_f in len. discriminate.
      * assert (tail : word_valid (S n) m word = true).
        { rewrite <- (fixed_end_head_valid (S n) m e). rewrite <- word_f. apply coordinate_valid. }
        pose (g := Build_CoordinateMap (S n) m word tail).
        assert (f = coordinate_comp (coordinate_insert_first m e) g) as ->.
        { apply coordinate_map_ext. now rewrite coordinate_insert_first_comp, word_f. }
        apply generated_coordinate_comp.
        -- apply generated_one_coordinate. constructor.
        -- apply IHm.
      * pose proof (coordinate_valid f) as valid. rewrite word_f in valid.
        destruct (positive_word_unshift word (no_zero_after_head _ _ _ _ valid))
          as [tail <-].
        assert (valid_tail : word_valid n m tail = true).
        { unfold word_valid in valid. cbn in valid. rewrite length_map, shifted_bound,
            zero_before_shifted, shifted_order in valid. exact valid. }
        pose (g := Build_CoordinateMap n m tail valid_tail).
        assert (f = coordinate_lift g) as -> by (apply coordinate_map_ext; exact word_f).
        apply generated_coordinate_lift. apply IHn.
      * pose proof (coordinate_valid f) as valid. rewrite word_f in valid.
        assert (positive : ~ In (Retained 0) (Retained (S i) :: word)).
        { intros [bad|inside]; [discriminate|].
          exact (no_zero_after_head _ _ _ _ valid inside). }
        destruct (positive_word_unshift _ positive) as [tail eq_tail].
        rewrite <- eq_tail in valid. apply unshift_valid in valid.
        pose (g := Build_CoordinateMap n (S m) tail valid).
        assert (f = coordinate_comp g (coordinate_delete_first n)) as ->.
        { apply coordinate_map_ext. rewrite coordinate_delete_first_comp, word_f.
          symmetry. exact eq_tail. }
        apply generated_coordinate_comp.
        -- apply IHn.
        -- apply generated_one_coordinate. constructor.
Qed.

Definition in_span {n m} k (f : CoordinateMap n m) :
  ShapeMap (Build_Shape n k) (Build_Shape m k) :=
  Build_ShapeMap (Build_Shape n k) (Build_Shape m k) f (coordinate_id k).

Definition in_interval {n m} k (f : CoordinateMap n m) :
  ShapeMap (Build_Shape k n) (Build_Shape k m) :=
  Build_ShapeMap (Build_Shape k n) (Build_Shape k m) (coordinate_id k) f.

Inductive ShapeGenerator : forall J K, ShapeMap J K -> Prop :=
| span_generator n m k (f : CoordinateMap n m) :
    CoordinateGenerator n m f ->
    ShapeGenerator (Build_Shape n k) (Build_Shape m k) (in_span k f)
| interval_generator n m k (f : CoordinateMap n m) :
    CoordinateGenerator n m f ->
    ShapeGenerator (Build_Shape k n) (Build_Shape k m) (in_interval k f).

Inductive GeneratedShapeMap : forall J K, ShapeMap J K -> Prop :=
| generated_shape_identity J : GeneratedShapeMap J J (shape_id J)
| generated_one_shape_coordinate J K (f : ShapeMap J K) :
    ShapeGenerator J K f -> GeneratedShapeMap J K f
| generated_shape_comp J K L (g : ShapeMap K L) (f : ShapeMap J K) :
    GeneratedShapeMap K L g -> GeneratedShapeMap J K f ->
    GeneratedShapeMap J L (shape_comp g f).

Lemma generated_in_span n m k (f : CoordinateMap n m) :
  GeneratedCoordinateMap n m f ->
  GeneratedShapeMap (Build_Shape n k) (Build_Shape m k) (in_span k f).
Proof.
  induction 1.
  - apply generated_shape_identity.
  - apply generated_one_shape_coordinate. now apply span_generator.
  - replace (in_span k (coordinate_comp g f)) with (shape_comp (in_span k g) (in_span k f)).
    + now apply generated_shape_comp.
    + apply shape_map_ext; [reflexivity|apply coordinate_comp_id_left].
Qed.

Lemma generated_in_interval n m k (f : CoordinateMap n m) :
  GeneratedCoordinateMap n m f ->
  GeneratedShapeMap (Build_Shape k n) (Build_Shape k m) (in_interval k f).
Proof.
  induction 1.
  - apply generated_shape_identity.
  - apply generated_one_shape_coordinate. now apply interval_generator.
  - replace (in_interval k (coordinate_comp g f)) with
      (shape_comp (in_interval k g) (in_interval k f)).
    + now apply generated_shape_comp.
    + apply shape_map_ext; [apply coordinate_comp_id_left|reflexivity].
Qed.

Theorem shape_maps_generated J K (f : ShapeMap J K) :
  GeneratedShapeMap J K f.
Proof.
  destruct J as [j j'], K as [k k'], f as [f f'].
  replace {| span_coordinates := f; interval_coordinates := f' |} with
    (shape_comp (in_interval k f') (in_span j' f)).
  - apply generated_shape_comp.
    + apply generated_in_interval. apply coordinate_maps_generated.
    + apply generated_in_span. apply coordinate_maps_generated.
  - apply shape_map_ext.
    + apply coordinate_comp_id_left.
    + apply coordinate_comp_id_right.
Qed.
