(* Reedy structure of the two-kind cube category in theorem-r-proof.md, §1. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Sorted Lia.
From CaTTExp.Soundness Require Import Shapes.
Import ListNotations.

Lemma retained_index_in_word word i :
  In i (retained_indices word) <-> In (Retained i) word.
Proof.
  induction word as [|[e|j] word IH]; cbn; [tauto| |].
  - rewrite IH. split; [now right | intros [H|H]; [discriminate|exact H]].
  - rewrite IH. split; intros [H|H]; [left; congruence|now right|left; congruence|now right].
Qed.

Lemma retained_indices_ordered word :
  coordinates_ordered word = true -> StronglySorted lt (retained_indices word).
Proof.
  induction word as [|[e|i] word IH]; cbn; [constructor| |].
  - intros H. apply andb_true_iff in H as [_ H]. now apply IH.
  - intros H. apply andb_true_iff in H as [before ordered]. constructor.
    + now apply IH.
    + apply Forall_forall. intros j inside. apply retained_index_in_word in inside.
      apply forallb_forall with (x := Retained j) in before; [|exact inside].
      exact (proj1 (Nat.ltb_lt i j) before).
Qed.

Lemma retained_indices_bound {n m} (f : CoordinateMap n m) i :
  In i (retained_indices (coordinate_word f)) -> i < n.
Proof.
  intro inside. apply retained_index_in_word, In_nth_error in inside as [p at_i].
  exact (coordinate_index f p i at_i).
Qed.

Lemma coordinate_retained_order {n m} (f : CoordinateMap n m) :
  StronglySorted lt (retained_indices (coordinate_word f)).
Proof.
  apply retained_indices_ordered. pose proof (coordinate_valid f) as valid.
  unfold word_valid in valid. now apply andb_true_iff in valid as [_ valid].
Qed.

Lemma strongly_sorted_nat_nodup (indices : list nat) :
  StronglySorted lt indices -> NoDup indices.
Proof.
  induction 1 as [|i indices order IH before]; constructor; auto.
  intro inside. apply Forall_forall with (x := i) in before; [lia|exact inside].
Qed.

Lemma strongly_sorted_seq start len : StronglySorted lt (seq start len).
Proof.
  revert start. induction len as [|len IH]; intro start; cbn; constructor.
  - apply IH.
  - apply Forall_forall. intros j inside. apply in_seq in inside. lia.
Qed.

Lemma strongly_sorted_nat_ext (xs ys : list nat) :
  StronglySorted lt xs -> StronglySorted lt ys ->
  (forall i, In i xs <-> In i ys) -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] sx sy members; auto.
  - specialize (members y). simpl in members. tauto.
  - specialize (members x). simpl in members. tauto.
  - apply StronglySorted_inv in sx as [tx bx].
    apply StronglySorted_inv in sy as [ty by_].
    assert (same : x = y).
    { assert (ix : In x (y :: ys)) by (apply members; now left).
      assert (iy : In y (x :: xs)) by (apply members; now left).
      destruct ix as [<-|ix], iy as [e|iy]; try congruence.
      rewrite Forall_forall in bx, by_. specialize (bx y iy).
      specialize (by_ x ix). lia. }
    subst y. f_equal. apply IH; [exact tx|exact ty|].
    intro i. specialize (members i). cbn in members.
    rewrite !Forall_forall in bx, by_. split; intro inside.
    + destruct (proj1 members (or_intror inside)) as [<-|H]; [|exact H].
      specialize (bx x inside). lia.
    + destruct (proj2 members (or_intror inside)) as [<-|H]; [|exact H].
      specialize (by_ x inside). lia.
Qed.

Lemma retained_indices_length word : length (retained_indices word) <= length word.
Proof. induction word as [|[e|i] word IH]; cbn; lia. Qed.

Lemma retained_indices_full word :
  length (retained_indices word) = length word ->
  word = map Retained (retained_indices word).
Proof.
  induction word as [|[e|i] word IH]; cbn; intro H; [reflexivity| |].
  - pose proof (retained_indices_length word). lia.
  - f_equal. apply IH. lia.
Qed.

Lemma retained_indices_cover {n m} (f : CoordinateMap n m) :
  n <= length (retained_indices (coordinate_word f)) -> IsCoordinateFace f.
Proof.
  intros len. unfold IsCoordinateFace.
  apply strongly_sorted_nat_ext; [apply coordinate_retained_order|apply strongly_sorted_seq|].
  assert (inside : incl (retained_indices (coordinate_word f)) (seq 0 n)).
  { intros i H. apply in_seq. pose proof (retained_indices_bound f i H). lia. }
  pose proof (strongly_sorted_nat_nodup _ (coordinate_retained_order f)) as nodup.
  assert (cover : incl (seq 0 n) (retained_indices (coordinate_word f))).
  { apply NoDup_length_incl; [exact nodup|now rewrite length_seq|exact inside]. }
  intros i. firstorder.
Qed.

Lemma coordinate_projection_degree {n m} (f : CoordinateMap n m) :
  IsCoordinateProjection f -> m <= n.
Proof.
  intros projection.
  assert (len : length (retained_indices (coordinate_word f)) = m).
  { pose proof (coordinate_length f) as H. rewrite projection in H at 1.
    now rewrite length_map in H. }
  assert (inside : incl (retained_indices (coordinate_word f)) (seq 0 n)).
  { intros i H. apply in_seq. pose proof (retained_indices_bound f i H). lia. }
  apply NoDup_incl_length in inside; [now rewrite len, length_seq in inside|].
  now apply strongly_sorted_nat_nodup, coordinate_retained_order.
Qed.

Lemma coordinate_face_degree {n m} (f : CoordinateMap n m) :
  IsCoordinateFace f -> n <= m.
Proof.
  intros face. pose proof (retained_indices_length (coordinate_word f)) as H.
  now rewrite face, length_seq, coordinate_length in H.
Qed.

Lemma coordinate_face_projection_intersection {n m} (f : CoordinateMap n m) :
  IsCoordinateFace f -> IsCoordinateProjection f -> n = m.
Proof.
  intros face projection. apply Nat.le_antisymm.
  - now apply coordinate_face_degree in face.
  - now apply coordinate_projection_degree in projection.
Qed.

Lemma coordinate_projection_full {n m} (f : CoordinateMap n m) :
  IsCoordinateProjection f -> n = m -> IsCoordinateFace f.
Proof.
  intros projection same. apply retained_indices_cover.
  pose proof (coordinate_length f) as len. rewrite projection in len at 1.
  rewrite length_map in len. lia.
Qed.

Lemma coordinate_face_full {n m} (f : CoordinateMap n m) :
  IsCoordinateFace f -> n = m -> IsCoordinateProjection f.
Proof.
  intros face same. apply retained_indices_full.
  now rewrite face, length_seq, coordinate_length.
Qed.

Lemma coordinate_face_id n : IsCoordinateFace (coordinate_id n).
Proof. change (retained_indices (map Retained (seq 0 n)) = seq 0 n). apply indices_of_projection_word. Qed.

Lemma coordinate_face_equal_id n (f : CoordinateMap n n) :
  IsCoordinateFace f -> f = coordinate_id n.
Proof.
  intros face. apply coordinate_map_ext. cbn.
  unfold IsCoordinateFace in face. unfold identity_word.
  rewrite <- face.
  now apply coordinate_face_full.
Qed.

Lemma coordinate_projection_id n : IsCoordinateProjection (coordinate_id n).
Proof. apply coordinate_face_full; [apply coordinate_face_id|reflexivity]. Qed.

Lemma coordinate_face_comp_closed {n m k} (g : CoordinateMap m k) (f : CoordinateMap n m) :
  IsCoordinateFace g -> IsCoordinateFace f -> IsCoordinateFace (coordinate_comp g f).
Proof.
  intros g_face f_face. unfold IsCoordinateFace. now rewrite indices_compose_face.
Qed.

Lemma coordinate_projection_at {n m} (f : CoordinateMap n m) p :
  IsCoordinateProjection f -> p < m ->
  exists i, nth_error (coordinate_word f) p = Some (Retained i).
Proof.
  intros projection bound.
  assert (index_bound : p < length (retained_indices (coordinate_word f))).
  { now rewrite <- (length_map Retained), <- projection, coordinate_length. }
  exists (nth p (retained_indices (coordinate_word f)) 0).
  rewrite projection at 1. now rewrite nth_error_map, (nth_error_nth' _ 0 index_bound).
Qed.

Lemma coordinate_projection_from_outputs {n m} (f : CoordinateMap n m) :
  (forall p, p < m -> exists i, nth_error (coordinate_word f) p = Some (Retained i)) ->
  IsCoordinateProjection f.
Proof.
  intro outputs. apply retained_indices_full.
  assert (all_outputs : forall p, p < length (coordinate_word f) ->
      exists i, nth_error (coordinate_word f) p = Some (Retained i)).
  { intros p lt. apply outputs. now rewrite coordinate_length in lt. }
  clear outputs. revert all_outputs.
  induction (coordinate_word f) as [|[e|i] word IH]; cbn; intro outputs.
  - reflexivity.
  - destruct (outputs 0 (Nat.lt_0_succ _)) as [j H]. discriminate.
  - f_equal. apply IH. intros p lt. apply (outputs (S p)). lia.
Qed.

Lemma coordinate_projection_comp_closed {n m k} (g : CoordinateMap m k)
  (f : CoordinateMap n m) :
  IsCoordinateProjection g -> IsCoordinateProjection f ->
  IsCoordinateProjection (coordinate_comp g f).
Proof.
  intros g_projection f_projection. apply coordinate_projection_from_outputs.
  intros p lt.
  destruct (coordinate_projection_at g p g_projection lt) as [j at_j].
  pose proof (coordinate_index g p j at_j) as bound.
  destruct (coordinate_projection_at f j f_projection bound) as [i at_i].
  exists i. cbn. unfold compose_words. rewrite nth_error_map, at_j. cbn.
  f_equal. eapply nth_error_nth. exact at_i.
Qed.

Lemma shape_projection_degree {J K} (f : ShapeMap J K) :
  IsShapeProjection f -> shape_degree K <= shape_degree J.
Proof.
  intros [span interval]. apply coordinate_projection_degree in span, interval.
  unfold shape_degree. lia.
Qed.

Lemma shape_face_degree {J K} (f : ShapeMap J K) :
  IsShapeFace f -> shape_degree J <= shape_degree K.
Proof.
  intros [span interval]. apply coordinate_face_degree in span, interval.
  unfold shape_degree. lia.
Qed.

Lemma shape_projection_full {J K} (f : ShapeMap J K) :
  IsShapeProjection f -> shape_degree J = shape_degree K ->
  exists e : J = K, f = transport_shape e.
Proof.
  intros [span interval] same.
  pose proof (coordinate_projection_degree _ span) as sn.
  pose proof (coordinate_projection_degree _ interval) as en.
  assert (sex : span_count J = span_count K) by (unfold shape_degree in same; lia).
  assert (eex : interval_count J = interval_count K) by (unfold shape_degree in same; lia).
  assert (e : J = K) by (destruct J, K; cbn in *; now subst).
  exists e. destruct e. cbn. apply shape_map_ext; apply coordinate_face_equal_id;
    now apply coordinate_projection_full.
Qed.

Lemma shape_face_full {J K} (f : ShapeMap J K) :
  IsShapeFace f -> shape_degree J = shape_degree K ->
  exists e : J = K, f = transport_shape e.
Proof.
  intros [span interval] same.
  pose proof (coordinate_face_degree _ span) as sn.
  pose proof (coordinate_face_degree _ interval) as en.
  assert (sex : span_count J = span_count K) by (unfold shape_degree in same; lia).
  assert (eex : interval_count J = interval_count K) by (unfold shape_degree in same; lia).
  assert (e : J = K) by (destruct J, K; cbn in *; now subst).
  exists e. destruct e. cbn. apply shape_map_ext; now apply coordinate_face_equal_id.
Qed.

Lemma shape_projection_degree_strict {J K} (f : ShapeMap J K) :
  IsShapeProjection f -> (forall e : J = K, f <> transport_shape e) ->
  shape_degree K < shape_degree J.
Proof.
  intros projection nonidentity. pose proof (shape_projection_degree f projection).
  assert (same : shape_degree J <> shape_degree K).
  { intros same_degree. destruct (shape_projection_full f projection same_degree) as [e equal].
    exact (nonidentity e equal). }
  lia.
Qed.

Lemma shape_face_degree_strict {J K} (f : ShapeMap J K) :
  IsShapeFace f -> (forall e : J = K, f <> transport_shape e) ->
  shape_degree J < shape_degree K.
Proof.
  intros face nonidentity. pose proof (shape_face_degree f face).
  assert (same : shape_degree J <> shape_degree K).
  { intros same_degree. destruct (shape_face_full f face same_degree) as [e equal].
    exact (nonidentity e equal). }
  lia.
Qed.

Lemma shape_projection_id J : IsShapeProjection (shape_id J).
Proof. split; apply coordinate_projection_id. Qed.

Lemma shape_face_id J : IsShapeFace (shape_id J).
Proof. split; apply coordinate_face_id. Qed.

Lemma shape_projection_comp_closed {J K L} (g : ShapeMap K L) (f : ShapeMap J K) :
  IsShapeProjection g -> IsShapeProjection f -> IsShapeProjection (shape_comp g f).
Proof.
  intros [gs gi] [fs fi]. split; now apply coordinate_projection_comp_closed.
Qed.

Lemma shape_face_comp_closed {J K L} (g : ShapeMap K L) (f : ShapeMap J K) :
  IsShapeFace g -> IsShapeFace f -> IsShapeFace (shape_comp g f).
Proof.
  intros [gs gi] [fs fi]. split; now apply coordinate_face_comp_closed.
Qed.

Lemma shape_projection_face_intersection {J K} (f : ShapeMap J K) :
  IsShapeProjection f -> IsShapeFace f ->
  exists e : J = K, f = transport_shape e.
Proof.
  intros projection face. apply shape_projection_full; [exact projection|].
  apply Nat.le_antisymm; [now apply (shape_face_degree f)|now apply (shape_projection_degree f)].
Qed.

(* A section puts the retained coordinates back in their original places
   and supplies a chosen end at each deleted coordinate. *)
Definition selects_coordinate (word : list Coordinate) (i p : nat) : bool :=
  match nth_error word p with
  | Some (Retained j) => j =? i
  | _ => false
  end.

Lemma selects_coordinate_spec word i p :
  selects_coordinate word i p = true <-> nth_error word p = Some (Retained i).
Proof.
  unfold selects_coordinate. destruct (nth_error word p) as [[e|j]|];
    try (split; discriminate). rewrite Nat.eqb_eq. split; congruence.
Qed.

Definition section_coordinate (end_at : nat -> bool) (m : nat)
  (word : list Coordinate) (i : nat) : Coordinate :=
  match find (selects_coordinate word i) (seq 0 m) with
  | Some p => Retained p
  | None => FixedEnd (end_at i)
  end.

Lemma section_coordinate_retained {n m} (f : CoordinateMap n m) end_at i p :
  section_coordinate end_at m (coordinate_word f) i = Retained p ->
  p < m /\ nth_error (coordinate_word f) p = Some (Retained i).
Proof.
  unfold section_coordinate.
  destruct (find (selects_coordinate (coordinate_word f) i) (seq 0 m))
    as [q|] eqn:found; [|discriminate].
  intros [= <-]. apply find_some in found as [inside selected].
  apply in_seq in inside. apply selects_coordinate_spec in selected. tauto.
Qed.

Lemma section_coordinate_selects {n m} (f : CoordinateMap n m) end_at i p :
  nth_error (coordinate_word f) p = Some (Retained i) ->
  section_coordinate end_at m (coordinate_word f) i = Retained p.
Proof.
  intros at_i.
  assert (inside : In p (seq 0 m)).
  { apply in_seq. split; [lia|]. rewrite <- (coordinate_length f).
    apply nth_error_Some. congruence. }
  unfold section_coordinate.
  destruct (find (selects_coordinate (coordinate_word f) i) (seq 0 m))
    as [q|] eqn:found.
  - apply find_some in found as [_ selected].
    apply selects_coordinate_spec in selected.
    assert (p = q).
    { destruct (Nat.lt_trichotomy p q) as [lt|[same|gt]]; [|exact same|].
      - pose proof (coordinate_order f p q i i lt at_i selected). lia.
      - pose proof (coordinate_order f q p i i gt selected at_i). lia. }
    now subst q.
  - apply find_none with (x := p) in found; [|exact inside].
    apply selects_coordinate_spec in at_i. congruence.
Qed.

Lemma nth_error_seq_zero n i :
  i < n -> nth_error (seq 0 n) i = Some i.
Proof.
  intro lt. pose proof (identity_word_at n i lt) as at_i.
  unfold identity_word in at_i. rewrite nth_error_map in at_i.
  destruct (nth_error (seq 0 n) i); cbn in at_i; congruence.
Qed.

Lemma nth_error_seq_zero_inv n i j :
  nth_error (seq 0 n) i = Some j -> j = i.
Proof.
  intro at_j.
  assert (lt : i < n).
  { rewrite <- (length_seq n 0). apply nth_error_Some. congruence. }
  rewrite nth_error_seq_zero in at_j by exact lt. congruence.
Qed.

Definition coordinate_section {n m} (f : CoordinateMap n m) (end_at : nat -> bool) : CoordinateMap m n.
Proof.
  refine {| coordinate_word := map (section_coordinate end_at m (coordinate_word f)) (seq 0 n) |}.
  apply word_valid_spec. split; [now rewrite length_map, length_seq|]. split.
  - intros i p at_p. apply nth_error_map_at in at_p as [j [_ select_p]].
    apply section_coordinate_retained in select_p as [lt _]. exact lt.
  - intros i j p q lt at_p at_q.
    apply nth_error_map_at in at_p as [i' [at_i' select_p]].
    apply nth_error_map_at in at_q as [j' [at_j' select_q]].
    apply nth_error_seq_zero_inv in at_i' as ->.
    apply nth_error_seq_zero_inv in at_j' as ->.
    apply section_coordinate_retained in select_p as [_ at_i].
    apply section_coordinate_retained in select_q as [_ at_j].
    destruct (Nat.lt_trichotomy p q) as [pq|[same|qp]]; [exact pq| |].
    + subst q. rewrite at_i in at_j. injection at_j. lia.
    + pose proof (coordinate_order f q p j i qp at_j at_i). lia.
Defined.

Lemma coordinate_section_at {n m} (f : CoordinateMap n m) end_at i :
  i < n ->
  nth_error (coordinate_word (coordinate_section f end_at)) i =
    Some (section_coordinate end_at m (coordinate_word f) i).
Proof.
  intros lt. cbn. now rewrite nth_error_map, nth_error_seq_zero.
Qed.

Lemma coordinate_section_is_face {n m} (f : CoordinateMap n m) end_at :
  IsCoordinateProjection f -> IsCoordinateFace (coordinate_section f end_at).
Proof.
  intro projection. unfold IsCoordinateFace.
  apply strongly_sorted_nat_ext; [apply coordinate_retained_order|apply strongly_sorted_seq|].
  intro p. split.
  - intros inside. pose proof (retained_indices_bound _ _ inside). apply in_seq. lia.
  - intros inside. apply in_seq in inside as [_ bound].
    destruct (coordinate_projection_at f p projection bound) as [i at_i].
    pose proof (coordinate_index f p i at_i) as lt.
    apply retained_index_in_word, (nth_error_In _ i).
    rewrite coordinate_section_at by exact lt. f_equal.
    now apply section_coordinate_selects.
Qed.

Lemma coordinate_projection_section {n m} (f : CoordinateMap n m) end_at :
  IsCoordinateProjection f ->
  coordinate_comp f (coordinate_section f end_at) = coordinate_id m.
Proof.
  intro projection. apply coordinate_map_ext, nth_error_ext. intro p.
  destruct (Nat.lt_ge_cases p m) as [lt|ge].
  - change (nth_error (compose_words (coordinate_word f) (coordinate_word (coordinate_section f end_at))) p =
      nth_error (identity_word m) p).
    rewrite identity_word_at by exact lt.
    destruct (coordinate_projection_at f p projection lt) as [i at_i].
    unfold compose_words. rewrite nth_error_map, at_i. cbn. f_equal.
    apply nth_error_nth.
    change (nth_error (coordinate_word (coordinate_section f end_at)) i = Some (Retained p)).
    rewrite coordinate_section_at by (eapply coordinate_index; eassumption).
    f_equal. now apply section_coordinate_selects.
  - assert (none_f : nth_error (coordinate_word (coordinate_comp f (coordinate_section f end_at))) p = None).
    { apply nth_error_None. now rewrite coordinate_length. }
    assert (none_id : nth_error (coordinate_word (coordinate_id m)) p = None).
    { apply nth_error_None. now rewrite coordinate_length. }
    now rewrite none_f, none_id.
Qed.

Definition shape_section {J K} (f : ShapeMap J K) span_end interval_end : ShapeMap K J :=
  Build_ShapeMap K J (coordinate_section (span_coordinates f) span_end)
    (coordinate_section (interval_coordinates f) interval_end).

Lemma shape_section_is_face {J K} (f : ShapeMap J K) span_end interval_end :
  IsShapeProjection f -> IsShapeFace (shape_section f span_end interval_end).
Proof. intros [span interval]. split; now apply coordinate_section_is_face. Qed.

Lemma shape_projection_section {J K} (f : ShapeMap J K) span_end interval_end :
  IsShapeProjection f -> shape_comp f (shape_section f span_end interval_end) = shape_id K.
Proof.
  intros [span interval]. apply shape_map_ext; now apply coordinate_projection_section.
Qed.

Lemma coordinate_composition_retains_from_inner {n m k} (g : CoordinateMap m k)
  (f : CoordinateMap n m) i :
  In i (retained_indices (coordinate_word (coordinate_comp g f))) ->
  In i (retained_indices (coordinate_word f)).
Proof.
  rewrite !retained_index_in_word. cbn. unfold compose_words.
  intros inside. apply in_map_iff in inside as [[e|j] [at_i at_j]]; [discriminate|].
  assert (lt : j < m).
  { apply In_nth_error in at_j as [p at_j]. exact (coordinate_index g p j at_j). }
  eapply nth_error_In. rewrite substitute_retained by exact lt. now rewrite at_i.
Qed.

Lemma coordinate_left_inverse_is_face {n m} (f : CoordinateMap n m)
  (g : CoordinateMap m n) :
  coordinate_comp g f = coordinate_id n -> IsCoordinateFace f.
Proof.
  intro inverse. unfold IsCoordinateFace.
  apply strongly_sorted_nat_ext; [apply coordinate_retained_order|apply strongly_sorted_seq|].
  intro i. split.
  - intros inside. pose proof (retained_indices_bound f i inside). apply in_seq. lia.
  - intros inside. apply (coordinate_composition_retains_from_inner g f).
    rewrite inverse. now rewrite (coordinate_face_id n).
Qed.

Lemma shape_left_inverse_is_face {J K} (f : ShapeMap J K) (g : ShapeMap K J) :
  shape_comp g f = shape_id J -> IsShapeFace f.
Proof.
  intro inverse. split.
  - apply (coordinate_left_inverse_is_face _ (span_coordinates g)).
    exact (f_equal (@span_coordinates J J) inverse).
  - apply (coordinate_left_inverse_is_face _ (interval_coordinates g)).
    exact (f_equal (@interval_coordinates J J) inverse).
Qed.

Lemma shape_isomorphism_identity {J K} (f : ShapeMap J K) (g : ShapeMap K J) :
  shape_comp g f = shape_id J -> shape_comp f g = shape_id K ->
  exists e : J = K, f = transport_shape e.
Proof.
  intros gf fg. pose proof (shape_left_inverse_is_face f g gf) as f_face.
  pose proof (shape_left_inverse_is_face g f fg) as g_face.
  apply shape_face_full; [exact f_face|]. apply Nat.le_antisymm.
  - now apply (shape_face_degree f).
  - now apply (shape_face_degree g).
Qed.

Lemma coordinate_recover_retained {n m l} (p : CoordinateMap n m) (q : CoordinateMap n l) end_at :
  IsCoordinateFace (coordinate_comp q (coordinate_section p end_at)) ->
  incl (retained_indices (coordinate_word p)) (retained_indices (coordinate_word q)).
Proof.
  intros face i inside.
  apply retained_index_in_word, In_nth_error in inside as [output at_i].
  assert (lt : output < m).
  { rewrite <- (coordinate_length p). apply nth_error_Some. congruence. }
  assert (selected : In output (retained_indices (coordinate_word (coordinate_comp q (coordinate_section p end_at))))).
  { rewrite face. apply in_seq. lia. }
  apply retained_index_in_word in selected. cbn in selected. unfold compose_words in selected.
  apply in_map_iff in selected as [[e|j] [returns at_j]]; [discriminate|].
  apply retained_index_in_word.
  assert (bound : j < n).
  { apply In_nth_error in at_j as [position at_j]. exact (coordinate_index q position j at_j). }
  assert (detected : section_coordinate end_at m (coordinate_word p) j = Retained output).
  { pose proof (substitute_retained (coordinate_section p end_at) j bound) as H.
    rewrite coordinate_section_at in H by exact bound.
    change (substitute_coordinate (coordinate_word (coordinate_section p end_at)) (Retained j) = Retained output) in returns.
    now rewrite returns in H; inversion H. }
  apply section_coordinate_retained in detected as [_ at_detected].
  rewrite at_i in at_detected. now injection at_detected as <-.
Qed.

Lemma coordinate_projection_support_ext {n m l} (p : CoordinateMap n m)
  (q : CoordinateMap n l) :
  IsCoordinateProjection p -> IsCoordinateProjection q ->
  (forall i, In i (retained_indices (coordinate_word p)) <->
    In i (retained_indices (coordinate_word q))) ->
  m = l /\ coordinate_word p = coordinate_word q.
Proof.
  intros proj_p proj_q support.
  pose proof (strongly_sorted_nat_ext _ _ (coordinate_retained_order p)
    (coordinate_retained_order q) support) as same_indices.
  assert (same_word : coordinate_word p = coordinate_word q).
  { rewrite proj_p at 1; rewrite proj_q at 1. now rewrite same_indices. }
  split; [|exact same_word].
  pose proof (f_equal (@length Coordinate) same_word) as len.
  now rewrite !coordinate_length in len.
Qed.
