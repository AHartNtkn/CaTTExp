(* Relabel a retained planar subtree and account for its external inputs. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import KernelPieces PastingOrder PieceGapLabels.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex PlanarPieces.

Fixpoint relabel (label : nat -> nat) (T : tree) : gcell :=
  match T with
  | Edge X => GE X
  | Vertex _ _ Y Ts => GN (label Y) (map (relabel label) Ts)
  end.

Theorem relabel_generator T label :
  vertex_assignment T label -> generator_labels T (relabel label T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intros labels; cbn [relabel].
  - constructor.
  - constructor.
    + exact (labels (Vertex P g Y Ts) (or_introl eq_refl)).
    + assert (child_labels : Forall (fun t => generator_labels t (relabel label t)) Ts).
      { apply Forall_forall. rewrite Forall_forall in IH.
        intros t member. apply IH; [exact member|].
        intros V kept. apply labels. right. apply in_flat_map. now exists t. }
      clear IH labels. induction child_labels; cbn [map]; [apply labels_nil|now apply labels_cons].
Qed.

Local Definition realizes_bindings (bindings : list (nat * nat)) (label : nat -> nat) : Prop :=
  forall x c, In (x,c) bindings -> label x = c.

Local Lemma generator_bindings :
  (forall T G, generator_labels T G ->
    exists bindings, map fst bindings = map root (tree_vertices T) /\
      forall label, realizes_bindings bindings label -> relabel label T = G /\ vertex_assignment T label) /\
  (forall Ts Gs, generator_children Ts Gs ->
    exists bindings, map fst bindings = map root (flat_map tree_vertices Ts) /\
      forall label, realizes_bindings bindings label ->
      map (relabel label) Ts = Gs /\ forall T, In T Ts -> vertex_assignment T label).
Proof.
  apply generator_labels_mutual_ind.
  - intros X. exists []. split; [reflexivity|].
    intros label _. split; [reflexivity|now intros V []].
  - intros P g Y Ts c Gs member _ (bindings & roots & correct).
    exists ((Y,c) :: bindings). split; [cbn [map fst tree_vertices root]; now rewrite roots|].
    intros label agrees. destruct (correct label) as [children selected].
    { intros x value belongs. apply agrees. now right. }
    split.
    + cbn [relabel]. rewrite children, (agrees Y c (or_introl eq_refl)). reflexivity.
    + intros V [<-|child].
      * cbn [root vertex_variables]. now rewrite (agrees Y c (or_introl eq_refl)).
      * apply in_flat_map in child as (T & belongs & kept). exact (selected T belongs V kept).
  - exists []. split; [reflexivity|]. intros label _. split; [reflexivity|now intros V []].
  - intros T G Ts Gs _ (head & keys_head & head_correct) _ (tail & keys_tail & tail_correct).
    exists (head ++ tail). split.
    + cbn [flat_map]. now rewrite !map_app, keys_head, keys_tail.
    + intros label agrees.
      destruct (head_correct label) as [head_tree head_labels].
      { intros x c belongs. apply agrees, in_or_app. now left. }
      destruct (tail_correct label) as [tail_tree tail_labels].
      { intros x c belongs. apply agrees, in_or_app. now right. }
      split; [cbn [map]; now rewrite head_tree, tail_tree|].
      intros W [<-|member]; [exact head_labels|now apply tail_labels].
Qed.

Local Lemma bindings_to_label bindings :
  NoDup (map fst bindings) -> exists label, realizes_bindings bindings label.
Proof.
  induction bindings as [|[x c] tail IH]; cbn [map fst].
  - exists (fun _ => 0). now intros y d [].
  - intros unique. apply NoDup_cons_iff in unique as [absent tail_nodup].
    destruct (IH tail_nodup) as (later & agrees).
    exists (fun y => if y =? x then c else later y).
    intros y d [same|inside].
    + injection same as <- <-. now rewrite Nat.eqb_refl.
    + assert (different : (y =? x) = false).
      { apply Nat.eqb_neq. intros ->. apply absent. exact (in_map fst tail (x,d) inside). }
      rewrite different. now apply agrees.
Qed.

Theorem generator_relabel T G :
  NoDup (tree_vars T) ->
  generator_labels T G <-> exists label, vertex_assignment T label /\ relabel label T = G.
Proof.
  intros unique. split.
  - intros valid. destruct (proj1 generator_bindings T G valid) as (bindings & roots & correct).
    destruct (bindings_to_label bindings ltac:(rewrite roots; now apply vertex_roots_nodup))
      as (label & agrees).
    exists label. now destruct (correct label agrees).
  - intros (label & valid & <-). now apply relabel_generator.
Qed.

Local Lemma sum_relabel_leaves label Ts :
  Forall (fun T => leaves (relabel label T) = length (tree_inputs T)) Ts ->
  sum leaves (map (relabel label) Ts) = length (flat_map tree_inputs Ts).
Proof.
  unfold sum. induction 1; cbn [map fold_right flat_map]; [reflexivity|].
  now rewrite length_app, H, IHForall.
Qed.

Lemma relabel_leaves label T : leaves (relabel label T) = length (tree_inputs T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - reflexivity.
  - change (sum leaves (map (relabel label) Ts) = length (flat_map tree_inputs Ts)).
    now apply sum_relabel_leaves.
Qed.

Local Lemma child_word_length Ts :
  length (word_inputs (concat (map input_word Ts))) = length (flat_map tree_inputs Ts).
Proof.
  induction Ts as [|T Ts IH]; cbn [map concat flat_map]; [reflexivity|].
  unfold word_inputs in *. rewrite flat_map_app, !length_app, IH.
  now rewrite <- (word_inputs_exact T).
Qed.

Local Lemma prefix_word_length label Ts k :
  length (word_inputs (concat (firstn k (map input_word Ts)))) =
  sum leaves (firstn k (map (relabel label) Ts)).
Proof.
  rewrite !firstn_map, child_word_length. symmetry.
  apply sum_relabel_leaves, Forall_forall. intros T _. apply relabel_leaves.
Qed.

Local Definition word_fits (D : look) (label : nat -> nat) g offset word :=
  Forall (fun p => fst p = g \/ levels (D (label (root (snd p)))) = 0)
    (vertices_with_gaps offset word).

(* The list argument of stands threads the number of external inputs
   already passed. These are the offsets in the concatenated input words. *)
Local Fixpoint child_stands D g offset Gs : Prop :=
  match Gs with
  | [] => True
  | G :: rest => stands D g offset G /\ child_stands D g (offset + leaves G) rest
  end.

Local Lemma child_stands_unfold D g offset Gs :
  (fix go (o : nat) (Gs : list gcell) {struct Gs} :=
    match Gs with
    | [] => True
    | G :: rest => stands D g o G /\ go (o + leaves G) rest
    end) offset Gs <-> child_stands D g offset Gs.
Proof.
  revert offset. induction Gs as [|G Gs IH]; intros offset; cbn [child_stands]; [reflexivity|].
  now rewrite IH.
Qed.

Local Lemma children_fit_word D label g Ts :
  Forall (fun T => forall offset,
    stands D g offset (relabel label T) <-> word_fits D label g offset (input_word T)) Ts ->
  forall offset, child_stands D g offset (map (relabel label) Ts) <->
    word_fits D label g offset (concat (map input_word Ts)).
Proof.
  induction 1 as [|T Ts head _ IH]; intros offset; cbn [map concat child_stands].
  - split; intros _; constructor.
  - rewrite head, IH. unfold word_fits.
    now rewrite vertices_with_gaps_app, word_inputs_exact, relabel_leaves, Forall_app.
Qed.

Local Lemma stands_input_word D label g T :
  planar D T -> vertex_assignment T label ->
  forall offset, stands D g offset (relabel label T) <-> word_fits D label g offset (input_word T).
Proof.
  induction T as [X|P h Y Ts IH] using nested_tree_ind; intros typed chosen offset.
  - split; intros _; constructor.
  - inversion typed as [|? ? ? ? _ _ globe branches]; subst.
    assert (child_fit : Forall (fun T => forall o,
      stands D g o (relabel label T) <-> word_fits D label g o (input_word T)) Ts).
    { rewrite Forall_forall in *. intros T branch. apply (IH T branch (branches T branch)).
      intros V inside. apply chosen. right. apply in_flat_map. now exists T. }
    set (before := concat (firstn h (map input_word Ts))).
    set (after := concat (skipn h (map input_word Ts))).
    assert (joined : before ++ after = concat (map input_word Ts)).
    { unfold before,after. now rewrite <- concat_app, firstn_skipn. }
    assert (prefix : length (word_inputs before) = sum leaves (firstn h (map (relabel label) Ts))).
    { unfold before. apply prefix_word_length. }
    assert (c_in : In (label Y) (globe_vars P))
      by exact (chosen (Vertex P h Y Ts) (or_introl eq_refl)).
    assert (root_gap :
      (levels (D (label Y)) = 0 \/
        offset + sum leaves (firstn (gap_of (view (D (label Y)))) (map (relabel label) Ts)) = g) <->
      (levels (D (label Y)) = 0 \/ offset + sum leaves (firstn h (map (relabel label) Ts)) = g)).
    { destruct (globular_local_faces D h _ P globe _ c_in) as [maps_type|(B & s & t & cell_type & _)].
      - assert (zero : levels (D (label Y)) = 0) by now rewrite maps_type. tauto.
      - now rewrite cell_type. }
    cbn [relabel stands input_word]. fold before after.
    rewrite child_stands_unfold.
    rewrite root_gap, (children_fit_word D label g Ts child_fit offset), <- joined.
    unfold word_fits. rewrite !vertices_with_gaps_app, prefix. cbn [vertices_with_gaps].
    rewrite !Forall_app, Forall_cons_iff. cbn [root fst snd]. tauto.
Qed.

Theorem stands_assignment_gap D T g label :
  planar D T -> vertex_assignment T label ->
  stands D g 0 (relabel label T) <-> assignment_gap D T g label.
Proof.
  intros typed chosen. rewrite stands_input_word by assumption.
  unfold word_fits, assignment_gap, gap_vertices.
  rewrite Forall_forall. split.
  - intros all i V seen. exact (all (i,V) seen).
  - intros all [i V] seen. exact (all i V seen).
Qed.

Local Lemma fold_sum_app {A} (weight : A -> nat) xs ys :
  fold_right (fun v n => weight v + n) 0 (xs ++ ys) =
  fold_right (fun v n => weight v + n) 0 xs + fold_right (fun v n => weight v + n) 0 ys.
Proof. induction xs; cbn [app fold_right]; lia. Qed.

Local Lemma assignment_degree_children D label Ts :
  fold_right (fun V n => levels (D (label (root V))) + n) 0 (flat_map tree_vertices Ts) =
  fold_right (fun T n => assignment_degree D T label + n) 0 Ts.
Proof.
  induction Ts as [|T Ts IH]; cbn [flat_map fold_right]; [reflexivity|].
  now rewrite fold_sum_app, IH.
Qed.

Theorem relabel_degree D label T : degree D (relabel label T) = assignment_degree D T label.
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [reflexivity|].
  unfold assignment_degree. cbn [relabel degree tree_vertices fold_right root].
  rewrite assignment_degree_children. f_equal.
  induction IH as [|T Ts head _ tail]; cbn [map fold_right]; [reflexivity|].
  now rewrite head, tail.
Qed.

Theorem generator_gap_decomposition D T (typed : planar D T) g G :
  NoDup (tree_vars T) -> generator_labels T G -> stands D g 0 G ->
  exists label (fixed : piece_components D T typed g) (active : dc_basis (piece_complex D T typed g)),
    relabel label T = G /\ vertex_assignment T label /\ assignment_gap D T g label /\
    realizes_piece_labels D T typed g label fixed active /\ dc_degree active = degree D G.
Proof.
  intros distinct generator stands_G.
  apply (generator_relabel T G distinct) in generator as (label & assigned & <-).
  apply (proj1 (stands_assignment_gap D T g label typed assigned)) in stands_G.
  destruct (split_piece_labels D T typed g label assigned stands_G) as (fixed & active & represents).
  exists label, fixed, active. split; [reflexivity|].
  split; [exact assigned|]. split; [exact stands_G|]. split; [exact represents|].
  rewrite relabel_degree. now apply (piece_labels_degree D T typed g label fixed).
Qed.

Theorem generator_gap_reconstruction D T (typed : planar D T) g fixed active :
  NoDup (tree_vars T) ->
  exists label, vertex_assignment T label /\ assignment_gap D T g label /\
    generator_labels T (relabel label T) /\ stands D g 0 (relabel label T) /\
    realizes_piece_labels D T typed g label fixed active /\
    dc_degree active = degree D (relabel label T).
Proof.
  intros distinct.
  destruct (merge_piece_labels D T typed g fixed active distinct) as (label & assigned & fits & represents).
  exists label. split; [exact assigned|]. split; [exact fits|].
  split; [now apply relabel_generator|].
  split; [now apply (proj2 (stands_assignment_gap D T g label typed assigned))|].
  split; [exact represents|].
  rewrite relabel_degree. now apply (piece_labels_degree D T typed g label fixed).
Qed.

Lemma relabel_agrees T label label' :
  (forall V, In V (tree_vertices T) -> label (root V) = label' (root V)) ->
  relabel label T = relabel label' T.
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intros agrees; cbn [relabel].
  - reflexivity.
  - f_equal.
    + exact (agrees (Vertex P g Y Ts) (or_introl eq_refl)).
    + apply map_ext_in. intros T child.
      rewrite Forall_forall in IH. apply (IH T child).
      intros V descendant. apply agrees. right. apply in_flat_map. now exists T.
Qed.
