(* The total map when the planar input word has no shapes. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps.
From CaTTExp.Facts Require Import GeneratorWord KernelPieces PlanarMapValues
  SimultaneousWhiskCoherence.
Import ListNotations.

Definition shapeless T :=
  forall V, In V (tree_vertices T) -> has_shape V = false.

Fixpoint total_map (T : tree) : gcell :=
  match T with
  | Edge X => GE X
  | Vertex (Glob c _) _ _ Ts => GN c (map total_map Ts)
  end.

Local Lemma shapeless_vertex P g Y Ts (S : shapeless (Vertex P g Y Ts)) :
  exists c, P = Glob c [].
Proof.
  destruct P as [c [|p ps]].
  - now exists c.
  - specialize (S (Vertex (Glob c (p :: ps)) g Y Ts) (or_introl eq_refl)).
    discriminate.
Qed.

Local Lemma shapeless_child P g Y Ts T :
  shapeless (Vertex P g Y Ts) -> In T Ts -> shapeless T.
Proof.
  intros no_shapes child V vertex.
  apply no_shapes. right. apply in_flat_map. now exists T.
Qed.

Local Lemma total_map_labels T :
  shapeless T -> generator_labels T (total_map T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intro no_shapes.
  - constructor.
  - destruct (shapeless_vertex P g Y Ts no_shapes) as [c ->].
    cbn [total_map]. apply labels_vertex; [now left|].
    assert (children : Forall (fun T => generator_labels T (total_map T)) Ts).
    { apply Forall_forall. intros T child. eapply Forall_forall in IH; [apply IH|exact child].
      eapply shapeless_child; eassumption. }
    clear IH no_shapes. induction children; cbn [map]; [apply labels_nil|now apply labels_cons].
Qed.

Local Lemma shapeless_labels_unique T G :
  generator_labels T G -> shapeless T -> G = total_map T.
Proof.
  intro labels.
  assert (aux :
    (forall T G, generator_labels T G -> shapeless T -> G = total_map T) /\
    (forall Ts Gs, generator_children Ts Gs -> Forall shapeless Ts -> Gs = map total_map Ts)).
  { apply generator_labels_mutual_ind.
    - reflexivity.
    - intros P g Y Ts c Gs present _ IH no_shapes.
      destruct (shapeless_vertex P g Y Ts no_shapes) as [d ->].
      destruct present as [<-|[]]. cbn [total_map]. f_equal. apply IH.
      apply Forall_forall. intros U child. eapply shapeless_child; eassumption.
    - reflexivity.
    - intros U H Ts Gs _ IH _ IHs all. cbn [map].
      rewrite IH by exact (Forall_inv all).
      rewrite IHs by exact (Forall_inv_tail all). reflexivity. }
  exact (proj1 aux T G labels).
Qed.

Local Lemma total_map_degree D T :
  planar D T -> shapeless T -> degree D (total_map T) = 0.
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intros typed no_shapes.
  - reflexivity.
  - destruct (shapeless_vertex P g Y Ts no_shapes) as [c ->].
    inversion typed as [|? ? ? ? _ _ globe children]; subst.
    inversion globe; subst.
    assert (zero : Forall (fun T => degree D (total_map T) = 0) Ts).
    { apply Forall_forall. intros T child.
      apply Forall_forall with (x := T) in IH, children; try assumption.
      apply IH; [exact children|]. eapply shapeless_child; eassumption. }
    cbn [total_map degree]. match goal with H : D c = _ |- _ => rewrite H end.
    cbn [levels Nat.add]. clear - zero.
    induction zero as [|U us zero _ IH]; cbn [map fold_right]; [reflexivity|].
    now rewrite zero, IH.
Qed.

Theorem shapeless_total_map_the_cell D T xs :
  planar D T -> Permutation (tree_vars T) xs -> NoDup xs -> shapeless T ->
  the_cell D xs (maps (map var (tree_inputs T)) (var (root T))) [total_map T].
Proof.
  intros typed names distinct no_shapes.
  pose proof (connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T)) as connected.
  apply one_map. split.
  - exists (total_map T). split; [reflexivity|]. split.
    + apply (proj2 (piece_on_connected_subtree D xs T T _ typed names distinct connected)).
      now apply total_map_labels.
    + now apply total_map_degree.
  - intros chain (G & -> & formed & _).
    apply (proj1 (piece_on_connected_subtree D xs T T G typed names distinct connected))
      in formed.
    now rewrite (shapeless_labels_unique T G formed no_shapes).
Qed.

(* A shape lies in the candidate total gap precisely when it occurs after
   that many external inputs in the input word. *)
Theorem total_gap_spec T g :
  gap_fixed T g = [] <->
  forall i V, In (i, V) (gap_vertices T) -> has_shape V = true -> i = g.
Proof.
  split.
  - intros empty i V occurs shaped.
    destruct (Nat.eq_dec i g) as [equal|different]; [exact equal|].
    exfalso. assert (fixed : In V (gap_fixed T g)).
    { apply gap_fixed_spec. now exists i. }
    now rewrite empty in fixed.
  - intros all. destruct (gap_fixed T g) as [|V rest] eqn:fixed; [reflexivity|].
    assert (present : In V (gap_fixed T g)) by (rewrite fixed; now left).
    apply gap_fixed_spec in present as (i & occurs & shaped & different).
    exfalso. exact (different (all i V occurs shaped)).
Qed.

Theorem shapeless_input_word_spec T :
  shapeless T <-> forall V, In (word_vertex V) (input_word T) -> has_shape V = false.
Proof.
  assert (correspond : forall V, In (word_vertex V) (input_word T) <->
      In V (tree_vertices T)).
  { intro V. rewrite <- (word_vertices_exact T).
    unfold word_vertices. rewrite in_flat_map. split.
    - intro occurs. exists (word_vertex V). now split; [exact occurs|left].
    - intros ([X|U] & occurs & includes); cbn in includes; [contradiction|].
      destruct includes as [->|[]]. exact occurs. }
  unfold shapeless. split; intros claim V occurs; apply claim; now apply correspond.
Qed.
