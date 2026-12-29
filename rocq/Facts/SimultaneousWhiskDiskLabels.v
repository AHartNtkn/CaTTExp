(* Labels of the degree-zero branches of a simultaneous input whisk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import KernelPieces SimultaneousWhiskCoherence SimultaneousWhiskDisk SimultaneousWhiskTemplate.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Lemma plug_forest_child_shape name o m i k ps T :
  In T (plug_forest name o m i k ps) ->
  (exists X, T = Edge X) \/
  (exists c X Xs, T = Vertex (Glob c []) 0 X (map Edge Xs)).
Proof.
  revert o m i k. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] found;
    try contradiction.
  - cbn [plug_forest] in found. apply in_map_iff in found as (j & <- & _).
    left. now exists (name j).
  - cbn [plug_forest In] in found. destruct found as [<-|inside].
    + right. exists (name m), (name i), (map name (seq o (length Ws))). now rewrite map_map.
    + eapply IH. exact inside.
  - cbn [plug_forest In] in found. destruct found as [<-|inside].
    + left. now exists (name i).
    + eapply IH. exact inside.
Qed.

Local Lemma plug_forest_child_singletons name o m i k ps T :
  In T (plug_forest name o m i k ps) ->
  forall U, In U (tree_vertices T) -> exists c g Y Ts, U = Vertex (Glob c []) g Y Ts.
Proof.
  intros child.
  destruct (plug_forest_child_shape _ _ _ _ _ _ _ child) as [(X & ->)|(c & X & Xs & ->)].
  - contradiction.
  - intros U [<-|inside].
    + repeat eexists.
    + apply in_flat_map in inside as (V & member & occurs).
      apply in_map_iff in member as (x & <- & _). contradiction.
Qed.

Lemma plug_forest_unique_labels D name o m i k ps :
  let Ts := plug_forest name o m i k ps in
  Forall (planar D) Ts ->
  exists Gs, Forall (fun G => degree D G = 0) Gs /\
    (forall Hs, generator_children Ts Hs <-> Hs = Gs).
Proof.
  intros Ts planar_forest.
  assert (choose : forall T, In T Ts ->
    exists G, degree D G = 0 /\ (forall H, generator_labels T H <-> H = G)).
  { intros T member. apply (SimultaneousWhiskCoherence.map_tree_unique_label D T).
    - exact (Logic.proj1 (Forall_forall _ _) planar_forest T member).
    - now apply (plug_forest_child_singletons name o m i k ps T). }
  clear planar_forest. clearbody Ts. revert choose.
  induction Ts as [|T Ts IH]; intros choose.
  - exists []. split; [constructor|]. intros Hs. split; [now inversion 1|intros ->; constructor].
  - destruct (choose T ltac:(now left)) as (G & zero & selected).
    destruct (IH ltac:(intros; apply choose; now right)) as (Gs & zeroes & same).
    exists (G :: Gs). split; [now constructor|]. intros Hs. split.
    + intro labels. inversion labels as [|? K ? Ks label rest]; subst.
      now rewrite (Logic.proj1 (selected _) label), (Logic.proj1 (same _) rest).
    + intros ->. constructor; [apply selected|apply same]; reflexivity.
Qed.

Lemma whisk_disk_unique_degree_generator Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let C := whisk_disk_context ps H in
  let n := length C in let k := length Xs in
  let D := tyat C in let names := seq 0 n in
  let ins := flat_map tree_inputs (plug_forest (level_name n) (S k) (S k + plug_object_count ps) 0 k ps) in
  let out := level_name n k in
  exists Gs,
    Forall (fun G => degree D G = 0) Gs /\
    piece D names (GN 0 Gs) ins out /\ degree D (GN 0 Gs) = dim H /\
    (forall G, piece D names G ins out -> degree D G = dim H -> G = GN 0 Gs).
Proof.
  intros width gap directed H C n k D names ins out.
  set (F := plug_forest (level_name n) (S k) (S k + plug_object_count ps) 0 k ps).
  destruct (simultaneous_whisk_directed_pasting Xs Z g fs ps width gap directed)
    as (P & globe_labels & tree & all_names).
  change (planar D (Vertex P g out F)) in tree.
  change (Permutation (tree_vars (Vertex P g out F)) names) in all_names.
  change (Permutation (globe_vars P) (seq 0 (S (2 * dim H)))) in globe_labels.
  set (T := Vertex P g out F).
  fold T in tree, all_names.
  assert (forest : Forall (planar D) F) by (inversion tree; assumption).
  destruct (plug_forest_unique_labels D (level_name n) (S k) (S k + plug_object_count ps) 0 k ps forest)
    as (Gs & zeroes & selected).
  assert (top : In 0 (globe_vars P)).
  { apply (Permutation_in 0 (Permutation_sym globe_labels)). apply in_seq. lia. }
  assert (piece_label : forall G, piece D names G ins out <-> generator_labels T G).
  { intro G. change (piece D names G (tree_inputs T) (root T) <-> generator_labels T G).
    apply (piece_on_connected_subtree _ _ T T); try assumption.
    - apply seq_NoDup.
    - apply connected_at_root, SimultaneousWhiskCoherence.rooted_cut_reflexive. }
  assert (degree_eq : forall c, degree D (GN c Gs) = levels (D c)).
  { intros c. cbn [degree].
    assert (sum0 : sum (degree D) Gs = 0).
    { clear selected. induction zeroes; [reflexivity|].
      change (degree D x + sum (degree D) l = 0). lia. }
    change (levels (D c) + sum (degree D) Gs = levels (D c)). lia. }
  exists Gs. split; [exact zeroes|]. split.
  - apply piece_label. constructor; [exact top|apply selected; reflexivity].
  - split.
    + rewrite degree_eq. destruct (whisk_disk_root_degrees Xs Z g fs ps width 0 ltac:(lia))
        as [_ [highest _]].
      now apply highest.
    + intros G piece_G degree_G. apply piece_label in piece_G.
      inversion piece_G as [|? ? ? ? c Bs included branches]; subst.
      change (generator_children F Bs) in branches. apply selected in branches as ->.
      rewrite degree_eq in degree_G.
      apply (Permutation_in c globe_labels), in_seq in included.
      assert (below : c < S (2 * dim (Hom (Some (Xs,Z)) g fs))).
      { change (c < S (2 * dim H)). lia. }
      destruct (whisk_disk_root_degrees Xs Z g fs ps width c below) as [_ [highest _]].
      fold D H in highest.
      apply highest in degree_G as ->. reflexivity.
Qed.

Local Lemma firstn_seq_bounded o k n : n <= k -> firstn n (seq o k) = seq o n.
Proof.
  revert o k. induction n as [|n IH]; intros o [|k] bound; cbn [seq firstn]; try reflexivity; try lia.
  f_equal. apply IH. lia.
Qed.

Lemma plug_forest_prefix name o m i k ps g : g <= k ->
  firstn g (plug_forest name o m i k ps) = plug_forest name o m i g (firstn g ps).
Proof.
  revert o m i k ps. induction g as [|g IH]; intros o m i [|k] [|[[Ws f]|] ps] bound;
    cbn [firstn plug_forest]; try reflexivity; try lia.
  - cbn [seq map]. f_equal. now rewrite firstn_map, firstn_seq_bounded by lia.
  - f_equal. apply IH. lia.
  - f_equal. apply IH. lia.
Qed.

Lemma numbered_plugs_prefix o m ps g :
  firstn g (numbered_plugs o m ps) = numbered_plugs o m (firstn g ps).
Proof.
  revert o m ps. induction g as [|g IH]; intros o m [|[[Ws f]|] ps];
    cbn [numbered_plugs firstn]; try reflexivity; now rewrite IH.
Qed.

Lemma generator_child_leaves :
  (forall T G, generator_labels T G -> leaves G = length (tree_inputs T)) /\
  (forall Ts Gs, generator_children Ts Gs ->
    forall i, sum leaves (firstn i Gs) = length (flat_map tree_inputs (firstn i Ts))).
Proof.
  apply generator_labels_mutual_ind.
  - reflexivity.
  - intros P g Y Ts c Gs _ children IH.
    assert (size : length Gs = length Ts) by (clear IH; induction children; cbn [length]; congruence).
    specialize (IH (length Ts)).
    rewrite <- size, firstn_all, size, firstn_all in IH. exact IH.
  - now intros [|i].
  - intros T G Ts Gs head count children IH [|i]; [reflexivity|].
    change (leaves G + sum leaves (firstn i Gs) = length (tree_inputs T ++ flat_map tree_inputs (firstn i Ts))).
    now rewrite length_app, count, IH.
Qed.
