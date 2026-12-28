(* Each kernel face changes exactly one vertex label in the input word. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
From CaTTExp.Facts Require Import BoundaryFaces BoundarySlots BoundaryWord GeneratorWord GeneratorGapUniqueness PieceGapLabels.
Import ListNotations.

Definition apply_change label T (change : signed_change) :=
  let '(s,Y,next) := change in (s,relabel (label_change label Y next) T).

Local Lemma root_in_vertex_vars T Y :
  In Y (map root (tree_vertices T)) -> In Y (tree_vars T).
Proof.
  induction T as [X|P h Z Ts IH] using nested_tree_ind; [contradiction|].
  intros [<-|inside]; [now left|].
  apply in_map_iff in inside as (V & <- & inside).
  apply in_flat_map in inside as (U & child & vertex).
  right. apply in_or_app. right. apply in_flat_map. exists U. split; [exact child|].
  apply ((proj1 (Forall_forall _ _) IH) U child). now apply in_map.
Qed.

Local Lemma relabel_unchanged label T Y next :
  ~ In Y (tree_vars T) -> relabel (label_change label Y next) T = relabel label T.
Proof.
  intros absent. apply relabel_agrees. intros V inside.
  assert (Z_in : In (root V) (map root (tree_vertices T))) by now apply in_map.
  unfold label_change. destruct (root V =? Y) eqn:same; [|reflexivity].
  apply Nat.eqb_eq in same. subst. exfalso. exact (absent (root_in_vertex_vars T _ Z_in)).
Qed.

Local Lemma relabel_forest_unchanged label Ts Y next :
  ~ In Y (flat_map tree_vars Ts) ->
  map (relabel (label_change label Y next)) Ts = map (relabel label) Ts.
Proof.
  intros absent. apply map_ext_in. intros U child. apply relabel_unchanged.
  intro present. apply absent, in_flat_map. now exists U.
Qed.

Local Lemma relabel_node_change label P h Y Ts next :
  NoDup (tree_vars (Vertex P h Y Ts)) ->
  relabel (label_change label Y next) (Vertex P h Y Ts) = GN next (map (relabel label) Ts).
Proof.
  intro distinct. inversion distinct as [|? ? absent _]; subst.
  cbn [relabel]. unfold label_change at 1. rewrite Nat.eqb_refl.
  f_equal. apply relabel_forest_unchanged. intro present. apply absent, in_or_app. now right.
Qed.

Local Lemma disjoint_append {A} (left right : list A) x :
  NoDup (left ++ right) -> In x left -> ~ In x right.
Proof.
  induction left as [|y left IH]; cbn [app In]; [contradiction|].
  intros distinct [<-|inside] also.
  - inversion distinct as [|? ? fresh tail]; subst. apply fresh, in_or_app. now right.
  - inversion distinct as [|? ? fresh tail]; subst. exact (IH tail inside also).
Qed.

Local Lemma disjoint_middle {A} (left middle right : list A) Y :
  NoDup (left ++ middle ++ right) -> In Y middle -> ~ In Y left /\ ~ In Y right.
Proof.
  intros distinct belongs. split; intro duplicate.
  - eapply disjoint_append; [exact distinct|exact duplicate|].
    apply in_or_app. now left.
  - apply NoDup_app_remove_l in distinct.
    eapply disjoint_append; eassumption.
Qed.

Local Lemma relabel_slot_change label P h Y pre U post Z next :
  NoDup (tree_vars (Vertex P h Y (pre ++ U :: post))) ->
  In Z (map root (tree_vertices U)) ->
  relabel (label_change label Z next) (Vertex P h Y (pre ++ U :: post)) =
    GN (label Y) (map (relabel label) pre ++ relabel (label_change label Z next) U :: map (relabel label) post).
Proof.
  intros distinct belongs. apply root_in_vertex_vars in belongs.
  change (NoDup (Y :: globe_vars P ++ flat_map tree_vars (pre ++ U :: post))) in distinct.
  inversion distinct as [|? ? fresh rest]; subst.
  rewrite flat_map_app in rest, fresh. cbn [flat_map] in rest, fresh.
  apply NoDup_app_remove_l in rest.
  destruct (disjoint_middle _ _ _ Z rest belongs) as [left right].
  assert (different : (Y =? Z) = false).
  { apply Nat.eqb_neq. intros ->. apply fresh, in_or_app. right. apply in_or_app. right.
    apply in_or_app. now left. }
  cbn [relabel]. rewrite map_app. cbn [map]. unfold label_change at 1.
  now rewrite different, !relabel_forest_unchanged.
Qed.

Local Lemma word_weight_relabel D label T :
  vertex_word_weight D label (vertex_word T) = degree D (relabel label T).
Proof.
  unfold vertex_word.
  rewrite (vertex_word_weight_perm D label _ _ (word_vertices_exact T)), relabel_degree.
  reflexivity.
Qed.

Local Lemma forest_word_weight_relabel D label Ts :
  vertex_word_weight D label (forest_word Ts) = sum (degree D) (map (relabel label) Ts).
Proof.
  induction Ts as [|T Ts IH]; [reflexivity|].
  change (vertex_word_weight D label (vertex_word T ++ forest_word Ts) =
    degree D (relabel label T) + sum (degree D) (map (relabel label) Ts)).
  now rewrite vertex_word_weight_app, word_weight_relabel, IH.
Qed.

Local Lemma map_flat_map {A B C} (f : B -> C) (g : A -> list B) xs :
  map f (flat_map g xs) = flat_map (fun x => map f (g x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite map_app, IHxs]. Qed.

Local Lemma flat_map_pointwise_permutation {A B} (f g : A -> list B) xs :
  (forall x, In x xs -> Permutation (f x) (g x)) -> Permutation (flat_map f xs) (flat_map g xs).
Proof.
  induction xs as [|x xs IH]; intros each; [reflexivity|].
  cbn [flat_map]. apply Permutation_app; [apply each; now left|].
  apply IH. intros y present. apply each. now right.
Qed.

Local Lemma equal_permutation {A} (xs ys : list A) : xs = ys -> Permutation xs ys.
Proof. now intros ->. Qed.

Local Lemma local_label_gap D P h Y Ts label :
  globular D h (maps (map (fun T => var (root T)) Ts) (var Y)) P ->
  In (label Y) (globe_vars P) ->
  (gap_of (view (D (label Y))) = h) \/
  (levels (D (label Y)) = 0 /\ name_boundary D (label Y) = []).
Proof.
  intros typed inside.
  destruct (globular_local_faces _ _ _ _ typed _ inside) as [base|(B & a & b & cell_type & _)].
  - now right; unfold name_boundary; rewrite base.
  - now left; rewrite cell_type.
Qed.

Theorem kernel_boundary_word D T label :
  planar D T -> NoDup (tree_vars T) -> vertex_assignment T label ->
  Permutation (map (apply_change label T) (word_changes D label false (vertex_word T)))
              (boundary D (relabel label T)).
Proof.
  induction T as [X|P h Y Ts IH] using nested_tree_ind; intros typed distinct assignment;
    [reflexivity|].
  inversion typed as [|? ? ? ? _ sized globe children]; subst.
  assert (label_inside : In (label Y) (globe_vars P)) by (apply (assignment (Vertex P h Y Ts)); now left).
  pose proof (local_label_gap D P h Y Ts label globe label_inside) as label_gap.
  eapply Permutation_trans.
  { apply Permutation_map, word_node_slots. exact sized. }
  rewrite map_app. cbn [relabel]. rewrite boundary_node_slots, list_slots_map, flat_map_mapped.
  apply Permutation_app.
  - apply equal_permutation. unfold word_node_changes, local_boundary.
    rewrite map_map, firstn_map, <- forest_word_weight_relabel.
    destruct label_gap as [same|(zero & empty)].
    + rewrite same. apply map_ext. intros [s next]. cbn [apply_change].
      now rewrite relabel_node_change.
    + now rewrite empty.
  - rewrite map_flat_map. apply flat_map_pointwise_permutation.
    intros [[pre U] post] slot. apply list_slot_shape in slot.
    assert (child : In U Ts).
    { rewrite slot. apply in_or_app. right. now left. }
    assert (typed_U : planar D U) by exact ((proj1 (Forall_forall _ _) children) U child).
    assert (distinct_U : NoDup (tree_vars U)).
    { inversion distinct as [|? ? _ tail]; subst.
      rewrite flat_map_app in tail. cbn [flat_map] in tail.
      apply NoDup_app_remove_l in tail. apply NoDup_app_remove_l in tail.
      now apply NoDup_app_remove_r in tail. }
    assert (assigned_U : vertex_assignment U label).
    { intros V inside. apply assignment. right. apply in_flat_map. now exists U. }
    cbn [word_slot_changes embedded_boundary]. rewrite length_map, <- forest_word_weight_relabel, view_dimension.
    assert (same_phase :
      (if length pre <? h then vertex_word_weight D label (forest_word pre)
       else vertex_word_weight D label (forest_word pre) + levels (D (label Y))) =
      (if length pre <? gap_of (view (D (label Y))) then vertex_word_weight D label (forest_word pre)
       else vertex_word_weight D label (forest_word pre) + levels (D (label Y)))).
    { destruct label_gap as [same|(zero & _)]; [now rewrite same|].
      rewrite zero, Nat.add_0_r. now destruct (length pre <? h), (length pre <? gap_of (view (D (label Y)))). }
    rewrite <- same_phase.
    set (phase := Nat.odd _). replace phase with (xorb false phase) at 1 by reflexivity.
    rewrite word_changes_shift, map_map.
    etransitivity; [|apply Permutation_map, ((proj1 (Forall_forall _ _) IH) U child typed_U distinct_U assigned_U)].
    rewrite map_map. apply equal_permutation. apply map_ext_in.
    intros [[s Z] next] occurs; cbn [shift_change apply_change].
    apply word_changes_roots in occurs. rewrite slot in distinct |- *.
    unfold vertex_word in occurs.
    eapply Permutation_in in occurs; [|apply Permutation_map, word_vertices_exact].
    now rewrite relabel_slot_change.
Qed.
