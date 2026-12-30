(* The unique directed cell of the simultaneous input-whisking disk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence Rules.
From CaTTExp.Facts Require Import CompositeScope KernelPieces NamedScope NullaryWhiskCoherence
  SimultaneousWhiskCoherence SimultaneousWhiskDisk SimultaneousWhiskDiskContraction
  SimultaneousWhiskDiskEndpointValue SimultaneousWhiskDiskFree SimultaneousWhiskDiskLabels
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax SimultaneousWhiskDiskValues
  SimultaneousWhiskGeneratorZero SimultaneousWhiskLookup SimultaneousWhiskTemplate
  SimultaneousWhiskValueImages Substitution.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

(* Input vertices keep their labels under the two-place shift of a larger disk. *)

Local Lemma rename_edge_labels name next o k rho Gs :
  (forall j, o <= j < o+k -> rho (name j) = next j) ->
  generator_children (map (fun j => Edge (name j)) (seq o k)) Gs ->
  generator_children (map (fun j => Edge (next j)) (seq o k)) (map (rename_generator rho) Gs).
Proof.
  revert o Gs. induction k as [|k IH]; intros o Gs shifted labels.
  - inversion labels; subst. constructor.
  - cbn [seq map] in labels |- *. inversion labels as [|? G ? tail label rest]; subst.
    inversion label; subst. cbn [map rename_generator].
    constructor.
    + rewrite shifted by lia. constructor.
    + apply IH; [intros; apply shifted; lia|exact rest].
Qed.

Lemma rename_plug_forest_labels name next o m i k ps rho Gs :
  length ps <= k ->
  (forall j, i <= j < i+k -> rho (name j) = next j) ->
  (forall j, o <= j < o+plug_object_count ps -> rho (name j) = next j) ->
  (forall j, m <= j < m+plug_vertex_count ps -> rho (name j) = next j) ->
  generator_children (plug_forest name o m i k ps) Gs ->
  generator_children (plug_forest next o m i k ps) (map (rename_generator rho) Gs).
Proof.
  revert o m i k Gs. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] Gs width inputs objects maps labels;
    cbn [plug_forest] in labels |- *; try (cbn [length] in width; lia).
  - inversion labels; subst. constructor.
  - exact (rename_edge_labels name next i (S k) rho Gs inputs labels).
  - inversion labels as [|? G ? tail label rest]; subst.
    inversion label as [|? ? ? ? c children belongs bound]; subst.
    destruct belongs as [<-|[]]. cbn [map rename_generator].
    constructor.
    + rewrite maps by (cbn [plug_vertex_count]; lia).
      constructor; [now left|].
      apply (rename_edge_labels name next o (length Ws) rho children); [|exact bound].
      intros j in_Ws. apply objects. cbn [plug_object_count]. lia.
    + apply IH; [cbn [length] in width; lia| | | |exact rest].
      * intros j inside. apply inputs. lia.
      * intros j inside. apply objects. cbn [plug_object_count]. lia.
      * intros j inside. apply maps. cbn [plug_vertex_count]. lia.
  - inversion labels as [|? G ? tail label rest]; subst.
    inversion label; subst. cbn [map rename_generator].
    constructor.
    + rewrite inputs by lia. constructor.
    + apply IH; [cbn [length] in width; lia| |exact objects|exact maps|exact rest].
      intros j inside. apply inputs. lia.
Qed.

(* A root disk stands in the gap after the flattened initial inputs. *)

Local Lemma firstn_vs o k n : n <= k -> firstn n (vs o k) = vs o n.
Proof.
  unfold vs. intro width. rewrite firstn_map. now rewrite SimultaneousWhiskDiskLabels.firstn_seq_bounded.
Qed.

Lemma whisk_disk_generator_gap Xs Z g fs ps n Gs :
  g <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let a := length Xs in
  let F := plug_forest (level_name n) (S a) (S a + plug_object_count ps) 0 a ps in
  generator_children F Gs ->
  sum leaves (firstn g Gs) = whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H).
Proof.
  intros gap H a F labels.
  rewrite (Logic.proj2 generator_child_leaves F Gs labels g).
  unfold F. rewrite plug_forest_prefix by exact gap.
  unfold whisk_result_gap.
  change (gap_of (whisk_disk_hom ps H)) with g.
  change (inputs (whisk_disk_hom ps H)) with (vs 0 a).
  rewrite firstn_vs by exact gap. unfold whisk_disk_generic_plugs.
  change (length (inputs H)) with a. rewrite numbered_plugs_prefix.
  pose proof (plug_forest_inputs n (S a) (S a + plug_object_count ps) 0 g (firstn g ps)
    ltac:(rewrite length_firstn; lia)) as matches.
  apply (f_equal (@length tm)) in matches. now rewrite !length_map in matches.
Qed.

Lemma whisk_disk_top_stands Xs Z g fs ps x y Gs :
  length ps <= length Xs -> g <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H To x y in
  let C := whisk_disk_context ps K in
  let F := plug_forest (level_name (length C)) (S (length Xs)) (S (length Xs) + plug_object_count ps) 0 (length Xs) ps in
  generator_children F Gs ->
  Forall (fun G => degree (tyat C) G = 0) Gs ->
  stands (tyat C) (whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H)) 0 (GN 0 Gs).
Proof.
  intros width gap H K C F labels zero.
  set (D := tyat C) in *.
  assert (top : D 0 = cell To g (D 2) (var 2) (var 1)).
  { unfold D, C, K, H. rewrite whisk_disk_context_snoc.
    exact (Logic.proj2 (Logic.proj2 (ReflexivityDeclarations.reflexivity_ladder_lookup_snoc To g
      (whisk_disk_type ps H) (whisk_disk_argument_context ps H)))). }
  cbn [stands]. rewrite top. cbn [view gap_of Nat.add].
  split.
  - right. exact (whisk_disk_generator_gap Xs Z g fs ps (length C) Gs gap labels).
  - clear labels. generalize (0 : nat). induction zero as [|G Gs grade _ IH]; intro p; [reflexivity|].
    cbn beta iota zeta. split.
    + exact (Logic.proj2 (zero_degree_piece_boundary_and_gap D G grade) _ _).
    + apply IH.
Qed.

(* The unique directed cell denoted by the simultaneous input-whisking disk. *)

Definition whisk_disk_forest ps H :=
  let k := length (inputs H) in
  plug_forest (level_name (length (whisk_disk_context ps H))) (S k) (S k + plug_object_count ps) 0 k ps.

Definition whisk_disk_input_names ps H := flat_map tree_inputs (whisk_disk_forest ps H).
Definition whisk_disk_output_name ps H := level_name (length (whisk_disk_context ps H)) (length (inputs H)).

Local Lemma whisk_disk_selected_generator Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in let C := whisk_disk_context ps H in let D := tyat C in
  let N := seq 0 (length C) in
  let ins := whisk_disk_input_names ps H in let out := whisk_disk_output_name ps H in
  Forall (fun i => In i N) ins /\ In out N /\
  exists Gs,
    generator_children (whisk_disk_forest ps H) Gs /\
    (forall Fs, generator_children (whisk_disk_forest ps H) Fs -> Fs = Gs) /\
    Forall (fun G => degree D G = 0) Gs /\
    piece D N (GN 0 Gs) ins out /\ degree D (GN 0 Gs) = dim H /\
    (forall G, piece D N G ins out -> degree D G = dim H -> G = GN 0 Gs).
Proof.
  intros width gap directed H C D N ins out.
  destruct (simultaneous_whisk_directed_pasting Xs Z g fs ps width gap directed)
    as (P & _ & planar_tree & inventory).
  set (T := Vertex P g out (whisk_disk_forest ps H)).
  change (planar D T) in planar_tree. change (Permutation (tree_vars T) N) in inventory.
  assert (scope : List.incl (tree_vars T) N) by (intros i at_T; exact (Permutation_in i inventory at_T)).
  split.
  { apply Forall_forall. intros i member. apply scope, tree_inputs_declared, member. }
  split.
  { apply scope, (root_declared T). }
  destruct (whisk_disk_unique_degree_generator Xs Z g fs ps width gap directed)
    as (Gs & degrees & built & degree_top & unique).
  change (piece D N (GN 0 Gs) ins out) in built.
  assert (lab : generator_children (whisk_disk_forest ps H) Gs).
  { change (piece D N (GN 0 Gs) (tree_inputs T) (root T)) in built.
    apply (piece_on_connected_subtree _ _ T T) in built; try assumption.
    - now inversion built.
    - apply seq_NoDup.
    - apply connected_at_root, SimultaneousWhiskCoherence.rooted_cut_reflexive. }
  assert (unique_children : forall Fs, generator_children (whisk_disk_forest ps H) Fs -> Fs = Gs).
  { pose proof (plug_forest_unique_labels D (level_name (length C))
      (S (length Xs)) (S (length Xs) + plug_object_count ps) 0 (length Xs) ps) as choose.
    change (Forall (planar D) (whisk_disk_forest ps H) ->
      exists As, Forall (fun G => degree D G = 0) As /\ (forall Bs, generator_children (whisk_disk_forest ps H) Bs <-> Bs = As)) in choose.
    assert (typed_children : Forall (planar D) (whisk_disk_forest ps H)) by (inversion planar_tree; assumption).
    destruct (choose typed_children) as (As & _ & same).
    apply same in lab as ->. intros Fs found. now apply same. }
  exists Gs. repeat split; assumption.
Qed.

Local Lemma whisk_disk_forest_maps_to_next Xs Z g fs ps x y k last Gs :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H k x y in
  generator_children (whisk_disk_forest ps H) Gs ->
  generator_children (whisk_disk_forest ps K) (map (rename_generator (whisk_endpoint_name last)) Gs).
Proof.
  intros fit H K labels.
  set (n := length (whisk_disk_context ps H)).
  set (m := length (whisk_disk_context ps K)).
  assert (width : m = 2+n) by (unfold m, K, H; now rewrite whisk_disk_context_snoc).
  assert (shift : forall j, j < length (whisk_map_prefix (length Xs) ps) ->
    whisk_endpoint_name last (level_name n j) = level_name m j).
  { intros j inside.
    assert (size : n = length (whisk_map_levels (length Xs) ps) + 2 * length fs).
    { exact (whisk_disk_context_length Xs Z g fs ps). }
    rewrite whisk_map_levels_length in size. rewrite whisk_map_prefix_length in inside.
    unfold level_name.
    remember (n - 1 - j) as c.
    destruct c as [|c]; [lia|]. cbn [whisk_endpoint_name]. lia. }
  unfold whisk_disk_forest in *. change (length (inputs K)) with (length Xs).
  change (length (inputs H)) with (length Xs) in labels.
  fold n in labels. fold m.
  eapply (rename_plug_forest_labels (level_name n)); [exact fit| | | |exact labels].
  all: intros j inside; apply shift; rewrite whisk_map_prefix_length; lia.
Qed.

Local Lemma whisk_disk_result_base_shape Xs Z g ps :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g [] in
  whisk_disk_result ps H =
    maps (map var (whisk_disk_input_names ps H)) (var (whisk_disk_output_name ps H)).
Proof.
  intros width H.
  unfold H. rewrite whisk_disk_result_base. fold H.
  unfold whisk_map_result, whisk_disk_input_names, whisk_disk_forest, whisk_disk_output_name.
  unfold H. rewrite whisk_disk_context_base.
  unfold whisk_map_context. rewrite tel_ctx_length.
  set (n := length (whisk_map_levels (length Xs) ps)).
  change (maps
      (map (lower n) (flat_ins (vs 0 (length Xs))
        (numbered_plugs (S (length Xs)) (S (length Xs)+plug_object_count ps) ps)))
      (var (level_name n (length Xs))) =
    maps (map var (flat_map tree_inputs
      (plug_forest (level_name n) (S (length Xs)) (S (length Xs)+plug_object_count ps) 0 (length Xs) ps)))
      (var (level_name n (length Xs)))).
  now rewrite plug_forest_inputs.
Qed.

Local Lemma whisk_disk_the_cell_at_initial_state C A G :
  the_cell (tyat C) (seq 0 (length C)) A G ->
  let st := State var (seq 0 (length C)) in the_cell (now C st) (rest st) (sub_ty var A) G.
Proof.
  intros cell st. rewrite sub_ty_identity by (intro i; reflexivity).
  eapply the_cell_equal_lookup; [|exact cell].
  intros c. symmetry. apply sub_ty_identity. intro i. reflexivity.
Qed.

Theorem directed_whisk_disk_cell Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in
  let C := whisk_disk_context ps H in let D := tyat C in let N := seq 0 (length C) in
  exists Gs, generator_children (whisk_disk_forest ps H) Gs /\
    piece D N (GN 0 Gs) (whisk_disk_input_names ps H) (whisk_disk_output_name ps H) /\
    the_cell D N (whisk_disk_result ps H) [GN 0 Gs].
Proof.
  intros fit gap kinds active. induction fs as [|[[k x] y] fs IH] using rev_ind.
  - cbn zeta. set (H := Hom (Some (Xs,Z)) g []).
    destruct (whisk_disk_selected_generator Xs Z g [] ps fit gap kinds)
      as (ins & out & Gs & labels & _ & zero & built & degree_top & unique).
    exists Gs. split; [exact labels|]. split; [exact built|].
    unfold H. rewrite whisk_disk_result_base_shape by exact fit. fold H.
    apply Coherence.one_map. split.
    + exists (GN 0 Gs). repeat split; assumption || reflexivity.
    + intros z (G & -> & member & degree_G).
      rewrite (unique _ member degree_G). reflexivity.
  - apply Forall_app in kinds as [directed top]. pose proof (Forall_inv top) as kind.
    cbn in kind. subst k. cbn zeta.
    set (H := Hom (Some (Xs,Z)) g fs).
    set (K := with_face H To x y).
    change (Hom (Some (Xs,Z)) g (fs ++ [(To,x,y)])) with K.
    destruct (IH directed) as (Hs & H_labels & H_piece & H_cell).
    fold H in H_labels, H_piece, H_cell.
    destruct (whisk_disk_selected_generator Xs Z g (fs ++ [(To,x,y)]) ps fit gap
      ltac:(now apply Forall_app; split)) as (inputs & output & Gs & K_labels & same_labels & zero & K_piece & degree_top & unique).
    change (Hom (Some (Xs,Z)) g (fs ++ [(To,x,y)])) with K in inputs, output, K_labels, same_labels, zero, K_piece, degree_top, unique.
    set (C := whisk_disk_context ps K) in *. set (E := tyat C) in *.
    set (N := seq 0 (length C)) in *.
    exists Gs. split; [exact K_labels|]. split; [exact K_piece|].
    pose proof (whisk_disk_result_snoc Xs Z g fs ps To x y active) as result_step.
    cbn zeta in result_step. fold H K in result_step. rewrite result_step.
    assert (value : forall last : bool, value_of E N
      (coh (whisk_disk_context ps H) (whisk_disk_result ps H)
        (var (if last then 1 else 2) :: vs 3 (length (whisk_disk_levels ps H))))
      [GN (if last then 1 else 2) Gs]).
    { intro last.
      pose proof (whisk_disk_lower_endpoint_value Xs Z g fs ps x y last (GN 0 Hs)
        (whisk_disk_input_names ps H) (whisk_disk_output_name ps H) fit gap directed active H_piece
        (whisk_disk_the_cell_at_initial_state _ _ _ H_cell)) as evaluated.
      cbn zeta in evaluated. fold H in evaluated.
      pose proof (whisk_disk_lower_endpoint Xs Z g fs ps last active) as lowered.
      cbn zeta in lowered. fold H in lowered. rewrite lowered in evaluated.
      assert (selected : map (rename_generator (whisk_endpoint_name last)) Hs = Gs).
      { apply same_labels. exact (whisk_disk_forest_maps_to_next Xs Z g fs ps x y To last Hs fit H_labels). }
      cbn [rename_generator whisk_endpoint_name] in evaluated. now rewrite selected in evaluated. }
    destruct (whisk_disk_result_domain_shape Xs Z g fs ps x y To fit) as [domain levels].
    fold H K C in domain, levels.
    change (base_of (view (whisk_disk_result_domain ps H)) =
      Some (map var (whisk_disk_input_names ps K), var (whisk_disk_output_name ps K))) in domain.
    eapply Coherence.one_cell; [exact domain|exact (value false)|exact (value true)|].
    rewrite levels.
    unfold K in degree_top, unique. rewrite with_face_dimension in degree_top, unique.
    eapply singleton_cell_unique with (G := GN 0 Gs); try eassumption.
    + exact (whisk_disk_top_stands Xs Z g fs ps x y Gs fit gap K_labels zero).
    + change (part E false [GN 0 Gs] = [GN 1 Gs]).
      unfold part. cbn [flat_map].
      pose proof (whisk_disk_top_boundary Xs Z g fs ps x y Gs zero) as boundary_step.
      fold H K C E in boundary_step. now rewrite boundary_step.
    + change (part E true [GN 0 Gs] = [GN 2 Gs]).
      unfold part. cbn [flat_map].
      pose proof (whisk_disk_top_boundary Xs Z g fs ps x y Gs zero) as boundary_step.
      fold H K C E in boundary_step. now rewrite boundary_step.
    + discriminate.
Qed.

Theorem directed_whisk_disk_coherent Xs Z g fs ps :
  length ps <= length Xs -> g <= length Xs ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in
  coherent (whisk_disk_context ps H) (whisk_disk_result ps H).
Proof.
  intros fit gap directed active H.
  split.
  - unfold H. destruct fs as [|[[k x] y] fs] using rev_ind.
    + now rewrite whisk_disk_result_base_shape by exact fit; discriminate.
    + change (Hom (Some (Xs,Z)) g (fs ++ [(k,x,y)])) with (with_face (Hom (Some (Xs,Z)) g fs) k x y).
      now rewrite whisk_disk_result_snoc by exact active; discriminate.
  - split; [apply whisk_disk_context_free|].
    split; [now apply whisk_disk_result_free|].
    set (C := whisk_disk_context ps H).
    exists (State var (seq 0 (length C))). split.
    + exact (directed_whisk_disk_contraction Xs Z g fs ps fit gap directed).
    + destruct (directed_whisk_disk_cell Xs Z g fs ps fit gap directed active) as (Gs & labels & piece & cell).
      exists [GN 0 Gs]. now apply whisk_disk_the_cell_at_initial_state.
Qed.
