(* Pasting and the identity contraction for the generic tensor context. *)
From CaTTExp.Kernel Require Import VariableNames.
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowTensorMapCoherence ArrowTensorMapShape ArrowTensorTemplate
  ContractionIdentity ReflexivityDirected ReflexivityTemplate Substitution.
Import ListNotations.

Local Lemma template_faces_directed left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  all_to (ty_of (Hom (Some (left ++ X :: right,Z)) (length left) fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind; [intros _; exact I|].
  intro directed. apply Forall_app in directed as [prior last].
  pose proof (Forall_inv last) as kind. cbn in kind. subst k.
  change (all_to (ty_of (with_face (Hom (Some (left ++ X :: right,Z)) (length left) fs) To t u))).
  rewrite reflexivity_type_add_face. cbn [all_to]. auto.
Qed.

Theorem arrow_tensor_template_pasting left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  pasting (arrow_tensor_template_look H) (arrow_tensor_template_names H).
Proof.
  intros directed. cbn zeta. set (H := Hom _ _ _).
  set (D := arrow_tensor_template_look H). set (o := arrow_tensor_template_output H).
  set (l := length left). set (r := length right).
  set (L := arrow_map_left o l r). set (R := arrow_map_right o r).
  set (slot := arrow_map_slot o r).
  set (A := arrow_map_nullary (3 + 2 * dim H) r).
  set (A1 := arrow_map_nullary (2 + 2 * dim H) r).
  set (A2 := arrow_map_nullary (1 + 2 * dim H) r).
  set (prefix := [cell To 0 A (var 1) (var 0); A1; A2]).
  assert (context : arrow_tensor_template_ctx H = prefix ++ reflexivity_context H)
    by (unfold prefix, A, A1, A2, H, r; apply arrow_tensor_template_context).
  assert (gap : gap_of H <= length (inputs H)).
  { unfold H. cbn [gap_of inputs base_of]. rewrite length_app. lia. }
  destruct (ReflexivityDirected.reflexivity_directed_ladder H prefix
    (template_faces_directed left X right Z fs directed) gap) as (G & args & Y & globe & output & inputs & _ & outer_names).
  rewrite <- context in globe, output, inputs. fold D in globe, output, inputs.
  change (reflexivity_globe D l 3 (maps (map var args) (var Y)) G) in globe.
  change (Permutation (Y :: globe_vars G ++ args) (seq 3 (length (reflexivity_context H)))) in outer_names.
  assert (tip : base_of (view (D 3)) = Some (map var args, var Y)).
  { exact (Logic.proj2 (ReflexivityDirected.reflexivity_globe_value_at_tip _ _ _ _ _ globe I)). }
  destruct (arrow_tensor_template_lookup_declarations left X right Z fs) as (declare & objects).
  fold H D o l r in declare, objects.
  assert (bound : 3 <= 3 < o) by (unfold o, arrow_tensor_template_output; lia).
  pose proof (Logic.proj1 (declare 3 bound)) as row.
  change (base_of (view (D 3)) = Some (map var (L ++ slot :: R), var o)) in row.
  rewrite tip in row. injection row as word same. subst Y.
  apply (f_equal VariableNames.names) in word. rewrite !GeneratorChecks.names_vars in word.
  injection word as ->.
  destruct (arrow_tensor_template_interval_lookup left X right Z fs) as (arrow & finish & start).
  fold H D o r in arrow, finish, start.
  pose (P := Glob 2 [(Glob 0 [], 1)]).
  pose (inner := Vertex P 0 slot []).
  pose (children := map Edge L ++ inner :: map Edge R).
  exists (Vertex G l o children). split.
  - apply planar_vertex; [exact output| | |].
    + unfold children. rewrite length_app, length_map. cbn [length].
      unfold L, arrow_map_left. rewrite length_rev, length_seq. lia.
    + assert (word : map (fun T => var (root T)) children = map var (L ++ slot :: R)).
      { unfold children. rewrite !map_app. cbn [map inner root]. now rewrite !map_map. }
      rewrite word. exact (ReflexivityDirected.reflexivity_globe_is_globular _ _ _ _ _ globe).
    + unfold children. apply Forall_app. split.
      * apply ArrowTensorMapCoherence.arrow_planar_edges. intros i present.
        apply objects. pose proof (arrow_map_external_range o l r i (in_or_app _ _ _ (or_introl present))). lia.
      * constructor.
        -- unfold inner. apply planar_vertex; [apply objects; unfold slot, arrow_map_slot; lia|lia| |constructor].
           unfold P. constructor; [exact start|]. constructor; [|exact finish|constructor].
           constructor; [exact arrow|constructor].
        -- apply ArrowTensorMapCoherence.arrow_planar_edges. intros i present.
           apply objects. pose proof (arrow_map_external_range o l r i (in_or_app _ _ _ (or_intror present))). lia.
  - cbn [tree_vars]. unfold children. rewrite flat_map_app, ArrowTensorMapCoherence.arrow_tree_edge_vars.
    cbn [flat_map inner tree_vars P globe_vars app].
    rewrite ArrowTensorMapCoherence.arrow_tree_edge_vars.
    change (Permutation (o :: globe_vars G ++ L ++ slot :: [2;0;1] ++ R)
      (arrow_tensor_template_names H)).
    assert (name_order : (o :: globe_vars G ++ L ++ slot :: [2;0;1] ++ R) =
      (o :: globe_vars G ++ L ++ [slot]) ++ [2;0;1] ++ R).
    { cbn [app]. now rewrite <- !app_assoc. }
    rewrite name_order.
    eapply Permutation_trans; [apply Permutation_app_swap_app|].
    unfold arrow_tensor_template_names. rewrite context, length_app.
    change (Permutation ([2;0;1] ++ (o :: globe_vars G ++ L ++ [slot]) ++ R)
      (seq 0 (3 + length (reflexivity_context H)))).
    rewrite seq_app. apply Permutation_app.
    + exact (Permutation_middle [0;1] [] 2).
    + cbn [app]. rewrite <- !app_assoc. exact outer_names.
Qed.

Definition arrow_tensor_template_state H := State var (arrow_tensor_template_names H).

Lemma arrow_tensor_template_now H c :
  now (arrow_tensor_template_ctx H) (arrow_tensor_template_state H) c = arrow_tensor_template_look H c.
Proof. unfold now, arrow_tensor_template_look. apply sub_ty_identity. intro i. reflexivity. Qed.

Theorem arrow_tensor_template_ct left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  ct (arrow_tensor_template_ctx H) (arrow_tensor_template_state H).
Proof.
  intros directed. cbn zeta. set (H := Hom _ _ _).
  assert (no_eq : Forall (fun A => ~ is_eq A) (arrow_tensor_template_ctx H)).
  { unfold H. rewrite arrow_tensor_template_context.
    constructor; [exact (fun impossible => impossible)|].
    constructor; [exact (fun impossible => impossible)|].
    constructor; [exact (fun impossible => impossible)|].
    apply ReflexivityDirected.reflexivity_directed_context_declarations. now apply template_faces_directed. }
  apply (equality_free_contraction _ _ no_eq).
  split; [reflexivity|exact (arrow_tensor_template_pasting left X right Z fs directed)].
Qed.

Lemma arrow_tensor_template_free_context left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  Forall operation_free_ty (arrow_tensor_template_ctx H).
Proof.
  cbn zeta. rewrite arrow_tensor_template_context.
  assert (nullary : forall o n, operation_free_ty (arrow_map_nullary o n)).
  { intros o n. unfold arrow_map_nullary. repeat constructor. }
  constructor.
  - constructor; [apply nullary|constructor|constructor].
  - constructor; [apply nullary|].
    constructor; [apply nullary|].
    exact (Logic.proj1 (reflexivity_template_operation_free _)).
Qed.
