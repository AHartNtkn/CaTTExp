(* Assemble a coherent argument assignment from its object, map and
   directed-cell values. The directed ends are names in the pasting. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CellImageBoundary ImageNodeBoundary KernelPieces
  MapPreservingImageAssignment PastingOrder PlanarCellImage PlanarMapSubstitution
  SimultaneousWhiskGeneratorZero SimultaneousWhiskValueVariables.
From CaTTExp.Facts Require Import TypedOperationFreeValues ValueImageSubstitution.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Lemma pasting_directed_endpoints D xs c g A t u :
  pasting D xs -> In c xs -> D c = cell To g A t u ->
  exists a b, t = var a /\ u = var b /\
    In a xs /\ In b xs /\ D a = A /\ D b = A.
Proof.
  intros (T & planar_T & names) declared type.
  pose proof (Permutation_in c (Permutation_sym names) declared) as inside.
  destruct (planar_declaration_site D T c planar_T inside)
    as [object|(P & h & Y & Ts & vertex & globe & local & _)].
  { congruence. }
  destruct (PastingOrder.globe_cell_order D h _ _ P c To g A t u globe local type)
    as (a & b & -> & -> & -> & belongs_a & belongs_b & type_a & type_b & _).
  destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T _ planar_T vertex)
    as [_ contained].
  exists a, b. repeat split; try assumption.
  - apply (Permutation_in a names), contained. right. apply in_or_app. now left.
  - apply (Permutation_in b names), contained. right. apply in_or_app. now left.
Qed.

Section ArgumentAssignment.
Context (D E : look) (xs ys : list nat) (rho : nat -> nat) (v : nat -> list gcell).
Context (source : pasting D xs).
Context (objects : forall X, In X xs -> D X = star ->
  In (rho X) ys /\ E (rho X) = star /\ v X = [GE (rho X)]).
Context (maps_at : forall c ins out, In c xs -> D c = maps (map var ins) (var out) ->
  is_map E ys (map rho ins) (rho out) (v c)).
Context (cells_at : forall c g A a b ins out,
  In c xs -> D c = cell To g A (var a) (var b) ->
  base_of (view A) = Some (map var ins, var out) ->
  is_cell E ys g (map rho ins) (rho out) (S (levels A)) (v a) (v b) (v c)).

Local Lemma assigned_name c :
  In c xs ->
  local_name_image_boundary D E v c /\
  (forall ins out, base_of (view (D c)) = Some (map var ins, var out) ->
    Forall (fun H => piece E ys H (map rho ins) (rho out) /\
      degree E H = levels (D c) /\ stands E (gap_of (view (D c))) 0 H) (v c)).
Proof.
  intros declared.
  destruct (pasting_lookup_classification D xs source c declared)
    as [object|(ins & out & declared_base & directed)].
  - destruct (objects c declared object) as (_ & _ & value).
    split.
    + apply local_name_boundary_degree_zero; rewrite ?object, ?value; repeat constructor.
    + now rewrite object.
  - destruct (D c) as [|inputs output|kind g A t u] eqn:shape.
    + discriminate.
    + cbn [view base_of] in declared_base.
      injection declared_base as -> ->.
      destruct (maps_at c ins out declared shape) as (G & value & piece_G & degree_G).
      split.
      * apply local_name_boundary_degree_zero; [now rewrite shape|]. rewrite value. now constructor.
      * intros other_ins other_out base. cbn [view base_of] in base.
        injection base as ins_eq <-.
        apply PlanarMapSubstitution.map_var_names_injective in ins_eq. subst other_ins.
        rewrite value. constructor; [|constructor]. split; [exact piece_G|].
        split; [exact degree_G|]. now apply (proj2 (zero_degree_piece_boundary_and_gap E G degree_G)).
    + destruct directed as [-> _].
      destruct (pasting_directed_endpoints D xs c g A t u source declared shape)
        as (a & b & -> & -> & _ & _ & _ & _).
      change (base_of (view A) = Some (map var ins, var out)) in declared_base.
      pose proof (cells_at c g A a b ins out declared shape declared_base) as cell.
      split.
      * exact (local_name_boundary_from_cell D E ys v c A g a b _ _ shape cell).
      * intros other_ins other_out base.
        change (base_of (view A) = Some (map var other_ins, var other_out)) in base.
        rewrite declared_base in base. injection base as ins_eq <-.
        apply PlanarMapSubstitution.map_var_names_injective in ins_eq. subst other_ins.
        exact (proj1 (proj2 (proj2 cell))).
Qed.

Theorem map_preserving_assignment_from_cells :
  map_preserving_generator_image_assignment D xs E ys rho v /\
  (forall c, In c xs -> local_name_image_boundary D E v c).
Proof.
  split; [constructor|].
  - constructor; [exact objects|].
    intros c ins out declared base _. exact (proj2 (assigned_name c declared) ins out base).
  - exact maps_at.
  - intros c declared. exact (proj1 (assigned_name c declared)).
Qed.
End ArgumentAssignment.

Record coherence_argument_certificate D E ys rho (args : nat -> tm) c z : Prop := {
  certified_argument : assigned_value_of E ys (args c) z;
  certified_object : D c = star ->
    In (rho c) ys /\ E (rho c) = star /\ z = [GE (rho c)];
  certified_map : forall ins out, D c = maps (map var ins) (var out) ->
    is_map E ys (map rho ins) (rho out) z;
  certified_cell : forall g A a b ins out,
    D c = cell To g A (var a) (var b) ->
    base_of (view A) = Some (map var ins, var out) ->
    exists left right, value_of E ys (args a) left /\ value_of E ys (args b) right /\
      is_cell E ys g (map rho ins) (rho out) (S (levels A)) left right z
}.

Local Lemma image_cell_endpoints_permutation E ys g ins out n a b a' b' z :
  Permutation a a' -> Permutation b b' ->
  is_cell E ys g ins out n a b z -> is_cell E ys g ins out n a' b' z.
Proof.
  intros left right (inputs & output & pieces & boundary_eq).
  repeat split; try assumption.
  transitivity (part E false z ++ a).
  - apply Permutation_app_head, Permutation_sym, left.
  - transitivity (part E true z ++ b); [exact boundary_eq|].
    now apply Permutation_app_head.
Qed.

Theorem choose_coherence_argument_assignment D xs E ys rho args :
  pasting D xs ->
  (forall c, In c xs -> exists z, coherence_argument_certificate D E ys rho args c z) ->
  (forall c, In c xs -> forall z z', value_of E ys (args c) z ->
    value_of E ys (args c) z' -> Permutation z z') ->
  exists v, (forall c, In c xs -> assigned_value_of E ys (args c) (v c)) /\
    map_preserving_generator_image_assignment D xs E ys rho v /\
    (forall c, In c xs -> local_name_image_boundary D E v c).
Proof.
  intros pasted arguments unique.
  destruct (choose_on_names [] _ _ arguments) as (v & selected).
  assert (certified : forall c, In c xs -> assigned_value_of E ys (args c) (v c)).
  { intros c declared. exact (certified_argument _ _ _ _ _ _ _ (selected c declared)). }
  exists v. split; [exact certified|].
  apply map_preserving_assignment_from_cells; [exact pasted| | |].
  - intros X declared object.
    exact (certified_object _ _ _ _ _ _ _ (selected X declared) object).
  - intros c ins out declared map.
    exact (certified_map _ _ _ _ _ _ _ (selected c declared) ins out map).
  - intros c g A a b ins out declared type base.
    destruct (pasting_directed_endpoints D xs c g A (var a) (var b) pasted declared type)
      as (a' & b' & face_a & face_b & known_a & known_b & _ & _).
    injection face_a as <-. injection face_b as <-.
    destruct (certified_cell _ _ _ _ _ _ _ (selected c declared) g A a b ins out type base)
      as (left & right & value_a & value_b & formed).
    eapply image_cell_endpoints_permutation; [| |exact formed].
    + apply (unique a known_a); [exact value_a|]. now apply assigned_value_is_value, certified.
    + apply (unique b known_b); [exact value_b|]. now apply assigned_value_is_value, certified.
Qed.
