(* Certified declaration images and the assignments of coherence arguments. *)
From Stdlib Require Import Lists.List ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex.
Import ListNotations.
Local Open Scope Z_scope.

Definition name_boundary (D : look) c : list (bool * nat) :=
  match D c with
  | cell _ _ _ (var a) (var b) => [(false, b); (true, a)]
  | _ => []
  end.

Definition signed_cells (p : list (bool * gcell)) : chain gcell :=
  map (fun '(s, G) => (G, if (s : bool) then -1 else 1)) p.

Definition chain_boundary D z : chain gcell :=
  flat_map (fun G => signed_cells (boundary D G)) z.

Definition local_name_image_boundary D E v c : Prop :=
  chain_eq (chain_boundary E (v c))
    (extend (fun n => positive_chain (v n)) (map (fun '(s,n) => (n, if (s : bool) then -1 else 1))
      (name_boundary D c))).

Record generator_image_assignment D xs E ys (rho : nat -> nat) (v : nat -> list gcell) : Prop := {
  generator_object_image : forall X, In X xs -> D X = star ->
    In (rho X) ys /\ E (rho X) = star /\ v X = [GE (rho X)];
  generator_chain_image : forall c ins out, In c xs ->
    base_of (view (D c)) = Some (map var ins, var out) -> all_to (D c) ->
    Forall (fun G => piece E ys G (map rho ins) (rho out) /\ degree E G = levels (D c) /\
      stands E (gap_of (view (D c))) 0 G) (v c)
}.

Record map_preserving_generator_image_assignment D xs E ys (rho : nat -> nat)
    (v : nat -> list gcell) : Prop := {
  map_preserving_generators : generator_image_assignment D xs E ys rho v;
  generator_map_image : forall c ins out, In c xs ->
    D c = maps (map var ins) (var out) ->
    is_map E ys (map rho ins) (rho out) (v c)
}.

Record planar_assignment D E xs ys rho v : Prop := {
  planar_assignment_maps : map_preserving_generator_image_assignment D xs E ys rho v;
  planar_assignment_boundary : forall c, In c xs -> local_name_image_boundary D E v c
}.

Definition coherence_object_images (s : list tm) (x : nat) : nat :=
  match nth x s (var 0) with var y => y | _ => 0 end.

Definition compose_image_assignment (w v : nat -> list gcell) (x : nat) := flat_map (image w) (v x).

Fixpoint rename_generator (rho : nat -> nat) (G : gcell) : gcell :=
  match G with
  | GE X => GE (rho X)
  | GN c Gs => GN (rho c) (map (rename_generator rho) Gs)
  end.

Inductive value_args_complete : tm -> Prop :=
| complete_value_var x : value_args_complete (var x)
| complete_value_coh Θ A s : length s = length Θ ->
    Forall value_args_complete s -> value_args_complete (coh Θ A s).

Definition cell_value_args_complete A :=
  match A with
  | cell _ _ _ t u => value_args_complete t /\ value_args_complete u
  | _ => True
  end.

(* A kernel evaluation together with the generator assignment used at
   each coherence. Each surviving argument has a certificate of its own. *)
Inductive assigned_value_of (D : look) (xs : list nat) : tm -> list gcell -> Prop :=
| assigned_variable x z : value_of D xs (var x) z -> assigned_value_of D xs (var x) z
| assigned_coherence Θ A s st rho v z :
    length s = length Θ -> ct Θ st ->
    the_cell (now Θ st) (rest st) (sub_ty (kappa st) A) z ->
    generator_image_assignment (now Θ st) (rest st) D xs rho v ->
    (forall x, In x (rest st) -> assigned_value_of D xs (nth x s (var 0)) (v x)) ->
    assigned_value_of D xs (coh Θ A s) (flat_map (image v) z).
