(* Declaration rows of assignments, identities and renamings. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence VariableNames.
From CaTTExp.Facts Require Import PlanarAssignments PlanarDiagramDefinitions.
Import ListNotations.

Definition assignment_diagram_rows (D : look) (rho : nat -> nat) (v : nat -> list gcell)
    (c i : nat) (side : bool) : list gcell :=
  match D c with
  | star => point_rows [GE (rho c)] i side
  | _ =>
      match base_of (view (D c)) with
      | Some (args, _) =>
          match VariableNames.names args with
          | Some ins => flat_map (image v) (declaration_rows (D c) c ins i side)
          | None => []
          end
      | None => []
      end
  end.

Definition planar_identity_assignment (D : look) (c : nat) : list gcell :=
  match base_of (view (D c)) with
  | None => [GE c]
  | Some (ins, _) =>
      match VariableNames.names ins with
      | Some names => [GN c (map GE names)]
      | None => []
      end
  end.

Definition planar_renaming_values D rho c :=
  map (rename_generator rho) (planar_identity_assignment D c).
