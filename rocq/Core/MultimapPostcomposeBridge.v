(* Compare closed unary composition at a binary list with the planar
   composition. Determine both from their unit at the identity map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.StructureNames Core.Structures.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.TensorLabelProjection Core.TensorMaps Core.MultimapPostcomposeUnit.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation E := TensorLabelProjection.tensor_signature.
Local Abbreviation Sr := (ConeLists.lst mm [v 0; v 1]).
Local Abbreviation A0 := (hom Sr (v 2)).
Local Abbreviation nat_ix := (nat_head st cell bare_same mm 2 E 3 A0).
Local Abbreviation nat_name := (st (mk_st s_nat true 2 0)).

Definition postcompose_bridge_context := extend (extend E star) (ob 2 4).
Local Definition source := ids (K := K) 4.
Local Definition carrier := fun _ : nat => v 5.
Local Definition old := comp Sr (v 2) (v 3) (v 4) (v 5).
Local Definition new := multimap_post (v 0) (v 1) (v 2) (v 4) (v 3) (v 5).
Local Definition moved := former nat_name nat_ix
  (prefix_args 2 E 3 source (subs [v 0; v 1; v 4]) carrier carrier TensorMaps.center).
Local Definition args center := prefix_args 2 E 4 source
  (subs [v 0; v 1; v 4; moved]) carrier
  (fun _ => refl_ cell (hom Sr (v 4)) moved) center.

Local Definition raw_comparison :=
  former nat_name (usual_index st cell bare_same mm 2 E 3 A0) (args TensorMaps.generator_unit).

Local Definition planar_index :=
  match usual_index st cell bare_same mm 2 E 3 A0 with
  | d_ctx E ls (d_ty (eqv H lhs0 _) tail) =>
      d_ctx E ls (d_ty (eqv H lhs0 (multimap_post (v 0) (v 1) (v 2) (v 4) (v 3) (v 6))) tail)
  | ix => ix
  end.

Local Definition center_to_planar :=
  let raw_unit := one_r cell (mp Sr (v 2) (v 3)) in
  let first := eqn Sr (v 2) TensorMaps.initial (lhs raw_unit) TensorMaps.generator_unit in
  let planar_unit := eqn Sr (v 2) (multimap_post (v 0) (v 1) (v 2) (v 2) (v 3) (unit_ star (v 2)))
    (v 3) multimap_post_unit in
  pf (path cell first [raw_unit; turn cell planar_unit]).

Local Definition planar_comparison :=
  former nat_name planar_index (args center_to_planar).
Definition tensor_multimap_postcompose_bridge :=
  back_eq cell Sr (v 4) old moved new raw_comparison planar_comparison.

Theorem tensor_multimap_postcompose_bridge_ok :
  ok_tm K bare_kernel postcompose_bridge_context tensor_multimap_postcompose_bridge
    (eqv (hom Sr (v 4)) old new).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions tensor_multimap_postcompose_bridge_ok.
