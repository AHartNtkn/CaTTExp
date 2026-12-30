From CaTTExp.Tests Require Import Common OverStar.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath.
From CaTTExp.Facts Require Import NaturalityCheckComplete PlacementDepthComplete.

(* H.6. X is over ⋆ and m : (Y, Y) → Y uses the unbased carrier Y.
   The supplied structure is given by variables in its own context. *)
Local Definition signature_at_m :=
  Sg First (fld [carrier; el Cocart After; carrier] (maps [var 0; var 0] (var 0))).
Local Definition context_at_m := sg_ctx (entries signature_at_m).
Local Definition lift_at_m :=
  lft signature_at_m (ids (sg_size signature_at_m)) (sg_mor signature_at_m - 1).
Local Definition inferred_type (r : ty + result_) : bool :=
  match r with inl _ => true | inr _ => false end.

Example verified_lift_at_m : inferred_type (infer_kernel_result [] context_at_m lift_at_m) = true.
Proof.
  unfold infer_kernel_result, infer_ordered_fast.
  set (stage := infer_ordered_stage [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b context_at_m lift_at_m).
  assert (accepted : inferred_type stage = true).
  { unfold stage. vm_compute. reflexivity. }
  destruct stage; [reflexivity|discriminate].
Qed.
