(* Substitution through the source map of a recorded structure over a core. *)
From CaTTExp.Kernel Require Import Places SelfPull.
From CaTTExp.Facts Require Import SelfPullSubstitution SourceSubstitution
  StructureSourceSubstitution StructureSourceWeakening.

Theorem recorded_structure_source_map_substitution f d es σ τ h ones Z P m :
  recorded es (val_total (structure Z P)) (Some m) ->
  over_core Z (entries P) ->
  length σ = total entry_size es ->
  length τ = total entry_size es ->
  source_map self_pull d (entries (sub_sg f (Sg d es)))
    (sub_args f σ) (sub_args f τ) (sub_args f h) (sub_args f ones)
    (of_value (sub_value (up_sub (total entry_size es) f) (structure Z P)) (Some m)) =
  option_map (sub_source_result f)
    (source_map self_pull d es σ τ h ones (of_value (structure Z P) (Some m))).
Proof.
  intros record core_P σ_width τ_width.
  destruct (recorded_structure_weakening es Z P m record core_P) as (Z0 & P0 & weakened & core_P0).
  rewrite weakened.
  refine (structure_source_map_substitution_with_self self_pull f d es σ τ h ones m Z0 P0
    core_P0 σ_width τ_width _).
  unfold first_self_component_substitutes.
  apply self_pull_substitution.
Qed.
