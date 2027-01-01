(* Read the right cone of the actual pullback lift. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackChiFrame FamilyPullbackCommaTyping FamilyPullbackDirectedLift
  FamilyPullbackLifts FibrationPremiseTyping ResidualFormation TermFormation.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiConeStructures ChiRightRestrictionNaturality
  ChiRightRestrictionPoint FibrationCommaTyping.
Import ListNotations.

Section RightFields.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition o := part_of G 3.
Local Definition ell := part_of G 4.
Local Definition c := part_of G 5.
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition q := gen P 2.
Local Definition V := comma v s U S q 0.
Local Definition u := comma v s U S q 1.
Local Definition a' := pullback_lift_target v s E S X p t a o.
Local Definition ell' := family_pullback_directed_lift v s E S X p t a o ell c.
Local Definition H := pulled_chi_right v s S X t G.
Local Definition W := gen H 0.
Local Definition h := gen H 1.
Local Definition z := gen H 2.
Local Definition m := gen H 3.
Local Definition k := gen H 4.
Local Definition r := gen H 5.

Theorem pullback_chi_right_fields_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ h (mapT W V)) /\
  derivable Σ (j_tm Γ z (mapT W U)) /\
  derivable Σ (j_tm Γ m (arrv v s W U (thenm W V U h u) z)) /\
  derivable Σ (j_tm Γ k (right_cone_base_type v s U S q V a' W h z)) /\
  derivable Σ (j_tm Γ r (right_cone_comparison_type v s U S q V u a' ell' W h z m k)).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & qt & a't & _).
  destruct (lax_comma_generators_typed Σ Γ v s U S q checked Ut St qt)
    as (Vt & ut & _).
  destruct (family_pullback_lift_and_projection_equation_typed v s E S X p t a o ell c
    Σ Γ checked Et St Xt pt tt (field 2 ltac:(cbv; lia)) (field 3 ltac:(cbv; lia))
    (field 4 ltac:(cbv; lia)) (field 5 ltac:(cbv; lia))) as [ell't _].
  destruct (chi_right_structure Σ Γ v s U S q V u a' ell' checked Ut St qt Vt ut a't ell't)
    as [signature _].
  pose proof (generated_structure_typed Σ Γ Last (entries H) signature) as args.
  change (derivable Σ (j_args Γ (gens H) (sg_ctx (entries H)))) in args.
  pose proof (Logic.proj1 (ChiRightRestrictionNaturality.right_cone_widths v s U S q V u a' ell')) as width.
  change (sg_size H = 6) in width.
  assert (generator_order : gens H = [r;k;m;z;h;W]) by (unfold gens; now rewrite width).
  rewrite generator_order in args.
  destruct (read_right_cone Σ Γ v s U S q V u a' ell' W h z m k r args)
    as [left [kt rt]].
  destruct (read_left_cone Σ Γ v s U V u W h z m left)
    as (Wt & ht & zt & mt).
  exact (conj Wt (conj ht (conj zt (conj mt (conj kt rt))))).
Qed.
End RightFields.
