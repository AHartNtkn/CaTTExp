(* The first six pullback fibration fields and the comparison with the original lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackDirectedLift
  FamilyPullbackLifts FibrationPremiseTyping.
Import ListNotations.

Section LiftFields.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Let F := Fam variance side G.
Let w := pulled S t X F.
Let E := fam_total F.
Let p := fam_map F.
Let U := val_total w.
Let q := val_map w.
Let a := part_of G 2.
Let o := part_of G 3.
Let old_lift := part_of G 4.
Let old_equation := part_of G 5.
Let target := pullback_lift_target variance side E S X p t a o.
Let over := pullback_lift_target_over variance side E S X p t a o.
Let lift := family_pullback_directed_lift variance side E S X p t a o old_lift old_equation.
Let equation := family_pullback_lift_projection_equation variance side E S X p t a o old_lift old_equation.

Definition family_pullback_lift_judgments Gamma :=
  let field_type i := fib_ty variance side S U q i target over lift equation (var 0) in
  [j_tm Gamma U (field_type 0); j_tm Gamma q (field_type 1);
   j_tm Gamma target (field_type 2); j_tm Gamma over (field_type 3);
   j_tm Gamma lift (field_type 4); j_tm Gamma equation (field_type 5)].

Theorem family_pullback_lift_fields_and_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  Forall (derivable Sigma) (family_pullback_lift_judgments Gamma) /\
  derivable Sigma (j_tm Gamma
    (family_pullback_directed_lift_comparison variance side E S X p t a o old_lift old_equation)
    (family_pullback_directed_lift_comparison_type variance side E S X p t a o old_lift old_equation)).
Proof.
  intros registry base_type source_type change_type family_type.
  destruct (ordinary_family_pullback_lift_targets_typed Sigma Gamma variance side S X t G
    registry base_type source_type change_type family_type) as (total_type & projection_type & target_type & over_type & _).
  pose proof (fun i => fibration_part_typed Sigma Gamma X variance side G i family_type) as part_type.
  destruct (family_pullback_lift_and_projection_equation_typed variance side E S X p t a o old_lift old_equation
    Sigma Gamma registry (part_type 0 ltac:(cbv; lia)) source_type base_type
    (part_type 1 ltac:(cbv; lia)) change_type (part_type 2 ltac:(cbv; lia)) (part_type 3 ltac:(cbv; lia))
    (part_type 4 ltac:(cbv; lia)) (part_type 5 ltac:(cbv; lia))) as [lift_type equation_type].
  split.
  - unfold family_pullback_lift_judgments.
    repeat (apply Forall_cons; [assumption|]). apply Forall_nil.
  - exact (family_pullback_directed_lift_comparison_typed variance side E S X p t a o old_lift old_equation
      Sigma Gamma registry (part_type 0 ltac:(cbv; lia)) source_type base_type
      (part_type 1 ltac:(cbv; lia)) change_type (part_type 2 ltac:(cbv; lia)) (part_type 3 ltac:(cbv; lia))
      (part_type 4 ltac:(cbv; lia)) (part_type 5 ltac:(cbv; lia))).
Qed.
End LiftFields.
