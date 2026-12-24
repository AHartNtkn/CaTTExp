(* The family-leg specialization of the ordinary pullback cone comparison. *)
From CaTTExp Require Core.PullbackCones.

Definition compatible_pullback_cones_at_family :=
  PullbackCones.compatible_pullback_cones_at_projection false.
Definition compatible_pullback_cones_at_family_type :=
  PullbackCones.compatible_pullback_cones_at_projection_type false.
Definition compatible_pullback_cones_at_family_ok :=
  PullbackCones.compatible_pullback_cones_at_projection_ok false.

Print Assumptions compatible_pullback_cones_at_family_ok.
