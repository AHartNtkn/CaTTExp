(* The original χ pulled back along the right-cone restriction at the comma map. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationPremiseTyping Presupposition ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiPullbackMapComparison ChiPullbackObjectEquality ChiPullbackSection
  ChiRestrictionEquation ChiRightRestriction.
Import ListNotations.

Section Restriction.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).

Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition ell := part_of G 4.
Local Definition P := pull_sg E S X p t.
Local Definition T := comma variance side E X p 0.
Local Definition u := comma variance side E X p 1.
Local Definition V := comma variance side (gen P 0) S (gen P 2) 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition L := chosen_chi_left variance side X G.
Local Definition R := chosen_chi_right variance side X G.
Local Definition forward := chosen_chi_forward variance side X G.

Definition restricted_family_chi_right :=
  gen (restricted_chi_right variance side E X p T u a ell V h) 0.
Definition family_chi_right_restriction :=
  chi_right_restriction variance side E X p T u a ell V h.

Definition family_chi_restriction_pullback :=
  pull_sg restricted_family_chi_right L R family_chi_right_restriction forward.

Theorem family_chi_restriction_pullback_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  let W := restricted_family_chi_right in
  let lift := family_chi_right_restriction in
  let Q := family_chi_restriction_pullback in
  let c := chosen_chi_pullback_object_equality variance side X G W lift in
  let d := chosen_chi_pullback_map_comparison variance side X G W lift in
  derivable Sigma (j_tm Gamma lift (mapT W R)) /\
  derivable Sigma (j_tm Gamma c (Inv1 (gen Q 0) W)) /\
  derivable Sigma (j_tm Gamma d (Inv2 (gen Q 0) W (gen Q 1) c)).
Proof.
  intros registry X_type S_type t_type family W lift Q c d.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (chi_right_restriction_typed Sigma Gamma variance side E X p T u a ell V h
    registry E_type X_type p_type T_type u_type (part_type 2 ltac:(cbv; lia))
    (part_type 4 ltac:(cbv; lia)) V_type h_type) as lift_type.
  change (derivable Sigma (j_tm Gamma lift (mapT W R))) in lift_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lift_type)) as map_type.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] R) map_type) as (_ & _ & sources).
  pose proof (Forall_inv sources) as W_type.
  split; [exact lift_type|]. split.
  - exact (chosen_chi_pullback_object_equality_typed variance side X G Sigma Gamma W lift
      registry X_type family W_type lift_type).
  - exact (chosen_chi_pullback_map_comparison_typed variance side X G Sigma Gamma W lift
      registry X_type family W_type lift_type).
Qed.
End Restriction.
