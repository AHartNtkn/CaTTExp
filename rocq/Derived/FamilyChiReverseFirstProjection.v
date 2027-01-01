(* The ordinary first projection detects the reverse-then-forward triangle. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping Presupposition ProductProjectionTyping PullbackFormation ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiProjectionCancel ChiPullbackMapComparison ChiPullbackObjectEquality ChiPullbackSection
  FamilyChiRestriction FamilyChiRestrictionCone FamilyChiReverseSecondProjection FamilyChiTriangleArrow FamilyChiTriangleCoordinates.
Import ListNotations.

Section FirstProjection.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Abbreviation Q := (family_chi_restriction_pullback variance side S X t G).
Local Abbreviation A := (gen Q 0).
Local Abbreviation H := (restricted_family_chi_right variance side S X t G).
Local Abbreviation e := (gen Q 1).
Local Abbreviation r := (family_chi_right_restriction variance side S X t G).
Local Abbreviation m := (family_chi_reverse_then_forward variance side S X t G).
Local Definition object_inverse := chosen_chi_pullback_object_equality variance side X G H r.
Local Definition map_inverse := chosen_chi_pullback_map_comparison variance side X G H r.

Definition family_chi_reverse_first_projection_type := eqm A H (thenm A A H m e) e.
Definition family_chi_reverse_identity_from_first path :=
  cancel_projection_identity A H m e object_inverse map_inverse path.

Theorem family_chi_reverse_identity_from_first_typed Sigma Gamma path :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma path family_chi_reverse_first_projection_type) ->
  derivable Sigma (j_tm Gamma (family_chi_reverse_identity_from_first path) (eqm A A m (id_ob A))).
Proof.
  intros registry X_type S_type t_type family path_type.
  destruct (FamilyChiTriangleArrow.triangle_inputs_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & _ & W_type & A_type & _ & _ & _ & _ & f_type & b_type).
  destruct (family_chi_restriction_cone_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type)) as beta_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ beta_formed) as (map_formed & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma _ H) map_formed) as (_ & H_type & _).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (r_type & i_type & j_type).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (L_type & R_type & chi_type & _).
  pose proof (pull_first_projection_typed Sigma Gamma H _ _ r _ registry H_type L_type R_type r_type chi_type) as e_type.
  pose proof (thenm_typed Sigma Gamma A _ A _ _ A_type W_type A_type b_type f_type) as m_type.
  exact (cancel_projection_identity_typed Sigma Gamma A H m e object_inverse map_inverse path
    registry A_type H_type m_type e_type i_type j_type path_type).
Qed.
End FirstProjection.
