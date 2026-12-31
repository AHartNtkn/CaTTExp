(* The χ restriction square gives a cone over the original χ. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackFormation ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiPullbackSection FamilyChiLeftRestriction FamilyChiRestriction.
Import ListNotations.

Section RestrictionCone.
Context (variance : sign) (side : side) (S X t : tm) (G : list tm).
Local Definition left := chosen_chi_left variance side X G.
Local Definition right := chosen_chi_right variance side X G.
Local Definition original_chi := chosen_chi_forward variance side X G.
Local Definition left_cone := restricted_family_chi_left variance side S X t G.
Local Definition right_cone := restricted_family_chi_right variance side S X t G.
Local Definition restrict_left := family_chi_left_restriction variance side S X t G.
Local Definition restrict_right := family_chi_right_restriction variance side S X t G.
Local Definition square := family_chi_restriction_square variance side S X t G.
Local Definition Q := family_chi_restriction_pullback variance side S X t G.

Local Definition restricted_chi := family_restricted_chi variance side S X t G.
Definition family_chi_restriction_cone :=
  into_pull right_cone left right restrict_right original_chi left_cone restricted_chi restrict_left square.
Definition family_chi_restriction_projection :=
  cone_beta Q [square; restrict_left; restricted_chi; left_cone] 1.
Definition family_chi_restriction_second_projection :=
  cone_beta Q [square; restrict_left; restricted_chi; left_cone] 2.

Local Lemma square_shape :
  eqm (FamilyChiLeftRestriction.W variance side S X t G)
    (gen (FamilyChiLeftRestriction.R variance side X G) 0)
    (FamilyChiLeftRestriction.right_composite variance side S X t G)
    (FamilyChiLeftRestriction.left_composite variance side S X t G) =
  eqm left_cone right (thenm left_cone right_cone right restricted_chi restrict_right)
    (thenm left_cone left right restrict_left original_chi).
Proof.
  unfold FamilyChiLeftRestriction.right_composite, FamilyChiLeftRestriction.left_composite,
    FamilyChiLeftRestriction.R, FamilyChiLeftRestriction.Q, left_cone, right_cone, restricted_chi,
    restrict_right, restrict_left, left, right, original_chi.
  unfold restricted_family_chi_left, restricted_family_chi_right, family_chi_right_restriction,
    family_chi_left_restriction, chosen_chi_left, chosen_chi_right, chosen_chi_forward. reflexivity.
Qed.

Theorem family_chi_restriction_cone_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_restriction_cone (mapT left_cone (gen Q 0))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_projection
    (eqm left_cone right_cone
      (thenm left_cone (gen Q 0) right_cone family_chi_restriction_cone (gen Q 1)) restricted_chi)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_second_projection
    (eqm left_cone left
      (thenm left_cone (gen Q 0) left family_chi_restriction_cone (gen Q 2)) restrict_left)).
Proof.
  intros registry X_type S_type t_type family.
  destruct (family_chi_left_restriction_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (left_leg & _ & _ & _ & _ & _ & restricted_type & square_type).
  destruct (family_chi_restriction_pullback_typed variance side S X t G Sigma Gamma registry X_type S_type t_type family)
    as (right_leg & _).
  destruct (chosen_chi_inverse_data_typed variance side X G Sigma Gamma registry X_type family)
    as (left_type & right_type & original_type & _).
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [left_cone] right_cone)
    (Logic.proj2 (term_presupposition _ _ _ _ registry restricted_type))) as (_ & right_cone_type & sources).
  pose proof (Forall_inv sources) as left_cone_type.
  rewrite square_shape in square_type.
  split.
  - exact (into_pull_typed Sigma Gamma right_cone left right restrict_right original_chi left_cone
      restricted_chi restrict_left square registry right_cone_type left_type right_type right_leg original_type
      left_cone_type restricted_type left_leg square_type).
  - split.
    + exact (pull_first_beta_typed Sigma Gamma right_cone left right restrict_right original_chi left_cone
      restricted_chi restrict_left square registry right_cone_type left_type right_type right_leg original_type
      left_cone_type restricted_type left_leg square_type).
    + exact (pull_projection_beta_typed Sigma Gamma right_cone left right restrict_right original_chi left_cone
        restricted_chi restrict_left square false registry right_cone_type left_type right_type right_leg original_type
        left_cone_type restricted_type left_leg square_type).
Qed.
End RestrictionCone.
