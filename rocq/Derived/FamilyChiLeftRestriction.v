(* Restriction of the left χ cone and of the right-cone fields at the pullback comma map. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationPremiseTyping JudgmentPresentations LiftCarrierFormation ProductProjectionTyping.
From CaTTExp.Derived Require Import ChiConeAction ChiForwardNaturality ChiLeftRestriction ChiPullbackSection
  ChiRestrictionBoundary ChiRestrictionEquation ChiRestrictionLastInstance FibrationCommaTyping.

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
Local Definition L := restricted_chi_left variance side E T a V h.
Local Definition W := gen L 0.
Local Definition f := gen L 1.
Local Definition z := gen L 2.
Local Definition w := gen L 3.
Local Definition f_old := thenm W V T f h.
Local Definition w_old := restrict_m variance side E T a V h W f z w.

Definition restricted_family_chi_left := W.
Definition family_chi_left_restriction := chi_left_restriction variance side E T a V h.
Definition family_chi_restriction_m :=
  chi_restriction_m_witness variance side E X p T u a ell V h W f z w.
Definition family_chi_restriction_k :=
  chi_restriction_k_witness variance side E X p T u a ell V h W f z w.

Definition family_chi_restriction_last :=
  chi_restriction_last_witness variance side E X p T u a ell V h W f z w.

Definition family_chi_left_composite :=
  chi_left_lift_naturality variance side E X p T u a ell W f_old z w_old.

Theorem family_chi_left_restriction_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) ->
  Forall (derivable Sigma) (families_ok Gamma [Fibration X variance side G]) ->
  derivable Sigma (j_tm Gamma family_chi_left_restriction
    (mapT restricted_family_chi_left (chosen_chi_left variance side X G))) /\
  derivable Sigma (j_tm Gamma family_chi_left_composite
    (eqm W (chosen_chi_right variance side X G)
      (thenm W (chosen_chi_left variance side X G) (chosen_chi_right variance side X G)
        family_chi_left_restriction (chosen_chi_forward variance side X G))
      (chi_cone_lift variance side E X p T u a ell W f_old z w_old))) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_m
    (right_restriction_m_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_k
    (right_restriction_k_comparison_type variance side E X p T u a ell V h W f z w)) /\
  derivable Sigma (j_tm Gamma family_chi_restriction_last
    (right_restriction_last_comparison_type variance side E X p T u a ell V h W f z w)).
Proof.
  intros registry X_type S_type t_type family.
  pose proof (fun k => fibration_part_typed Sigma Gamma X variance side G k family) as part_type.
  pose proof (part_type 0 ltac:(cbv; lia)) as E_type.
  pose proof (part_type 1 ltac:(cbv; lia)) as p_type.
  pose proof (part_type 2 ltac:(cbv; lia)) as a_type.
  pose proof (part_type 4 ltac:(cbv; lia)) as ell_type.
  destruct (fibration_comma_typed Sigma Gamma variance side E X p registry E_type X_type p_type)
    as (T_type & u_type & _ & _).
  destruct (family_pullback_comma_typed Sigma Gamma variance side E S X p t registry
    E_type S_type X_type p_type t_type) as (V_type & _ & _ & _ & h_type & _).
  pose proof (chi_left_restriction_typed Sigma Gamma variance side E T a V h
    registry E_type T_type a_type V_type h_type) as left_typed.
  split; [exact left_typed|].
  split.
  - set (original := Lsg variance side T E a).
    change (derivable Sigma (j_tm Gamma (lft original [w_old; z; f_old; W] 0) (mapT W (gen original 0))))
      in left_typed.
    apply term_derivation_iff in left_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args).
    exact (chi_left_lift_naturality_typed Sigma Gamma variance side E X p T u a ell W f_old z w_old
      registry E_type X_type p_type T_type u_type a_type ell_type args).
  - pose proof (thenm_typed Sigma Gamma V T E h a V_type T_type E_type h_type a_type) as restricted_a.
    destruct (lax_comma_generators_typed Sigma Gamma variance side V E (thenm V T E h a)
      registry V_type E_type restricted_a) as (W_type & f_type & z_type & w_type).
    destruct (chi_restriction_boundaries_typed Sigma Gamma variance side E X p T u a ell V h W f z w
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type W_type f_type z_type w_type)
      as (m_path & k_path).
    split; [exact m_path|]. split; [exact k_path|].
    exact (chi_restriction_last_typed variance side E X p T u a ell V h W f z w Sigma Gamma
      registry E_type X_type p_type T_type u_type a_type ell_type V_type h_type W_type f_type z_type w_type).
Qed.
End Restriction.
