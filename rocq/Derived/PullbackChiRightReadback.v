(* The right projection returns the prescribed comma and total maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LiftCarrierFormation Presupposition ResidualFormation ResultTypeFormation TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightCoordinate ChiRightRestrictionTotalCoordinate PullbackChiRightProjection.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality.
Section RightReadback.
Context (variance : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiRightProjection.V variance s S X t G.
Local Definition W := PullbackChiRightProjection.W variance s S X t G.
Local Definition h := PullbackChiRightProjection.h variance s S X t G.
Local Definition zE := PullbackChiRightProjection.zE variance s S X t G.
Local Definition uE := PullbackChiRightProjection.uE variance s S X t G.
Local Definition aE := PullbackChiRightProjection.aE variance s S X t G.
Local Definition ellE := PullbackChiRightProjection.ellE variance s S X t G.
Local Definition R := PullbackChiRightProjection.projected_right_signature variance s S X t G.
Local Definition m := pullback_chi_right_projected_arrow variance s S X t G.
Local Definition k := pullback_chi_right_projected_base variance s S X t G.
Local Definition r := pullback_chi_right_projected_equation variance s S X t G.
Local Definition projected := pullback_chi_right_projection variance s S X t G.

Definition pullback_chi_right_comma_readback :=
  right_coordinate_beta variance s E X p V uE aE ellE W h zE m k r.

Definition pullback_chi_right_total_readback :=
  right_total_beta variance s E X p V uE aE ellE W h zE m k r.

Theorem pullback_chi_right_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X variance s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_comma_readback (eqm W V (thenm W (gen R 0) V projected (gen R 1)) h)) /\
  derivable Σ (j_tm Γ pullback_chi_right_total_readback (eqm W E (thenm W (gen R 0) E projected (gen R 2)) zE)).
Proof.
  intros checked St Xt tt family.
  destruct (pullback_chi_right_projection_coordinates_typed variance s S X t G Σ Γ checked St Xt tt family)
    as (_ & _ & _ & typed).
  apply term_derivation_iff in typed as (ps & row & premises).
  change (rule_tm Σ Γ (lft R [r;k;m;zE;h;W] 0) = Some (ps, mapT W (gen R 0))) in row.
  destruct (lift_rule_inputs Σ Γ R [r;k;m;zE;h;W] 0 _ ps row premises) as (_ & _ & signed & args).
  destruct (ChiRightRestrictionPoint.read_right_cone Σ Γ variance s E X p V uE aE ellE W h zE m k r args)
    as (left & _).
  destruct (ChiForwardNaturality.read_left_cone Σ Γ variance s E V uE W h zE m left)
    as (_ & ht & zEt & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] V)
    (Logic.proj2 (term_presupposition _ _ _ _ checked ht))) as (_ & Vt & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] E)
    (Logic.proj2 (term_presupposition _ _ _ _ checked zEt))) as (_ & Et & _).
  exact (conj (right_coordinate_beta_typed variance s E X p V uE aE ellE Σ Γ W h zE m k r checked Vt signed args)
    (right_total_beta_typed variance s E X p V uE aE ellE Σ Γ W h zE m k r checked Et signed args)).
Qed.
End RightReadback.
