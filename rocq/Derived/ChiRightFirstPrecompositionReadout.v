(* Read the first precomposed right-cone field as a single endpoint transport. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound LaxCommaProjectionTransport ProductProjectionTyping PullbackEndpointProjectionPasting SelfPullSupportingCoherences SphereBridgeTyping ContractionReflexivityTyping FibrationUnaryWhiskering
  Presupposition ResultTypeFormation PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConePrecomposition
  ChiRightConeTyping ChiRightFirstArrowReadout ChiRightRestrictionNaturality ChiRightRestrictionPoint.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section Transport.
Context (variance : sign) (side : side) (W E a b c d e l p q z m : tm).
Local Definition source := glue (mH W E) [c;d;a] [(1,0,l);(1,2,p)] 0 2.
Local Definition readout := move variance side W E a b c e source q z.
Local Definition precomposed := move variance side W E c e d e l (reflT (mapT W E) e) m.
Local Definition normalized := move variance side W E a b d e p q z.
Definition right_first_precomposition_readout_type := eqT (arrv variance side W E d e) precomposed normalized.
End Transport.

Local Definition parameters variance side :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 4);eqm (v 0) (v 1) (v 5) (v 2);eqm (v 0) (v 1) (v 6) (v 3);
   arrv variance side (v 0) (v 1) (v 2) (v 3);arrv variance side (v 0) (v 1) (v 4) (v 6);
   eqT (arrv variance side (v 0) (v 1) (v 4) (v 6)) (v 11)
     (readout variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))].
Local Definition template variance side := lower_ty 13
  (right_first_precomposition_readout_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11)).
Local Lemma coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 90). destruct variance, side; vm_compute; reflexivity. Qed.
Local Lemma formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  apply (run_sound [] 65 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Definition right_first_precomposition_readout variance side W E a b c d e l p q z m comparison :=
  coh (tel_ctx (parameters variance side)) (template variance side) [comparison;m;z;q;p;l;e;d;c;b;a;E;W].
Theorem right_first_precomposition_readout_typed Sigma Gamma variance side W E a b c d e l p q z m comparison :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma e (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E d c)) -> derivable Sigma (j_tm Gamma p (eqm W E d a)) ->
  derivable Sigma (j_tm Gamma q (eqm W E e b)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E c e)) ->
  derivable Sigma (j_tm Gamma comparison (eqT (arrv variance side W E c e) m
    (readout variance side W E a b c d e l p q z))) ->
  derivable Sigma (j_tm Gamma (right_first_precomposition_readout variance side W E a b c d e l p q z m comparison)
    (right_first_precomposition_readout_type variance side W E a b c d e l p q z m)).
Proof.
  intros W_type E_type a_type b_type c_type d_type e_type l_type p_type q_type z_type m_type comparison_type.
  set (args := [comparison;m;z;q;p;l;e;d;c;b;a;E;W]).
  assert (instance : (template variance side)[^args] =
    right_first_precomposition_readout_type variance side W E a b c d e l p q z m).
  { unfold template, args. destruct variance, side;
    lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end. }
  rewrite <- instance. unfold right_first_precomposition_readout. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (formed variance side)) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|apply coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  unfold parameters, args. destruct variance, side;
    repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Section CarrierLift.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation m_R := (gen R 3).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation j := (lft R args 0).
Local Abbreviation proj := (thenm W U T j pi).
Local Abbreviation a := (thenm W T E t u).
Local Abbreviation c := (thenm W U E j (thenm U T E pi u)).
Local Abbreviation d := (thenm W T E proj u).
Local Abbreviation e := (thenm W U E j y).
Local Abbreviation l := (assoc3 W U T E j pi u).
Local Abbreviation coord := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W t z m k r).
Local Abbreviation total := (right_first_arrow_total_beta variance side E X p T u u' ell W t z m k r).
Local Abbreviation posted := (PullbackEndpointProjectionPasting.post_path W T E u proj t coord).
Local Abbreviation whiskered := (pre_lift_cell variance side W U E j (thenm U T E pi u) y m_R).
Local Abbreviation comparison := (right_first_arrow_normalized variance side E X p T u u' ell W t z m k r).

Definition right_carrier_first_precomposition_readout :=
  right_first_precomposition_readout variance side W E a z c d e l posted total m whiskered comparison.
Definition right_carrier_first_precomposition_readout_type :=
  eqT (arrv variance side W E d e)
    (precomposed_right_first variance side W U E T j u pi y m_R)
    (move variance side W E a z d e posted total m).

Theorem right_carrier_first_precomposition_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma right_carrier_first_precomposition_readout right_carrier_first_precomposition_readout_type).
Proof.
  intros registry T_type E_type u_type signed fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source)
    as (W_type & t_type & z_type & m_type).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    signed source k_type r_type) as j_type.
  pose proof (generated_structure_typed Sigma Gamma Last _ signed) as generated.
  change (derivable Sigma (j_args Gamma (gens R) (sg_ctx (entries R)))) in generated.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (width & _).
  assert (generators : gens R = [gen R 5; gen R 4; m_R; y; pi; U]) by (unfold gens; now rewrite width).
  rewrite generators in generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U pi y m_R (gen R 4) (gen R 5) generated)
    as (target & _).
  destruct (read_left_cone Sigma Gamma variance side E T u U pi y m_R target) as (U_type & pi_type & y_type & _).
  destruct (right_first_arrow_normalized_typed variance side E X p T u u' ell W t z m k r Sigma Gamma
    registry T_type E_type u_type signed fields) as (coord_type & total_type & compared).
  pose proof (thenm_typed Sigma Gamma W U T j pi W_type U_type T_type j_type pi_type) as proj_type.
  pose proof (thenm_typed Sigma Gamma W T E t u W_type T_type E_type t_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E proj u W_type T_type E_type proj_type u_type) as d_type.
  pose proof (thenm_typed Sigma Gamma U T E pi u U_type T_type E_type pi_type u_type) as pi_u_type.
  pose proof (thenm_typed Sigma Gamma W U E j (thenm U T E pi u) W_type U_type E_type j_type pi_u_type) as c_type.
  pose proof (thenm_typed Sigma Gamma W U E j y W_type U_type E_type j_type y_type) as e_type.
  pose proof (assoc3_typed Sigma Gamma W U T E j pi u W_type U_type T_type E_type j_type pi_type u_type) as l_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E proj t coord u registry
    W_type T_type E_type proj_type t_type coord_type u_type) as posted_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E c e
    _ _ _ registry compared) as (whiskered_type & _).
  exact (right_first_precomposition_readout_typed Sigma Gamma variance side W E a z c d e l posted total m whiskered comparison
    W_type E_type a_type z_type c_type d_type e_type l_type posted_type total_type m_type whiskered_type compared).
Qed.
End CarrierLift.
