From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Return the supplied equation after transporting it in both directions. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering ProductProjectionTyping PullbackEndpointProjectionPasting
  SelfPullSupportingCoherences SphereBridgeTyping UnaryMapEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRestrictionEquation ChiRightRestrictionPoint
  ChiRightReturnFields ChiRightUnrestriction ChiTransportedEquationReturn.
Import ListNotations.
(* Prefer unfolding the local cone formulas over the shared compositions. *)
Local Strategy 1000 [thenm postc glue].
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Core.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t z m k r : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Definition restricted q := thenm V T E h q.
Local Definition nested q := thenm W V E t (restricted q).
Local Definition s := thenm W V T t h.
Local Definition flat q := thenm W T E s q.
Local Definition on q := thenm W E X q p.
Local Definition through_nested := on (nested u).
Local Definition through_flat := on (flat u).
Local Definition target := on z.
Local Definition associate := assoc3 W V T E t h u.
Local Definition reverse := ChiRightReturnFields.back W T E s u (nested u) associate.
Local Definition outward := post W E X p (flat u) (nested u) associate.
Local Definition inward := post W E X p (nested u) (flat u) reverse.
Local Definition unit := post W E X p z z (reflT (mapT W E) z).
Local Definition source_cancel := ChiRightReturnFields.posted_loop W T E s u (nested u) associate X p.
Local Definition target_cancel := ChiRightReturnFields.posted_unit W E X p z.
Local Definition image := post_lift_cell variance side W E X (nested u) z m p.
Local Definition prefix :=
  post_lift_cell variance side W E X (nested u) (nested u')
    (ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell) p.
Local Definition composite := ChiRestrictionEquation.seq_ variance side W X through_nested (on (nested u')) target prefix k.

Definition right_returned_equation_core :=
  transported_equation_return variance side W X through_nested target through_flat target outward unit inward unit
    source_cancel target_cancel image composite r.
Definition right_returned_equation_core_type :=
  transported_equation_return_type variance side W X through_nested target through_flat target outward unit inward unit
    source_cancel target_cancel image composite r.

Theorem right_returned_equation_core_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W] (sg_ctx (entries H))) ->
  derivable Sigma (j_tm Gamma right_returned_equation_core right_returned_equation_core_type).
Proof.
  intros registry E_type X_type p_type T_type u_type V_type h_type args.
  destruct (read_right_cone Sigma Gamma variance side E X p V (restricted u) (restricted u')
    (pre_lift_cell variance side V T E h u u' ell) W t z m k r args) as (left & _ & r_type).
  destruct (read_left_cone Sigma Gamma variance side E V (restricted u) W t z m left)
    as (W_type & t_type & z_type & _).
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as restricted_type.
  pose proof (thenm_typed Sigma Gamma W V E t (restricted u) W_type V_type E_type t_type restricted_type) as nested_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as flat_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type) as assoc_type.
  pose proof (ChiRightReturnFields.back_typed Sigma Gamma W T E s u (nested u) associate
    registry W_type T_type E_type s_type u_type nested_type assoc_type) as reverse_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as z_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (flat u) (nested u) associate p
    registry W_type E_type X_type flat_type nested_type assoc_type p_type) as outward_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X (nested u) (flat u) reverse p
    registry W_type E_type X_type nested_type flat_type reverse_type p_type) as inward_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z (reflT (mapT W E) z) p
    registry W_type E_type X_type z_type z_type z_refl p_type) as unit_type.
  pose proof (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s u (nested u) associate X p
    W_type T_type E_type X_type s_type u_type p_type nested_type assoc_type) as source_cancel_type.
  pose proof (ChiRightReturnFields.posted_unit_typed Sigma Gamma W E X p z
    W_type E_type X_type p_type z_type) as target_cancel_type.
  pose proof (thenm_typed Sigma Gamma W E X (nested u) p W_type E_type X_type nested_type p_type) as through_nested_type.
  pose proof (thenm_typed Sigma Gamma W E X (flat u) p W_type E_type X_type flat_type p_type) as through_flat_type.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as target_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_type.
  exact (transported_equation_return_typed variance side W X through_nested target through_flat target outward unit
    inward unit source_cancel target_cancel image Sigma Gamma composite r registry W_type X_type
    through_nested_type target_type through_flat_type target_type outward_type unit_type inward_type unit_type
    source_cancel_type target_cancel_type r_type).
Qed.
End Core.
