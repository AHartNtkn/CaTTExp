(* The two directed entries returned by right restriction and unrestriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ConeSubstitution CylinderEvaluationPostcomposition
  DirectedArrowEquality FibrationUnaryWhiskering LiftArrowTransformEquations NamedTermSubstitution PasteSubstitution Presupposition ProductProjectionTyping
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiForwardNaturality ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightRestrictionPoint
  ChiRightUnrestriction ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation path_chain := cylinder_endpoint_chain.

Local Definition return_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5)].

Section Source.
Context (W T E a p b eta : tm).
Local Definition flat := thenm W T E a p.
Local Definition back :=
  path_chain W E b flat flat (reverse_map_equality W E flat b eta) (post W T E p a a (reflT (mapT W T) a)).
Local Definition source_loop_type :=
  eqq W E b b (path_chain W E b flat b back eta) (reflT (mapT W E) b).
Context (X q : tm).
Local Definition on f := thenm W E X f q.
Local Definition posted_loop_type :=
  eqq W X (on b) (on b)
    (path_chain W X (on b) (on flat) (on b) (post W E X q b flat back) (post W E X q flat b eta))
    (reflT (mapT W X) (on b)).
End Source.

Local Definition source_loop W T E a p b eta :=
  gencoh return_parameters (source_loop_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; T; E; a; p; b; eta].

Local Definition posted_parameters := return_parameters ++ [star; mapT (v 2) (v 7)].
Local Definition posted_loop W T E a p b eta X q :=
  gencoh posted_parameters (posted_loop_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; T; E; a; p; b; eta; X; q].

Local Lemma back_typed Sigma Gamma W T E a p b eta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma p (mapT T E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma eta (eqm W E (thenm W T E a p) b)) ->
  derivable Sigma (j_tm Gamma (back W T E a p b eta) (eqm W E b (thenm W T E a p))).
Proof.
  intros registry W_type T_type E_type a_type p_type b_type eta_type.
  pose proof (thenm_typed Sigma Gamma W T E a p W_type T_type E_type a_type p_type) as flat_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E (thenm W T E a p) b eta
    W_type E_type flat_type b_type eta_type) as reversed.
  pose proof (unary_map_refl_typed Sigma Gamma W T a W_type T_type a_type) as a_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E a a (reflT (mapT W T) a) p registry
    W_type T_type E_type a_type a_type a_refl p_type) as posted_refl.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W E b (thenm W T E a p) (thenm W T E a p) _ _
    W_type E_type b_type flat_type flat_type reversed posted_refl).
Qed.

Local Lemma source_loop_typed Sigma Gamma W T E a p b eta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma p (mapT T E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma eta (eqm W E (thenm W T E a p) b)) ->
  derivable Sigma (j_tm Gamma (source_loop W T E a p b eta) (source_loop_type W T E a p b eta)).
Proof.
  intros W_type T_type E_type a_type p_type b_type eta_type.
  set (D := tel_ctx return_parameters).
  set (C := source_loop_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [eta; b; p; a; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 70 42).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma posted_loop_typed Sigma Gamma W T E a p b eta X q :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W T)) -> derivable Sigma (j_tm Gamma p (mapT T E)) ->
  derivable Sigma (j_tm Gamma q (mapT E X)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma eta (eqm W E (thenm W T E a p) b)) ->
  derivable Sigma (j_tm Gamma (posted_loop W T E a p b eta X q) (posted_loop_type W T E a p b eta X q)).
Proof.
  intros W_type T_type E_type X_type a_type p_type q_type b_type eta_type.
  set (D := tel_ctx posted_parameters).
  set (C := posted_loop_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [q; X; eta; b; p; a; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 82 50).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition loop_unit_type W E z u :=
  eqq W E z z (path_chain W E z z z u u) (reflT (mapT W E) z).
Local Definition direct_unit W E z :=
  gencoh [star; star; mapT (v 0) (v 1)]
    (loop_unit_type (v 0) (v 1) (v 2) (reflT (mapT (v 0) (v 1)) (v 2))) [W; E; z].
Local Definition posted_unit_type W E X p z :=
  loop_unit_type W X (thenm W E X z p) (post W E X p z z (reflT (mapT W E) z)).
Local Definition posted_unit W E X p z :=
  gencoh [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1)]
    (posted_unit_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W; E; X; p; z].

Local Lemma direct_unit_typed Sigma Gamma W E z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma (direct_unit W E z) (loop_unit_type W E z (reflT (mapT W E) z))).
Proof.
  intros W_type E_type z_type.
  set (D := tel_ctx [star; star; mapT (v 0) (v 1)]).
  set (C := loop_unit_type (v 2) (v 1) (v 0) (reflT (mapT (v 2) (v 1)) (v 0))).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C [z; E; W]) (C[^ [z; E; W]]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C [z; E; W] 42 30).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma posted_unit_typed Sigma Gamma W E X p z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma (posted_unit W E X p z) (posted_unit_type W E X p z)).
Proof.
  intros W_type E_type X_type p_type z_type.
  set (D := tel_ctx [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1)]).
  set (C := posted_unit_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; p; X; E; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 56 34).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Arrows.
Context (variance : sign) (side : side) (E X p T u u' V h W t z m k : tm).
Local Definition s := thenm W V T t h.
Local Definition nested q := thenm W V E t (thenm V T E h q).
Local Definition old q := thenm W T E s q.
Local Definition assoc q := assoc3 W V T E t h q.
Local Definition path q := back W T E s q (nested q) (assoc q).
Local Definition unit := reflT (mapT W E) z.
Local Definition projected_unit := post W E X p z z unit.
Local Definition coordinate := reflT (mapT W T) s.
Local Definition projected q := thenm W E X q p.
Local Definition original_m := restrict_m variance side E T u V h W t z m.
Local Definition original_k := restrict_k variance side E X p T u' V h W t z k.
Local Definition restored_m := ChiRightUnrestriction.m_at_t variance side W E T u V h t s coordinate z original_m.
Local Definition restored_k := ChiRightUnrestriction.k_at_t variance side W E X p T u' V h t s coordinate z original_k.
Local Definition original_m_type := arrv variance side W E (old u) z.
Local Definition original_k_type := arrv variance side W X (projected (old u')) (projected z).
Local Definition m_type := arrv variance side W E (nested u) z.
Local Definition k_type := arrv variance side W X (projected (nested u')) (projected z).

Definition right_return_m :=
  reverse_transport_readout variance side W E (old u) z (nested u) z (path u) unit (assoc u) unit m original_m
    (reflT original_m_type original_m)
    (source_loop W T E s u (nested u) (assoc u)) (direct_unit W E z).

Definition right_return_k :=
  reverse_transport_readout variance side W X (projected (old u')) (projected z) (projected (nested u')) (projected z)
    (post W E X p (nested u') (old u') (path u')) projected_unit (post W E X p (old u') (nested u') (assoc u')) projected_unit
    k original_k (reflT original_k_type original_k)
    (posted_loop W T E s u' (nested u') (assoc u') X p) (posted_unit W E X p z).

Local Opaque thenm assoc3 postc.

Theorem right_return_arrows_typed Sigma Gamma ell r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r; k; m; z; t; W]
    (sg_ctx (entries (restricted_chi_right variance side E X p T u u' ell V h)))) ->
  derivable Sigma (j_tm Gamma right_return_m (eqT m_type restored_m m)) /\
  derivable Sigma (j_tm Gamma right_return_k (eqT k_type restored_k k)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type V_type h_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u') _
    W t z m k r fields) as (source & k_formed & _).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z m source)
    as (W_type & t_type & z_type & m_formed).
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  assert (ends : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
    derivable Sigma (j_tm Gamma (old q) (mapT W E)) /\
    derivable Sigma (j_tm Gamma (nested q) (mapT W E)) /\
    derivable Sigma (j_tm Gamma (assoc q) (eqm W E (old q) (nested q))) /\
    derivable Sigma (j_tm Gamma (path q) (eqm W E (nested q) (old q)))).
  { intros q q_type.
    pose proof (thenm_typed Sigma Gamma V T E h q V_type T_type E_type h_type q_type) as restricted_q.
    pose proof (thenm_typed Sigma Gamma W V E t (thenm V T E h q) W_type V_type E_type t_type restricted_q) as nested_q.
    pose proof (thenm_typed Sigma Gamma W T E s q W_type T_type E_type s_type q_type) as old_q.
    pose proof (assoc3_typed Sigma Gamma W V T E t h q W_type V_type T_type E_type t_type h_type q_type) as assoc_q.
    split; [exact old_q|]. split; [exact nested_q|]. split; [exact assoc_q|].
    exact (back_typed Sigma Gamma W T E s q (nested q) (assoc q)
      registry W_type T_type E_type s_type q_type nested_q assoc_q). }
  destruct (ends u u_type) as (old_u & nested_u & assoc_u & path_u).
  destruct (ends u' u'_type) as (old_u' & nested_u' & assoc_u' & path_u').
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as z_refl.
  split.
  - pose proof (source_loop_typed Sigma Gamma W T E s u (nested u) (assoc u)
      W_type T_type E_type s_type u_type nested_u assoc_u) as source_cancel.
    pose proof (direct_unit_typed Sigma Gamma W E z W_type E_type z_type) as target_cancel.
    pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E (nested u) z (old u) z (assoc u)
      unit m W_type E_type nested_u z_type old_u z_type assoc_u z_refl m_formed) as moved_type.
    pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E (old u) z original_m registry moved_type)
      as refl_m.
    exact (reverse_transport_readout_typed variance side W E (old u) z (nested u) z (path u) unit (assoc u) unit m
      original_m _ _ _ Sigma Gamma registry W_type E_type old_u z_type nested_u z_type path_u z_refl assoc_u z_refl
      m_formed refl_m source_cancel target_cancel).
  - pose proof (posted_loop_typed Sigma Gamma W T E s u' (nested u') (assoc u') X p
      W_type T_type E_type X_type s_type u'_type p_type nested_u' assoc_u') as source_cancel.
    pose proof (posted_unit_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type) as target_cancel.
    pose proof (thenm_typed Sigma Gamma W E X (old u') p W_type E_type X_type old_u' p_type) as projected_old.
    pose proof (thenm_typed Sigma Gamma W E X (nested u') p W_type E_type X_type nested_u' p_type) as projected_nested.
    pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as projected_z.
    pose proof (sphere_post_equation_typed Sigma Gamma W E X (old u') (nested u') (assoc u') p registry
      W_type E_type X_type old_u' nested_u' assoc_u' p_type) as assoc_projected.
    pose proof (sphere_post_equation_typed Sigma Gamma W E X (nested u') (old u') (path u') p registry
      W_type E_type X_type nested_u' old_u' path_u' p_type) as path_projected.
    pose proof (sphere_post_equation_typed Sigma Gamma W E X z z unit p registry
      W_type E_type X_type z_type z_type z_refl p_type) as z_projected.
    pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X (projected (nested u'))
      (projected z) (projected (old u')) (projected z) _ _ k W_type X_type projected_nested projected_z
      projected_old projected_z assoc_projected z_projected k_formed) as moved_type.
    pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X (projected (old u')) (projected z)
      original_k registry moved_type) as refl_k.
    exact (reverse_transport_readout_typed variance side W X (projected (old u')) (projected z)
      (projected (nested u')) (projected z) _ _ _ _ k original_k _ _ _ Sigma Gamma registry
      W_type X_type projected_old projected_z projected_nested projected_z path_projected z_projected
      assoc_projected z_projected k_formed refl_k source_cancel target_cancel).
Qed.
End Arrows.

Section Generators.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (gen H 3).
Local Abbreviation k := (gen H 4).

Definition right_return_generator_m := right_return_m variance side E T u V h W t z m.
Definition right_return_generator_k := right_return_k variance side E X p T u' V h W t z k.

Theorem right_return_generators_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_return_generator_m
    (eqT (m_type variance side E T u V h W t z) (restored_m variance side E T u V h W t z m) m)) /\
  derivable Sigma (j_tm Gamma right_return_generator_k
    (eqT (k_type variance side E X p T u' V h W t z) (restored_k variance side E X p T u' V h W t z k) k)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as args.
  exact (right_return_arrows_typed variance side E X p T u u' V h W t z m k Sigma Gamma ell (gen H 5)
    registry E_type X_type p_type T_type u_type u'_type V_type h_type args).
Qed.

End Generators.

Local Lemma inverse_readout_substitution f variance side W E a b A B l r L R z w e sl sr :
  sub f (reverse_transport_readout variance side W E a b A B l r L R z w e sl sr) =
  reverse_transport_readout variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f l) (sub f r) (sub f L) (sub f R) (sub f z) (sub f w) (sub f e) (sub f sl) (sub f sr).
Proof.
  unfold reverse_transport_readout, LaxCommaProjectionTransport.chain at 1 2.
  cbv zeta. rewrite subst_gencoh. cbn [sub_args map].
  rewrite equation_transport_substitution.
  unfold ChiTriangleTransportCancellation.roundtrip, ChiTriangleTransportCancellation.reverse_chain.
  rewrite !arrow_chain_substitution.
  unfold ChiTriangleTransportCancellation.pair_transport,
    ChiTriangleTransportCancellation.identity_transport_computation,
    ChiTriangleTransportCancellation.replace_return,
    DirectedEndpointTransportLaws.directed_endpoint_transport_congruence.
  rewrite !subst_gencoh. cbn [sub_args map].
  unfold ChiTriangleTransportCancellation.image, ChiTriangleTransportCancellation.preimage,
    ChiTriangleTransportCancellation.reducing, ChiTriangleTransportCancellation.source_return,
    ChiTriangleTransportCancellation.target_return, ChiTriangleTransportCancellation.unchanged,
    ChiTriangleTransportCancellation.identity_transport.
  rewrite !move_arrow_substitution, !subst_reflT, !SelfPullSubstitution.subst_mapT,
    FibrationUnaryWhiskering.whisker_type_substitution.
  unfold CylinderEvaluationPostcomposition.cylinder_endpoint_chain.
  rewrite !subst_glue, !subst_mH. reflexivity.
Qed.
