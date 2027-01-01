(* Postcomposition commutes with the two endpoint transports of the χ right return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ConeSubstitution ContractionReflexivityTyping EqualityTelescopeFormation
  NamedTermSubstitution PasteSubstitution PullbackConeBaseNaturality DirectedArrowEquality FibrationUnaryWhiskering LiftArrowTransformEquations
  Presupposition
  SubstitutionJudgment ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping TermFormation TypedRenaming
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackConeCenterComputation CylinderEvaluationPostcomposition UnaryArrowTransport UnaryWhiskeringEquations UnaryMapEquations.
From CaTTExp.Derived Require Import ChiPostReturnLoops ChiRestrictionTermSubstitution ChiRightReturnFields
  ChiTriangleTransportCancellation.
Import ListNotations.
(* Keep common transport operations folded while comparing the specialized return. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg].
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation compared := lift_moved_arrow_postcomposition.
Local Abbreviation back := ChiPostReturnLoops.back.
Local Abbreviation posted_parameters := ChiPostReturnLoops.posted_parameters.

Local Definition parameters variance side := posted_parameters ++
  [source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqT (source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
     (v 9) (source_loop (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6));
   posted_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8);
   eqT (posted_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8))
     (v 11) (posted_loop (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8));
   mapT (v 0) (v 1); arrv variance side (v 0) (v 1) (v 3) (v 13)].
Local Definition post_return_type variance side W E X p A a l d source_cancel posted_cancel z m :=
  let L := back W E A a l d in
  let r := reflT (mapT W E) z in
  let f := move variance side W E a z A z l r m in
  let b := move variance side W E A z a z L r f in
  let on q := thenm W E X q p in
  let y := on z in
  let by_post := post_lift_cell variance side W E X a z m p in
  let post_first := post_lift_cell variance side W E X A z f p in
  let post_second := post_lift_cell variance side W E X a z b p in
  let px := post W E X p A a l in
  let pv := post W E X p a A L in
  let py := post W E X p z z r in
  let mv1 := move variance side W X (on a) y (on A) y px py by_post in
  let mv2 := move variance side W X (on A) y (on a) y pv py mv1 in
  let midway := move variance side W X (on A) y (on a) y pv py post_first in
  let to_move := compared variance side W E X A z a z L r f p in
  let to_twice := lift_transport_arrow_equation variance side W X (on A) y (on a) y pv py post_first mv1
    (compared variance side W E X a z A z l r m p) in
  let returned := reverse_transport_readout variance side W X (on A) y (on a) y pv py px py by_post mv1
    (reflT (arrv variance side W X (on A) y) mv1)
    posted_cancel (ChiRightReturnFields.posted_unit W E X p z) in
  let returned_m := reverse_transport_readout variance side W E A z a z L r l r m f
    (reflT (arrv variance side W E A z) f)
    source_cancel (ChiRightReturnFields.direct_unit W E z) in
  let actual := post_lift_arrow_equation variance side W E X p a z b m returned_m in
  let paste := directed_arrow_equality_chain variance side W X (on a) y in
  eqT (eqT (arrv variance side W X (on a) y) post_second by_post) actual
    (paste post_second mv2 by_post (paste post_second midway mv2 to_move to_twice) returned).


Local Definition abstract_return variance side W E X p A a l d e source_cancel source_compare posted_cancel posted_compare z m :=
  coh (tel_ctx (parameters variance side))
    (post_return_type variance side (v 14) (v 13) (v 7) (v 6) (v 12) (v 11) (v 10) (v 9) (v 5) (v 3) (v 1) (v 0))
    [m; z; posted_compare; posted_cancel; source_compare; source_cancel; p; X; e; d; l; a; A; E; W].

Local Lemma return_path_substitution f W E X p a b k :
  sub f (post W E X p a b k) =
  post (sub f W) (sub f E) (sub f X) (sub f p) (sub f a) (sub f b) (sub f k).
Proof. exact (PullbackConeBaseNaturality.unary_post_path_substitution f W E X p a b k). Qed.

Local Lemma return_back_substitution f W E A a l d :
  sub f (back W E A a l d) =
  back (sub f W) (sub f E) (sub f A) (sub f a) (sub f l) (sub f d).
Proof.
  unfold ChiPostReturnLoops.back, cylinder_endpoint_chain.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  now rewrite reverse_map_equality_substitution.
Qed.

Local Lemma post_return_type_substitution f variance side W E X p A a l d source_cancel posted_cancel z m :
  sub_ty f (post_return_type variance side W E X p A a l d source_cancel posted_cancel z m) =
  post_return_type variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f A) (sub f a)
    (sub f l) (sub f d) (sub f source_cancel) (sub f posted_cancel) (sub f z) (sub f m).
Proof.
  unfold post_return_type. cbv zeta.
  rewrite !subst_eqT, !FibrationUnaryWhiskering.whisker_type_substitution, !arrow_chain_substitution.
  unfold post_lift_arrow_equation. rewrite !subst_gencoh. cbn [sub_args map].
  rewrite !ChiRightReturnFields.inverse_readout_substitution, !equation_transport_substitution,
    !moved_arrow_post_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution,
    !move_arrow_substitution, !subst_reflT, !FibrationUnaryWhiskering.whisker_type_substitution.
  unfold ChiRightReturnFields.posted_unit, ChiRightReturnFields.direct_unit.
  rewrite !subst_gencoh. cbn [sub_args map].
  with_strategy opaque [thenm postc glue PullbackLiftTotalArrow.move_lift_leg post_lift_cell]
    repeat progress (rewrite ?move_arrow_substitution,
      ?UnaryWhiskeringEquations.post_lift_cell_substitution,
      ?return_path_substitution, ?return_back_substitution,
      ?subst_reflT, ?SelfPullSubstitution.subst_mapT, ?subst_thenm).
  reflexivity.
Qed.

Local Lemma post_return_type_formed Sigma Gamma variance side W E X p A a l d source_cancel posted_cancel z m :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma d (eqm W E A A)) ->
  derivable Sigma (j_tm Gamma source_cancel (source_type W E A a l d)) ->
  derivable Sigma (j_tm Gamma posted_cancel (posted_type W E A a l d X p)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_ty Gamma (post_return_type variance side W E X p A a l d source_cancel posted_cancel z m)).
Proof.
  intros registry W_type E_type X_type p_type A_type a_type l_type d_type source_type posted_type z_type m_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E A a l W_type E_type A_type a_type l_type) as inverse.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E a A A _ d
    W_type E_type a_type A_type A_type inverse d_type) as back_type.
  change (derivable Sigma (j_tm Gamma (back W E A a l d) (eqm W E a A))) in back_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as unit_type.
  pose proof (ChiRightReturnFields.direct_unit_typed Sigma Gamma W E z W_type E_type z_type) as direct_unit.
  pose proof (ChiRightReturnFields.posted_unit_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type) as posted_unit.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a z A z _ _ m
    W_type E_type a_type z_type A_type z_type l_type unit_type m_type) as outward.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E A z a z _ _ _
    W_type E_type A_type z_type a_type z_type back_type unit_type outward) as inward.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E A z _ registry outward) as comparison.
  pose proof (reverse_transport_readout_typed variance side W E A z a z _ _ l _ m _ _ source_cancel _ Sigma Gamma
    registry W_type E_type A_type z_type a_type z_type back_type unit_type l_type unit_type m_type comparison
    source_type direct_unit) as return_m.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p a z _ m _
    W_type E_type X_type p_type a_type z_type inward m_type return_m) as left.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as image_a.
  pose proof (thenm_typed Sigma Gamma W E X A p W_type E_type X_type A_type p_type) as image_A.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as image_z.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X A a l p
    registry W_type E_type X_type A_type a_type l_type p_type) as image_l.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X a A _ p
    registry W_type E_type X_type a_type A_type back_type p_type) as image_back.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z _ p
    registry W_type E_type X_type z_type z_type unit_type p_type) as image_unit.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a z m p
    registry W_type E_type X_type a_type z_type m_type p_type) as image_m.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X _ _ _ _ _ _ _
    W_type X_type image_a image_z image_A image_z image_l image_unit image_m) as image_outward.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X _ _ _ registry image_outward) as image_reflexive.
  pose proof (reverse_transport_readout_typed variance side W X _ _ _ _ _ _ _ _ _ _ _ posted_cancel _ Sigma Gamma
    registry W_type X_type image_A image_z image_a image_z image_back image_unit image_l image_unit image_m
    image_reflexive posted_type posted_unit) as return_post.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a z A z l _ m p
    W_type E_type X_type a_type z_type A_type z_type l_type unit_type m_type p_type) as post_outward.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X A z a z _ _ _ p
    W_type E_type X_type A_type z_type a_type z_type back_type unit_type outward p_type) as post_inward.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X _ _ _ _ _ _ _ _ _
    registry W_type X_type image_A image_z image_a image_z image_back image_unit post_outward) as move_post_outward.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry post_inward) as (start_type & middle_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry return_post) as (twice_type & _).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X _ _ _ _ _ _ _ registry
    W_type X_type image_a image_z start_type middle_type twice_type post_inward move_post_outward) as compare_twice.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X _ _ _ _ _ _ _ registry
    W_type X_type image_a image_z start_type twice_type image_m compare_twice return_post) as right.
  unfold post_return_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left)) left right).
Qed.

Local Definition template variance side :=
  post_return_type variance side (v 14) (v 13) (v 7) (v 6) (v 12) (v 11) (v 10) (v 9) (v 5) (v 3) (v 1) (v 0).

Local Lemma template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 110 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  unfold template.
  apply post_return_type_formed; [exact no_definitions|..].
  all: try (match goal with |- derivable _ (j_tm _ (var ?index) _) =>
    let A := constr:(nth index D star) in
    apply (variable_derivable [] D index A); [exact formed|reflexivity]
    end).
  destruct variance, side.
  all: apply (variable_derivable [] D 0 (nth 0 D star)); [exact formed|reflexivity].
Qed.

Local Lemma abstract_return_typed Sigma Gamma variance side W E X p A a l d e source_cancel source_compare
    posted_cancel posted_compare z m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma a (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma d (eqm W E A A)) ->
  derivable Sigma (j_tm Gamma e (eqq W E A A d (reflT (mapT W E) A))) ->
  derivable Sigma (j_tm Gamma source_cancel (source_type W E A a l d)) ->
  derivable Sigma (j_tm Gamma source_compare
    (eqT (source_type W E A a l d) source_cancel (source_loop W E A a l d e))) ->
  derivable Sigma (j_tm Gamma posted_cancel (posted_type W E A a l d X p)) ->
  derivable Sigma (j_tm Gamma posted_compare
    (eqT (posted_type W E A a l d X p) posted_cancel (posted_loop W E A a l d e X p))) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma
    (abstract_return variance side W E X p A a l d e source_cancel source_compare posted_cancel posted_compare z m)
    (post_return_type variance side W E X p A a l d source_cancel posted_cancel z m)).
Proof.
  intros W_type E_type X_type p_type A_type a_type l_type d_type e_type source_type source_compare_type
    posted_type posted_compare_type z_type m_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := template variance side).
  set (args := [m; z; posted_compare; posted_cancel; source_compare; source_cancel; p; X; e; d; l; a; A; E; W]).
  assert (instance : C[^ args] = post_return_type variance side W E X p A a l d source_cancel posted_cancel z m).
  { unfold C, template. rewrite post_return_type_substitution. reflexivity. }
  rewrite <- instance.
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. exact (template_formed variance side). }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (CoherenceSound.coherent_b_sound 138). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|try assumption]).
    + apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
    + destruct variance, side; exact m_type.
Qed.

Section RightReturn.
Context (variance : sign) (side : side) (W E X p T u V h t z m : tm).

Local Definition s := thenm W V T t h.
Local Definition a := thenm W V E t (thenm V T E h u).
Local Definition A := thenm W T E s u.
Local Definition l := assoc3 W V T E t h u.
Local Definition d := post W T E u s s (reflT (mapT W T) s).
Local Definition e := PullbackConeCenterComputation.post_refl W T E u s.
Local Definition source_cancel := ChiRightReturnFields.source_loop W T E s u a l.
Local Definition posted_cancel := ChiRightReturnFields.posted_loop W T E s u a l X p.

Definition right_returned_post_type :=
  post_return_type variance side W E X p A a l d source_cancel posted_cancel z m.

Definition right_returned_post :=
  abstract_return variance side W E X p A a l d e source_cancel (source_comparison W T E s u a l)
    posted_cancel (posted_comparison W T E s u a l X p) z m.

Theorem right_returned_post_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma right_returned_post right_returned_post_type).
Proof.
  intros registry W_type E_type X_type T_type V_type p_type u_type h_type t_type z_type m_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as h_u_type.
  pose proof (thenm_typed Sigma Gamma W V E t (thenm V T E h u)
    W_type V_type E_type t_type h_u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as A_type.
  pose proof (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type) as l_type.
  pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as s_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E s s _ u registry
    W_type T_type E_type s_type s_type s_refl u_type) as d_type.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W T E u s W_type T_type E_type u_type s_type)
    as e_type.
  pose proof (ChiRightReturnFields.source_loop_typed Sigma Gamma W T E s u a l
    W_type T_type E_type s_type u_type a_type l_type) as source_type.
  pose proof (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s u a l X p
    W_type T_type E_type X_type s_type u_type p_type a_type l_type) as posted_type.
  pose proof (source_comparison_typed Sigma Gamma W T E s u a l
    W_type T_type E_type s_type u_type a_type l_type) as source_compare.
  pose proof (posted_comparison_typed Sigma Gamma W T E s u a l X p
    W_type T_type E_type X_type s_type u_type p_type a_type l_type) as posted_compare.
  exact (abstract_return_typed Sigma Gamma variance side W E X p A a l d e source_cancel _
    posted_cancel _ z m W_type E_type X_type p_type A_type a_type l_type d_type e_type source_type source_compare
    posted_type posted_compare z_type m_type).
Qed.
End RightReturn.
