From CaTTExp.Facts Require Import GenericTemplateInstantiation ConeSubstitution NamedTermSubstitution
  PasteSubstitution SelfPullSubstitution SelfPullDataSubstitution PullbackConeBaseNaturality.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution.
(* The incoming endpoint of the identity precomposition equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CanonicalCylinderPostcomposition CoherenceSound EqualityTelescopeFormation GlueTyping LaxCommaProjectionTransport
  ProductProjectionTyping ResultTypeFormation RunSound SelfPullSupportingCoherences SphereBridgeTyping ContractionReflexivityTyping FibrationUnaryWhiskering
  CylinderEvaluationPostcomposition DirectedArrowEquality LiftArrowTransformEquations
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws
  Presupposition SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import LastMapNaturality ChiRightIdentityTransportAction ChiRightIdentityGeometry ChiRightIdentityOutgoing.
Import ListNotations.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg
  directed_arrow_equality_chain post_lift_cell pre_lift_cell lift_transport_arrow_equation].

Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation inv := reverse_map_equality.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Boundary.
Context (variance : sign) (side : side)
  (W E X a z b d f p alpha back source unit joined m : tm).
Local Abbreviation id := (id_ob W).
Local Abbreviation pr Y := (ChiRightIdentityGeometry.pre_obj W Y).
Local Abbreviation a0 := (pr E a).
Local Abbreviation z0 := (pr E z).
Local Abbreviation z_back := (ChiRightIdentityGeometry.z_back W E z).
Local Abbreviation fixed := (ChiRightIdentityGeometry.fixed W E).
Local Abbreviation src := (ChiRightIdentityGeometry.src W E b d f back source).
Local Abbreviation dst := (ChiRightIdentityGeometry.dst W E a b f source unit).
Local Abbreviation on := (ChiRightIdentityGeometry.on W E X p).
Local Abbreviation m0 := (ChiRightIdentityGeometry.m0 W E a z d alpha variance side m).
Local Abbreviation m1 := (ChiRightIdentityGeometry.m1 W E a z b d f alpha back source variance side m).
Local Abbreviation m2 := (ChiRightIdentityGeometry.m2 W E a z b d f alpha back source variance side m).
Local Abbreviation result := (ChiRightIdentityGeometry.result W E a z b f source unit variance side m).
Local Definition post_arrow a b x := post_lift_cell variance side W E X a b x p.
Local Definition post_eq_boundary a b h := post W E X p a b h.
Local Abbreviation flat := (ChiRightIdentityGeometry.flat W E X p).
Local Definition post_path a b x y e := post_lift_arrow_equation variance side W E X p a b x y e.
Local Definition move_X a b A B q r :=
  move variance side W X (on a) (on b) (on A) (on B) (post_eq_boundary A a q) (post_eq_boundary B b r).
Local Definition step a b A B q r x :=
  lift_moved_arrow_postcomposition variance side W E X a b A B q r x p.
Local Definition before := pre_lift_cell variance side W W X id (on a) (on z) (post_arrow a z m).
Local Definition flat_move := move variance side W X (pr X (on a)) (pr X (on z))
  (on a0) (on z0) (flat a) (flat z).
Local Definition lift_path a b A B q r x y e :=
  lift_transport_arrow_equation variance side W X (on a) (on b) (on A) (on B)
    (post_eq_boundary A a q) (post_eq_boundary B b r) x y e.
Local Definition inter := lift_arrow_whiskering_interchange variance side W W E X id a z m p.
Local Definition face0 := step a0 z0 d z0 alpha (fixed z0) (ChiRightIdentityGeometry.raw W E a z variance side m).
Local Definition face1 := step d z0 f z0 src (fixed z0) m0.
Local Definition face2 := step f z0 f z (fixed f) z_back m1.
Local Definition right_face := step a z f z dst (fixed z) m.
Local Definition l := incoming_identity_field variance side W E a z b d f alpha back source unit joined m.
Local Definition raw_X := post_arrow a0 z0 (ChiRightIdentityGeometry.raw W E a z variance side m).
Local Definition normalized0 := move_X a0 z0 d z0 alpha (fixed z0) (flat_move before).
Local Definition normalized1 := move_X d z0 f z0 src (fixed z0) normalized0.
Local Definition old := move_X f z0 f z (fixed f) z_back normalized1.
Local Definition new := move_X a z f z dst (fixed z) (post_arrow a z m).
Local Definition l2_boundary := flat a.
Local Definition r2_boundary := flat z.
Local Definition l3_boundary := post_eq_boundary d a0 alpha.
Local Definition r3_boundary := post_eq_boundary z0 z0 (fixed z0).
Local Definition l4_boundary := post_eq_boundary f d src.
Local Definition r4_boundary := r3_boundary.
Local Definition l5_boundary := post_eq_boundary f f (fixed f).
Local Definition r5_boundary := post_eq_boundary z z0 z_back.
Local Definition L_boundary := post_eq_boundary f a dst.
Local Definition R_boundary := post_eq_boundary z z (fixed z).
Local Definition source_eq := incoming_identity_source W E a b d f alpha back source unit joined X p.
Local Definition total_eq := incoming_identity_target W E X z p.
Local Definition middle := identity_transport_arrow variance side W X (on a) (on z)
  (on a0) (on z0) (on d) (on z0) (on f) (on z0) (on f) (on z)
  l2_boundary r2_boundary l3_boundary r3_boundary l4_boundary r4_boundary l5_boundary r5_boundary L_boundary R_boundary source_eq total_eq (post_arrow a z m).
Local Abbreviation cat A B := (directed_arrow_equality_chain variance side W X (on A) (on B)).
Local Definition first :=
  cat d z0 (post_arrow d z0 m0) (move_X a0 z0 d z0 alpha (fixed z0) raw_X) normalized0 face0
    (lift_path a0 z0 d z0 alpha (fixed z0) raw_X (flat_move before) inter).
Local Definition second :=
  cat f z0 (post_arrow f z0 m1) (move_X d z0 f z0 src (fixed z0) (post_arrow d z0 m0)) normalized1 face1
    (lift_path d z0 f z0 src (fixed z0) (post_arrow d z0 m0) normalized0 first).
Local Definition third :=
  cat f z (post_arrow f z m2) (move_X f z0 f z (fixed f) z_back (post_arrow f z0 m1)) old face2
    (lift_path f z0 f z (fixed f) z_back (post_arrow f z0 m1) normalized1 second).
Local Definition lhs := glue (view (arrv variance side W X (on f) (on z)))
  [post_arrow f z m2;post_arrow f z m2;post_arrow f z result;old;new]
  [(0,1,post_path f z m2 m2 (reflT (arrv variance side W E f z) m2));
   (1,2,post_path f z m2 result l);(0,3,third);(3,4,middle)] 2 4.
Definition incoming_identity_boundary_type := eqT
  (eqT (arrv variance side W X (on f) (on z)) (post_arrow f z result) new) lhs right_face.
End Boundary.

Local Definition boundary_parameters variance side := ChiRightIdentityGeometry.geometry_parameters ++ [star;mapT (v 1) (v 12)] ++
  [arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition boundary_template variance side := lower_ty 15
  (incoming_identity_boundary_type variance side (v 0) (v 1) (v 12) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 13) (v 7) (v 8) (v 9) (v 10) (v 11) (v 14)).
Definition incoming_identity_boundary variance side W E X a z b d f p alpha back source unit joined m :=
  coh (tel_ctx (boundary_parameters variance side)) (boundary_template variance side)
    [m;p;X;joined;unit;source;back;alpha;f;d;b;z;a;E;W].

Local Lemma boundary_coherent variance side :
  side_holds (s_coherent (tel_ctx (boundary_parameters variance side)) (boundary_template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma move_chain_typed Sigma Gamma variance side W X a b A B q r x' x y p e :
  let S := arrv variance side W X a b in
  let T := arrv variance side W X A B in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B q r in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma q (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma p (eqT T x' (move x))) -> derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma (directed_arrow_equality_chain variance side W X A B x' (move x) (move y) p
    (lift_transport_arrow_equation variance side W X a b A B q r x y e)) (eqT T x' (move y))).
Proof.
  intros S T move registry W_type X_type a_type b_type A_type B_type q_type r_type p_type e_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a b A B q r x y e
    registry W_type X_type a_type b_type A_type B_type q_type r_type e_type) as lifted.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    _ _ _ registry p_type) as (x'_type & mx_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    _ _ _ registry lifted) as (_ & my_type).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A B
    _ _ _ _ _ registry W_type X_type A_type B_type x'_type mx_type my_type p_type lifted).
Qed.

Local Lemma incoming_lhs_paste_typed Sigma Gamma variance side W X a b x y z old new p q r h :
  let D := arrv variance side W X a b in
  derivable Sigma (j_ty Gamma D) ->
  derivable Sigma (j_tm Gamma x D) -> derivable Sigma (j_tm Gamma y D) -> derivable Sigma (j_tm Gamma z D) ->
  derivable Sigma (j_tm Gamma old D) -> derivable Sigma (j_tm Gamma new D) ->
  derivable Sigma (j_tm Gamma p (eqT D x y)) -> derivable Sigma (j_tm Gamma q (eqT D y z)) ->
  derivable Sigma (j_tm Gamma r (eqT D x old)) -> derivable Sigma (j_tm Gamma h (eqT D old new)) ->
  derivable Sigma (j_tm Gamma (glue (view D) [x;y;z;old;new] [(0,1,p);(1,2,q);(0,3,r);(3,4,h)] 2 4) (eqT D z new)).
Proof.
  intros D formed x_type y_type z_type old_type new_type p_type q_type r_type h_type.
  destruct variance, side; eapply glue_typed_from_coherent_template; try exact formed; try reflexivity.
  all: try solve [repeat constructor; assumption].
  all: try solve [
    repeat (apply Forall_cons; [unfold typed_glue_edge; do 2 eexists; split; [reflexivity|split; [reflexivity|assumption]]|]); constructor].
  all: try solve [change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
    apply (run_sound [] 95 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]].
  all: apply (coherent_b_sound 85); vm_compute; reflexivity.
Qed.

Section Formation.
Context (Sigma : list opaque) (Gamma : list ty) (variance : sign) (side : side)
  (W E X a z b d f p alpha back source unit joined m : tm).
Local Abbreviation I := (id_ob W).
Local Abbreviation pre Y := (ChiRightIdentityGeometry.pre_obj W Y).
Local Abbreviation z0 := (pre E z).
Local Abbreviation a0 := (pre E a).
Local Abbreviation beta := (unit_l W E z).
Local Abbreviation fixed := (ChiRightIdentityGeometry.fixed W E).
Local Abbreviation z_back := (ChiRightIdentityGeometry.z_back W E z).
Local Abbreviation src := (ChiRightIdentityGeometry.src W E b d f back source).
Local Abbreviation dst := (ChiRightIdentityGeometry.dst W E a b f source unit).
Local Abbreviation on := (ChiRightIdentityGeometry.on W E X p).
Local Abbreviation moved2 := (ChiRightIdentityGeometry.m2 W E a z b d f alpha back source variance side m).
Local Abbreviation returned := (ChiRightIdentityGeometry.result W E a z b f source unit variance side m).
Local Abbreviation image := (post_arrow variance side W E X p).
Local Abbreviation edge a b := (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on b)).
Local Abbreviation arr a b := (arrv variance side W X (on a) (on b)).
Local Abbreviation Earr a b := (arrv variance side W E a b).

Local Lemma boundary_formed :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d a0)) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) ->
  derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma m (Earr a z)) ->
  derivable Sigma (j_ty Gamma (incoming_identity_boundary_type variance side W E X a z b d f p alpha back source unit joined m)).
Proof.
  intros registry W_type E_type X_type a_type z_type b_type d_type f_type p_type alpha_type back_type source_type
    unit_type joined_type m_type.
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity.
  pose proof (fun x H => thenm_typed Sigma Gamma W W E I x W_type W_type E_type identity H) as pre_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E X x y e p
    registry W_type E_type X_type H K J p_type) as post_type.
  pose proof (pre_type a a_type) as a0_type.
  pose proof (pre_type z z_type) as z0_type.
  pose proof (refl_type z0 z0_type) as z0_refl.
  pose proof (refl_type f f_type) as f_refl.
  pose proof (refl_type z z_type) as z_refl.
  pose proof (post_type z0 z0 (fixed z0) z0_type z0_type z0_refl) as z0_post.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f b d source back
    W_type E_type f_type b_type d_type source_type back_type) as src_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f b a source unit
    W_type E_type f_type b_type a_type source_type unit_type) as dst_type.
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z0 z beta W_type E_type z0_type z_type beta_type) as z_inv.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W E I a z m registry W_type W_type E_type identity
    a_type z_type m_type) as raw_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a0 z0 d z0 alpha (fixed z0) _
    W_type E_type a0_type z0_type d_type z0_type alpha_type z0_refl raw_type) as m0_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E d z0 f z0 src (fixed z0) _
    W_type E_type d_type z0_type f_type z0_type src_type z0_refl m0_type) as m1_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a0 z0 d z0 alpha (fixed z0) _ p
    W_type E_type X_type a0_type z0_type d_type z0_type alpha_type z0_refl raw_type p_type) as first_face.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X d z0 f z0 src (fixed z0) _ p
    W_type E_type X_type d_type z0_type f_type z0_type src_type z0_refl m0_type p_type) as second_face.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X f z0 f z (fixed f) z_back _ p
    W_type E_type X_type f_type z0_type f_type z_type f_refl z_inv m1_type p_type) as third_face.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a z f z dst (fixed z) m p
    W_type E_type X_type a_type z_type f_type z_type dst_type z_refl m_type p_type) as direct.
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W W E X I a z m p
    W_type W_type E_type X_type identity a_type z_type m_type p_type) as interchange.
  assert (inter_type : derivable Sigma (j_tm Gamma
    (lift_arrow_whiskering_interchange variance side W W E X I a z m p)
    (eqT (arr a0 z0) (raw_X variance side W E X a z p m)
      (flat_move variance side W E X a z p (before variance side W E X a z p m))))).
  { rewrite lift_arrow_whiskering_interchange_shape in interchange. exact interchange. }
  unfold lift_moved_arrow_postcomposition_type in first_face, second_face, third_face, direct.
  pose proof (move_chain_typed Sigma Gamma variance side W X (on a0) (on z0) (on d) (on z0) _ _ _ _ _ _ _
    registry W_type X_type (on_type a0 a0_type) (on_type z0 z0_type) (on_type d d_type) (on_type z0 z0_type)
    (post_type d a0 alpha d_type a0_type alpha_type) z0_post first_face inter_type) as first_path.
  pose proof (move_chain_typed Sigma Gamma variance side W X (on d) (on z0) (on f) (on z0) _ _ _ _ _ _ _
    registry W_type X_type (on_type d d_type) (on_type z0 z0_type) (on_type f f_type) (on_type z0 z0_type)
    (post_type f d src f_type d_type src_type) z0_post second_face first_path) as second_path.
  pose proof (move_chain_typed Sigma Gamma variance side W X (on f) (on z0) (on f) (on z) _ _ _ _ _ _ _
    registry W_type X_type (on_type f f_type) (on_type z0 z0_type) (on_type f f_type) (on_type z z_type)
    (post_type f f (fixed f) f_type f_type f_refl) (post_type z z0 z_back z_type z0_type z_inv) third_face second_path) as third_path.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a z m p registry
    W_type E_type X_type a_type z_type m_type p_type) as image_type.
  pose proof (identity_geometry_action_typed variance side W E X a z b d f p alpha back source unit joined
    (image a z m) Sigma Gamma registry W_type E_type X_type a_type z_type b_type d_type f_type p_type
    alpha_type back_type source_type unit_type joined_type image_type) as core.
  pose proof (incoming_identity_field_typed Sigma Gamma variance side W E a z b d f alpha back source unit joined m
    W_type E_type a_type z_type b_type d_type f_type alpha_type back_type source_type unit_type joined_type m_type)
    as lower.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E f z
    moved2 returned _ registry lower) as (m2_type & returned_type).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E f z moved2 registry m2_type) as m2_refl.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p f z moved2 moved2 _
    W_type E_type X_type p_type f_type z_type m2_type m2_type m2_refl) as post_refl.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p f z moved2 returned _
    W_type E_type X_type p_type f_type z_type m2_type returned_type lower) as post_lower.
  destruct (edge f z _ _ _ registry third_path) as (m2_img & old_type).
  destruct (edge f z _ _ _ registry direct) as (ret_img & new_type).
  assert (form : derivable Sigma (j_ty Gamma (arr f z))) by
    exact (Logic.proj2 (term_presupposition _ _ _ _ registry ret_img)).
  assert (path_formed : derivable Sigma (j_ty Gamma
    (eqT (arr f z) (image f z returned) (new variance side W E X a z b f p source unit m)))).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ registry direct)). }
  assert (path : derivable Sigma (j_tm Gamma (lhs variance side W E X a z b d f p alpha back source unit joined m)
    (eqT (arr f z) (image f z returned) (new variance side W E X a z b f p source unit m)))).
  {
    unfold lhs.
    apply incoming_lhs_paste_typed; [exact form|exact m2_img|exact m2_img|exact ret_img|exact old_type|exact new_type
      |exact post_refl|exact post_lower|exact third_path|].
    unfold ChiRightIdentityOutgoing.actor, ChiRightIdentityOutgoing.raw, ChiRightIdentityOutgoing.desired in core.
    unfold middle, old, new.
    exact core.
  }
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _ path_formed path direct).
Qed.
End Formation.

Local Lemma boundary_post_substitution rho W E X p a b h :
  sub rho (post W E X p a b h) =
  post (sub rho W) (sub rho E) (sub rho X) (sub rho p) (sub rho a) (sub rho b) (sub rho h).
Proof. apply PullbackConeBaseNaturality.unary_post_path_substitution. Qed.

Local Lemma boundary_chain_substitution rho W X a b c h k :
  sub rho (chain W X a b c h k) =
  chain (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho h) (sub rho k).
Proof. unfold cylinder_endpoint_chain. rewrite subst_glue, subst_mH. reflexivity. Qed.

Local Lemma boundary_interchange_substitution rho variance side W U E X h a b z p :
  sub rho (lift_arrow_whiskering_interchange variance side W U E X h a b z p) =
  lift_arrow_whiskering_interchange variance side (sub rho W) (sub rho U) (sub rho E) (sub rho X)
    (sub rho h) (sub rho a) (sub rho b) (sub rho z) (sub rho p).
Proof. destruct variance; reflexivity. Qed.

Local Lemma boundary_coh_substitution rho D A args :
  sub rho (coh D A args) = coh D A (sub_args rho args).
Proof. reflexivity. Qed.

(* Follow the syntax of each boundary expression with substitution and
   congruence lemmas. This keeps the expanded pasting out of kernel conversion. *)
Local Ltac boundary_substitute step :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
    tryif constr_eq lhs rhs then reflexivity else
    lazymatch lhs with
      | sub _ (thenm _ _ _ _ _) => etransitivity; [apply subst_thenm|boundary_substitute step]
      | sub _ (id_ob _) => etransitivity; [apply subst_identity|boundary_substitute step]
      | sub _ (assoc3 _ _ _ _ _ _ _) => etransitivity; [apply SelfPullDataSubstitution.subst_assoc3|boundary_substitute step]
      | sub _ (unit_l _ _ _) => etransitivity; [apply subst_unit_l|boundary_substitute step]
      | sub _ (reflT _ _) => etransitivity; [apply subst_reflT|boundary_substitute step]
      | sub _ (post _ _ _ _ _ _ _) => etransitivity; [apply boundary_post_substitution|boundary_substitute step]
      | sub _ (chain _ _ _ _ _ _ _) => etransitivity; [apply boundary_chain_substitution|boundary_substitute step]
      | sub _ (inv _ _ _ _ _) => etransitivity; [apply reverse_map_equality_substitution|boundary_substitute step]
      | sub _ (move _ _ _ _ _ _ _ _ _ _ _) => etransitivity; [apply move_arrow_substitution|boundary_substitute step]
      | sub _ (post_lift_cell _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply UnaryWhiskeringEquations.post_lift_cell_substitution|boundary_substitute step]
      | sub _ (pre_lift_cell _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply UnaryWhiskeringEquations.pre_lift_cell_substitution|boundary_substitute step]
      | sub _ (lift_arrow_whiskering_interchange _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply boundary_interchange_substitution|boundary_substitute step]
      | sub _ (lift_transport_arrow_equation _ _ _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply equation_transport_substitution|boundary_substitute step]
      | sub _ (directed_arrow_equality_reverse _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply arrow_reverse_substitution|boundary_substitute step]
      | sub _ (directed_arrow_equality_chain _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply arrow_chain_substitution|boundary_substitute step]
      | sub_ty _ (eqT _ _ _) => etransitivity; [apply subst_eqT|boundary_substitute step]
      | sub_ty _ (arrv _ _ _ _ _ _) =>
        etransitivity; [apply FibrationUnaryWhiskering.whisker_type_substitution|boundary_substitute step]
      | sub_ty _ (mapT _ _) => etransitivity; [apply SelfPullSubstitution.subst_mapT|boundary_substitute step]
      | sub _ (gencoh _ _ _) => etransitivity; [apply subst_gencoh|cbn [sub_args map]; boundary_substitute step]
      | sub _ (coh _ _ _) => etransitivity; [apply boundary_coh_substitution|cbn [sub_args map]; boundary_substitute step]
      | _ =>
        tryif let rule := step lhs in idtac then
          let rule := step lhs in etransitivity; [apply rule|boundary_substitute step]
        else lazymatch lhs with
        | sub _ _ => fail 1 "Missing term substitution for" lhs
        | sub_ty _ _ => fail 1 "Missing type substitution for" lhs
        | ?fn ?arg =>
          lazymatch rhs with
          | ?gn ?arg' =>
            let F := type of fn in
            let A := type of arg in
            let B := type of lhs in
            refine (@f_equal2 F A B (fun f x => f x) fn gn arg arg' _ _);
            boundary_substitute step
          end
        end
      end
  end.

Local Lemma boundary_old_substitution rho variance side W E X a z b d f p alpha back source m :
  sub rho (old variance side W E X a z b d f p alpha back source m) =
    old variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho b) (sub rho d) (sub rho
    f) (sub rho p) (sub rho alpha) (sub rho back) (sub rho source) (sub rho m).
Proof.
  cbv beta iota zeta delta [old normalized1 normalized0 move_X post_eq_boundary flat_move before post_arrow
    ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on ChiRightIdentityGeometry.fixed
    ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst
    ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.a0].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (lift_moved_arrow_postcomposition _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(moved_arrow_post_substitution)
    end).
Qed.

Local Lemma boundary_new_substitution rho variance side W E X a z b f p source unit m :
  sub rho (new variance side W E X a z b f p source unit m) =
    new variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho b) (sub rho f) (sub rho
    p) (sub rho source) (sub rho unit) (sub rho m).
Proof.
  cbv beta iota zeta delta [new move_X post_eq_boundary post_arrow ChiRightIdentityGeometry.pre_obj
    ChiRightIdentityGeometry.on ChiRightIdentityGeometry.fixed ChiRightIdentityGeometry.flat
    ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst ChiRightIdentityGeometry.z_back
    ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.a0].
  boundary_substitute ltac:(fun term => lazymatch term with | O => constr:(eq_refl) end).
Qed.

Local Lemma boundary_middle_substitution rho variance side W E X a z b d f p alpha back source unit joined m :
  sub rho (middle variance side W E X a z b d f p alpha back source unit joined m) =
    middle variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho b) (sub rho d) (sub
    rho f) (sub rho p) (sub rho alpha) (sub rho back) (sub rho source) (sub rho unit) (sub rho joined) (sub rho m).
Proof.
  cbv beta iota zeta delta [middle l2_boundary r2_boundary l3_boundary r3_boundary l4_boundary r4_boundary
    l5_boundary r5_boundary L_boundary R_boundary source_eq total_eq post_arrow post_eq_boundary
    ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on ChiRightIdentityGeometry.fixed
    ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst
    ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.a0
    identity_transport_arrow incoming_identity_source incoming_identity_target].
    rewrite !boundary_coh_substitution. cbn [sub_args map]. boundary_substitute ltac:(fun term => lazymatch term
    with | O => constr:(eq_refl) end).
Qed.

Local Lemma boundary_first_substitution rho variance side W E X a z d p alpha m :
  sub rho (first variance side W E X a z d p alpha m) =
    first variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho d) (sub rho p) (sub
    rho alpha) (sub rho m).
Proof.
  cbv beta iota zeta delta [first normalized0 move_X raw_X flat_move before inter face0 post_arrow lift_path
    post_eq_boundary step ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on
    ChiRightIdentityGeometry.fixed ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src
    ChiRightIdentityGeometry.dst ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0
    ChiRightIdentityGeometry.a0 ChiRightIdentityGeometry.raw ChiRightIdentityGeometry.m0
    ChiRightIdentityGeometry.m1 ChiRightIdentityGeometry.m2].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (lift_moved_arrow_postcomposition _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(moved_arrow_post_substitution)
    end).
Qed.

Local Lemma boundary_second_substitution rho variance side W E X a z b d f p alpha back source m :
  sub rho (second variance side W E X a z b d f p alpha back source m) =
    second variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho b) (sub rho d) (sub
    rho f) (sub rho p) (sub rho alpha) (sub rho back) (sub rho source) (sub rho m).
Proof.
  cbv beta iota zeta delta [second normalized1 normalized0 move_X post_eq_boundary flat_move before face1 post_arrow
    lift_path step ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on ChiRightIdentityGeometry.fixed
    ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst
    ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.a0
    ChiRightIdentityGeometry.raw ChiRightIdentityGeometry.m0 ChiRightIdentityGeometry.m1
    ChiRightIdentityGeometry.m2].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (lift_moved_arrow_postcomposition _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(moved_arrow_post_substitution)
    | sub _ (first _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_first_substitution)
    end).
Qed.

Local Lemma boundary_third_substitution rho variance side W E X a z b d f p alpha back source m :
  sub rho (third variance side W E X a z b d f p alpha back source m) =
    third variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho b) (sub rho d) (sub
    rho f) (sub rho p) (sub rho alpha) (sub rho back) (sub rho source) (sub rho m).
Proof.
  cbv beta iota zeta delta [third normalized1 normalized0 move_X post_eq_boundary flat_move before face2 post_arrow
    lift_path step ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on ChiRightIdentityGeometry.fixed
    ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst
    ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.a0
    ChiRightIdentityGeometry.raw ChiRightIdentityGeometry.m0 ChiRightIdentityGeometry.m1
    ChiRightIdentityGeometry.m2].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (lift_moved_arrow_postcomposition _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(moved_arrow_post_substitution)
    | sub _ (old _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_old_substitution)
    | sub _ (second _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_second_substitution)
    end).
Qed.

Local Lemma boundary_lhs_substitution rho variance side W E X a z b d f p alpha back source unit joined m :
  sub rho (lhs variance side W E X a z b d f p alpha back source unit joined m) =
    lhs variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub rho b) (sub rho d) (sub rho
    f) (sub rho p) (sub rho alpha) (sub rho back) (sub rho source) (sub rho unit) (sub rho joined) (sub rho m).
Proof.
  cbv beta iota zeta delta [lhs post_path l post_arrow ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on
    ChiRightIdentityGeometry.fixed ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src
    ChiRightIdentityGeometry.dst ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0
    ChiRightIdentityGeometry.a0 ChiRightIdentityGeometry.raw ChiRightIdentityGeometry.m0
    ChiRightIdentityGeometry.m1 ChiRightIdentityGeometry.m2 ChiRightIdentityGeometry.result].
  rewrite subst_glue, <- view_substitution. cbn [sub_args map].
  cbv beta iota zeta delta [incoming_identity_field post_lift_arrow_equation].
  rewrite !subst_gencoh. cbn [sub_args map].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (old _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_old_substitution)
    | sub _ (new _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_new_substitution)
    | sub _ (middle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_middle_substitution)
    | sub _ (third _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_third_substitution)
    end).
Qed.

Local Lemma boundary_incoming_identity_boundary_type_substitution rho variance side W E X a z b d f p alpha back source unit joined m :
  sub_ty rho (incoming_identity_boundary_type variance side W E X a z b d f p alpha back source unit joined m) =
    incoming_identity_boundary_type variance side (sub rho W) (sub rho E) (sub rho X) (sub rho a) (sub rho z) (sub
    rho b) (sub rho d) (sub rho f) (sub rho p) (sub rho alpha) (sub rho back) (sub rho source) (sub rho unit) (sub
    rho joined) (sub rho m).
Proof.
  cbv beta iota zeta delta [incoming_identity_boundary_type right_face step post_arrow
    ChiRightIdentityGeometry.pre_obj ChiRightIdentityGeometry.on ChiRightIdentityGeometry.fixed
    ChiRightIdentityGeometry.flat ChiRightIdentityGeometry.src ChiRightIdentityGeometry.dst
    ChiRightIdentityGeometry.z_back ChiRightIdentityGeometry.z0 ChiRightIdentityGeometry.a0
    ChiRightIdentityGeometry.result].
  boundary_substitute ltac:(fun term =>
    lazymatch term with
    | sub _ (lift_moved_arrow_postcomposition _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(moved_arrow_post_substitution)
    | sub _ (new _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_new_substitution)
    | sub _ (lhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => constr:(boundary_lhs_substitution)
    end).
Qed.

Local Lemma boundary_instantiation variance side W E X a z b d f p alpha back source unit joined m :
  (boundary_template variance side)[^[m;p;X;joined;unit;source;back;alpha;f;d;b;z;a;E;W]] =
  incoming_identity_boundary_type variance side W E X a z b d f p alpha back source unit joined m.
Proof.
  unfold boundary_template.
  change [m;p;X;joined;unit;source;back;alpha;f;d;b;z;a;E;W] with
    (rev [W;E;a;z;b;d;f;alpha;back;source;unit;joined;X;p;m]).
  rewrite (template_lower_instance [W;E;a;z;b;d;f;alpha;back;source;unit;joined;X;p;m]).
  rewrite boundary_incoming_identity_boundary_type_substitution.
  reflexivity.
Qed.

Local Lemma boundary_template_formed variance side :
  derivable [] (j_ty (tel_ctx (boundary_parameters variance side)) (boundary_template variance side)).
Proof.
  set (D := tel_ctx (boundary_parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : boundary_template variance side = incoming_identity_boundary_type variance side
    (v 14) (v 13) (v 2) (v 12) (v 11) (v 10) (v 9) (v 8) (v 1) (v 7) (v 6) (v 5) (v 4) (v 3) (v 0)).
  { transitivity ((boundary_template variance side)[^ids 15]).
    - symmetry. apply ChiRightIdentityTransportAction.lowered_template_identity.
    - apply boundary_instantiation. }
  rewrite shape.
  apply boundary_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Lemma incoming_identity_boundary_typed Sigma Gamma variance side W E X a z b d f p alpha back source unit joined m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma b (mapT W E)) -> derivable Sigma (j_tm Gamma d (mapT W E)) ->
  derivable Sigma (j_tm Gamma f (mapT W E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W E d (ChiRightIdentityGeometry.pre_obj W E a))) ->
  derivable Sigma (j_tm Gamma back (eqm W E b d)) -> derivable Sigma (j_tm Gamma source (eqm W E f b)) ->
  derivable Sigma (j_tm Gamma unit (eqm W E b a)) -> derivable Sigma (j_tm Gamma joined (join_type W E a b d alpha back unit)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma (incoming_identity_boundary variance side W E X a z b d f p alpha back source unit joined m)
    (incoming_identity_boundary_type variance side W E X a z b d f p alpha back source unit joined m)).
Proof.
  intros W_type E_type X_type a_type z_type b_type d_type f_type p_type alpha_type back_type source_type unit_type joined_type m_type.
  set (args := [m;p;X;joined;unit;source;back;alpha;f;d;b;z;a;E;W]).
  pose proof (boundary_instantiation variance side W E X a z b d f p alpha back source unit joined m) as shape.
  fold args in shape.
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (boundary_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply boundary_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, boundary_parameters, ChiRightIdentityGeometry.geometry_parameters.
    destruct variance, side;
    let take H := (apply arguments_ext_iff; split; [|lazymatch goal with |- ?G => exact (H <: G) end]) in
    take m_type; take p_type; take X_type; take joined_type; take unit_type;
      take source_type; take back_type; take alpha_type; take f_type; take d_type;
      take b_type; take z_type; take a_type; take E_type; take W_type;
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
