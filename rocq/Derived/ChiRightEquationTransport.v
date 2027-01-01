(* Type preservation for moving a right-cone equation and its two arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound FibrationUnaryWhiskering GlueTyping
  LaxCommaProjectionTransport LiftArrowTransformEquations ProductProjectionTyping
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow ResultTypeFormation RunSound
  SelfPullSupportingCoherences SphereBridgeTyping TermFormation TypedRenaming
  UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityCancellation ChiRestrictionEquation ChiRightConeRebase ChiRightPrefixTransportTyping ChiRightConeTopChange.
Import ListNotations.
(* Unfold the cone formulas before their shared map and arrow operations. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg post_lift_cell].
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := post_lift_cell.
Local Abbreviation post_path := PullbackEndpointProjectionPasting.post_path.

Section Equation.
Context (variance : sign) (side : side) (W E X p a b c A B C left middle right old new m k : tm).
Local Definition on f := thenm W E X f p.
Local Definition old_prefix := post variance side W E X a b old p.
Local Definition new_prefix := post variance side W E X A B new p.
Local Definition moved_m := move variance side W E a c A C left right m.
Local Definition moved_k := move variance side W X (on b) (on c) (on B) (on C)
  (post_path W E X p B b middle) (post_path W E X p C c right) k.
Local Definition old_equation_type := right_cone_equation variance side W E X p a b c old_prefix m k.
Definition moved_right_equation_type := right_cone_equation variance side W E X p A B C new_prefix moved_m moved_k.
End Equation.

Local Lemma move_cone_paste_typed Sigma Gamma variance side W X a c x xm ym yc y l e q k :
  let D := arrv variance side W X a c in
  derivable Sigma (j_ty Gamma D) ->
  derivable Sigma (j_tm Gamma x D) -> derivable Sigma (j_tm Gamma xm D) ->
  derivable Sigma (j_tm Gamma ym D) -> derivable Sigma (j_tm Gamma yc D) ->
  derivable Sigma (j_tm Gamma y D) ->
  derivable Sigma (j_tm Gamma l (eqT D x xm)) -> derivable Sigma (j_tm Gamma e (eqT D xm ym)) ->
  derivable Sigma (j_tm Gamma q (eqT D ym yc)) -> derivable Sigma (j_tm Gamma k (eqT D yc y)) ->
  derivable Sigma (j_tm Gamma (glue (view D) [x;xm;ym;yc;y] [(0,1,l);(1,2,e);(2,3,q);(3,4,k)] 0 4)
    (eqT D x y)).
Proof.
  intros D formed x_type xm_type ym_type yc_type y_type l_type e_type q_type k_type.
  destruct variance, side;
    eapply glue_typed_from_coherent_template; try exact formed; try reflexivity.
  all: try solve [repeat (apply Forall_cons; [assumption|]); constructor].
  all: try solve [repeat (apply Forall_cons; [unfold typed_glue_edge; do 2 eexists;
    split; [reflexivity|split; [reflexivity|assumption]]|]); constructor].
  all: try solve [change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
    apply (run_sound [] 95 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]].
  all: apply (coherent_b_sound 85); vm_compute; reflexivity.
Qed.

Theorem move_cone_equation_typed Sigma Gamma variance side W E X p a b c A B C left middle right old new prefix m k r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma A (mapT W E)) ->
  derivable Sigma (j_tm Gamma B (mapT W E)) -> derivable Sigma (j_tm Gamma C (mapT W E)) ->
  derivable Sigma (j_tm Gamma left (eqm W E A a)) -> derivable Sigma (j_tm Gamma middle (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma right (eqm W E C c)) ->
  derivable Sigma (j_tm Gamma old (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma new (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma prefix (moved_prefix_equality variance side W E a b A B left middle old new)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a c)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (thenm W E X b p) (thenm W E X c p))) ->
  derivable Sigma (j_tm Gamma r (old_equation_type variance side W E X p a b c old m k)) ->
  derivable Sigma (j_tm Gamma (move_cone_equation variance side W E X p a b c A B C
    left middle right old new prefix m k r)
    (moved_right_equation_type variance side W E X p a b c A B C left middle right new m k)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type c_type A_type B_type C_type
    left_type middle_type right_type old_type new_type prefix_type m_type k_type r_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as image.
  pose proof (fun x y h H G J => sphere_post_equation_typed Sigma Gamma W E X x y h p
    registry W_type E_type X_type H G J p_type) as post_path_type.
  pose proof (post_path_type A a left A_type a_type left_type) as L.
  pose proof (post_path_type B b middle B_type b_type middle_type) as M.
  pose proof (post_path_type C c right C_type c_type right_type) as R.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a c A C left right m p
    W_type E_type X_type a_type c_type A_type C_type left_type right_type m_type p_type) as first.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X _ _ _ _ _ _ _ _ r
    registry W_type X_type (image a a_type) (image c c_type) (image A A_type) (image C C_type) L R r_type) as second.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a b old p
    registry W_type E_type X_type a_type b_type old_type p_type) as posted_prefix.
  pose proof (transport_composite_typed Sigma Gamma variance side W X _ _ _ _ _ _ _ _ _ _ _
    W_type X_type (image a a_type) (image b b_type) (image c c_type)
    (image A A_type) (image B B_type) (image C C_type) L M R posted_prefix k_type) as third.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p a b A B left middle old new _
    registry W_type E_type X_type p_type a_type b_type A_type B_type left_type middle_type
    old_type new_type prefix_type) as prefix_path.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    _ _ _ _ _ registry prefix_path) as (moved_prefix & new_prefix_type).
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X _ _ _ _ _ _ _
    W_type X_type (image b b_type) (image c c_type) (image B B_type) (image C C_type) M R k_type) as outgoing.
  pose proof (compose_comparison_typed Sigma Gamma variance side W X _ _ _ _ _ _ _
    W_type X_type (image A A_type) (image B B_type) (image C C_type)
    moved_prefix new_prefix_type outgoing prefix_path) as fourth.
  pose proof (fun x y h H => LaxCommaProjectionTransport.directed_equality_endpoints
    Sigma Gamma variance side W X (thenm W E X A p) (thenm W E X C p) x y h registry H) as endpoints.
  destruct (endpoints _ _ _ first) as (x_type & xm_type).
  destruct (endpoints _ _ _ second) as (_ & ym_type).
  destruct (endpoints _ _ _ third) as (_ & yc_type).
  destruct (endpoints _ _ _ fourth) as (_ & y_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry x_type)) as formed.
  exact (move_cone_paste_typed Sigma Gamma variance side W X _ _ _ _ _ _ _ _ _ _ _
    formed x_type xm_type ym_type yc_type y_type first second third fourth).
Qed.

Lemma right_comparison_shape variance side E X p T u u' ell W t z m k :
  right_cone_comparison_type variance side E X p T u u' ell W t z m k =
  old_equation_type variance side W E X p (thenm W T E t u) (thenm W T E t u') z
    (pre_lift_cell variance side W T E t u u' ell) m k.
Proof.
  rewrite ChiRightConeTopChange.right_cone_comparison_shape.
  unfold old_equation_type, old_prefix,
    ChiRightConeRebase.right_cone_equation, ChiRightConeRebase.image, ChiRightConeRebase.composite,
    ChiRightConeRebase.on, ChiRightConeRebase.prefix_compose, ChiRestrictionEquation.seq_.
  unfold pre_lift_cell, post_lift_cell.
  assert (prefix_shape : pre W t (celv variance side T E u u' ell) =
    celv variance side W E (thenm W T E t u) (thenm W T E t u')
      (term (pre W t (celv variance side T E u u' ell)))).
  { destruct variance, side; reflexivity. }
  rewrite prefix_shape at 1.
  set (prefix := term (pre W t (celv variance side T E u u' ell))).
  set (C := postc (celv variance side W E (thenm W T E t u) (thenm W T E t u') prefix) X p).
  assert (post_shape : C = celv variance side W X (thenm W E X (thenm W T E t u) p)
    (thenm W E X (thenm W T E t u') p) (term C)).
  { unfold celv at 1. rewrite <- ChiIdentityCancellation.post_arrv_hom with (m := prefix).
    fold C. now destruct C. }
  now rewrite post_shape at 1.
Qed.

Local Lemma restriction_comparison_typed Sigma Gamma variance side E X p T u u' ell V h W t z m k r :
  let a := thenm V T E h u in let b := thenm V T E h u' in
  let q := thenm W V T t h in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E (thenm W V E t a) z)) ->
  derivable Sigma (j_tm Gamma k (right_cone_base_type variance side E X p V b W t z)) ->
  derivable Sigma (j_tm Gamma r (right_cone_comparison_type variance side E X p V a b
    (pre_lift_cell variance side V T E h u u' ell) W t z m k)) ->
  derivable Sigma (j_tm Gamma
    (cone_comparison variance side E X p T u u' ell V h W t z m k r)
    (comparison_type variance side E X p T u u' ell V h W t z m k)).
Proof.
  intros a b q registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type W_type t_type
    z_type m_type k_type r_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as b_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as q_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as pulled_prefix.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t a b _
    registry W_type V_type E_type t_type a_type b_type pulled_prefix) as old_prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E q u u' ell
    registry W_type T_type E_type q_type u_type u'_type ell_type) as new_prefix_type.
  pose proof (right_precompose_prefix_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as comparison.
  rewrite right_comparison_shape in r_type.
  unfold comparison_type.
  rewrite right_comparison_shape.
  unfold cone_comparison, restrict_m, restrict_k.
  apply move_cone_equation_typed; try assumption.
  - exact (thenm_typed Sigma Gamma W V E t a W_type V_type E_type t_type a_type).
  - exact (thenm_typed Sigma Gamma W V E t b W_type V_type E_type t_type b_type).
  - exact (thenm_typed Sigma Gamma W T E q u W_type T_type E_type q_type u_type).
  - exact (thenm_typed Sigma Gamma W T E q u' W_type T_type E_type q_type u'_type).
  - exact (assoc3_typed Sigma Gamma W V T E t h u W_type V_type T_type E_type t_type h_type u_type).
  - exact (assoc3_typed Sigma Gamma W V T E t h u' W_type V_type T_type E_type t_type h_type u'_type).
  - exact (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type).
Qed.

Lemma cone_comparison_typed variance side : derivable [] (ChiRestrictionEquation.comparison_judgment variance side).
Proof.
  pose proof (cone_context_typed variance side) as formed.
  unfold ChiRestrictionEquation.comparison_judgment.
  apply restriction_comparison_typed; [constructor|..].
  all: lazymatch goal with
  | |- derivable [] (j_tm _ (var 0) _) =>
    destruct variance, side; apply (run_at_sound [] 95 100 _ _ formed); vm_compute; reflexivity
  | |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.
