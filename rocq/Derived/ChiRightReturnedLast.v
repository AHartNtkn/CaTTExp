(* The last rebased entry of the right χ return with its inverse prefix. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering GlueTyping
  LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow ResultTypeFormation SphereBridgeTyping TermFormation UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiCheckedEquationPaste ChiForwardNaturality ChiReturnPaste ChiRestrictionEquation
  ChiRightConeLiftEquality ChiRightReturnedComposition ChiRightReturnedEquationCore ChiRightReturnedPost ChiRightReturnFields
  ChiRightPrefixReturn ChiRightRestrictionPoint ChiRightUnrestriction ChiTransportFourPaste ChiTransportedEquationReflexivity
  ChiTransportedEquationReturn ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation action := lift_transport_arrow_equation.
Local Abbreviation seq_ := ChiRestrictionEquation.seq_.
Local Abbreviation path := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation post := post_lift_cell.

Local Lemma pasted_equation_endpoints Sigma Gamma variance side W X a b x y e f h :
  let C := eqT (arrv variance side W X a b) x y in
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma h (eqT C e f)) ->
  derivable Sigma (j_tm Gamma e C) /\ derivable Sigma (j_tm Gamma f C).
Proof.
  intros C registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  destruct variance, side; now apply typed_cell_endpoints in formed.
Qed.

Section Last.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t z m k r : tm).
Local Definition s := thenm W V T t h.
Local Definition flat q := thenm W T E s q.
Local Definition nested q := thenm W V E t (thenm V T E h q).
Local Definition on q := thenm W E X q p.
Local Definition assoc_path q := assoc3 W V T E t h q.
Local Definition reverse_path q := ChiRightReturnFields.back W T E s q (nested q) (assoc_path q).
Local Definition l q := path W E X p (flat q) (nested q) (assoc_path q).
Local Definition L q := path W E X p (nested q) (flat q) (reverse_path q).
Local Definition unit := path W E X p z z (reflT (mapT W E) z).
Local Definition original := ChiRightUnrestriction.original_prefix variance side W T E u u' ell s.
Local Definition restricted := ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell.
Local Definition forward := ChiRestrictionEquation.chi_precompose_comparison variance side W V T E t h u u' ell.
Local Definition backward := inverse_right_prefix variance side W V T E t h u u' ell.
Local Definition pref := post variance side W E X (nested u) (nested u') restricted p.
Local Definition pref' := post variance side W E X (flat u) (flat u') original p.
Local Definition pref_forward := ChiRestrictionEquation.prefix_comparison variance side W E X p
  (nested u) (nested u') (flat u) (flat u') (assoc_path u) (assoc_path u') restricted original forward.
Local Definition pref_backward := ChiRestrictionEquation.prefix_comparison variance side W E X p
  (flat u) (flat u') (nested u) (nested u') (reverse_path u) (reverse_path u') original restricted backward.
Local Definition m' := restrict_m variance side E T u V h W t z m.
Local Definition k' := restrict_k variance side E X p T u' V h W t z k.
Local Definition m'' := ChiRightReturnFields.restored_m variance side E T u V h W t z m.
Local Definition k'' := ChiRightReturnFields.restored_k variance side E X p T u' V h W t z k.
Local Definition r' := cone_comparison variance side E X p T u u' ell V h W t z m k r.
Local Definition r'' := ChiRightUnrestriction.equation_at_prefix variance side W E X p T u u' ell V h t s
  (reflT (mapT W T) s) z m' k' r' backward.
Local Abbreviation a := (on (nested u)).
Local Abbreviation b := (on (nested u')).
Local Abbreviation A := (on (flat u)).
Local Abbreviation B := (on (flat u')).
Local Abbreviation c := (on z).
Local Abbreviation F := (arrv variance side W X A c).
Local Abbreviation R := (arrv variance side W X a c).
Local Abbreviation move_plus := (move variance side W X a c A c (l u) unit).
Local Abbreviation move_minus := (move variance side W X A c a c (L u) unit).
Local Abbreviation action_minus := (action variance side W X A c a c (L u) unit).
Local Definition x := post variance side W E X (nested u) z m p.
Local Definition y := seq_ variance side W X a b c pref k.
Local Definition f0 := post variance side W E X (flat u) z m' p.
Local Definition f1 := move_plus x.
Local Definition f2 := move_plus y.
Local Definition f3 := seq_ variance side W X A B c (move variance side W X a b A B (l u) (l u') pref) k'.
Local Definition f4 := seq_ variance side W X A B c pref' k'.
Local Definition e0 := lift_moved_arrow_postcomposition variance side W E X (nested u) z (flat u) z
  (assoc_path u) (reflT (mapT W E) z) m p.
Local Definition e1 := action variance side W X a c A c (l u) unit x y r.
Local Definition e2 := ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B c
  (l u) (l u') unit pref k.
Local Definition e3 := ChiRestrictionEquation.chi_compose_comparison variance side W X A B c
  (move variance side W X a b A B (l u) (l u') pref) pref' k' pref_forward.

Local Definition x0 := post variance side W E X (nested u) z m'' p.
Local Definition x1 := move_minus f0.
Local Definition x2 := move_minus f1.
Local Definition y0 := move_minus f2.
Local Definition y1 := move_minus f3.
Local Definition y2 := move_minus f4.
Local Definition y3 := seq_ variance side W X a b c (move variance side W X A B a b (L u) (L u') pref') k''.
Local Definition y4 := seq_ variance side W X a b c pref k''.
Local Definition out0 := lift_moved_arrow_postcomposition variance side W E X (flat u) z (nested u) z
  (reverse_path u) (reflT (mapT W E) z) m' p.
Local Definition out1 := action_minus f0 f1 e0.
Local Definition middle := action_minus f1 f2 e1.
Local Definition mid1 := action_minus f2 f3 e2.
Local Definition mid2 := action_minus f3 f4 e3.
Local Definition back1 := ChiRestrictionEquation.chi_transport_composite variance side W X A B c a b c
  (L u) (L u') unit pref' k'.
Local Definition back2 := ChiRestrictionEquation.chi_compose_comparison variance side W X a b c
  (move variance side W X A B a b (L u) (L u') pref') pref k'' pref_backward.
Local Definition back3 := ChiRightConeRebase.change_outgoing variance side W X a b c pref k'' k
  (right_return_k variance side E X p T u' V h W t z k).
Local Definition left := post_lift_arrow_equation variance side W E X p (nested u) z m'' m
  (right_return_m variance side E T u V h W t z m).
Local Definition expanded := action_minus f0 f4 r'.
Local Definition source_cancel := ChiRightReturnFields.posted_loop W T E s u (nested u) (assoc_path u) X p.
Local Definition target_cancel := ChiRightReturnFields.posted_unit W E X p z.
Local Definition ret q := ChiTransportedEquationReturn.returned variance side W X a c A c (l u) unit (L u) unit
  source_cancel target_cancel q.
Local Definition to_y := directed_arrow_equality_chain variance side W X a c x2 y0 y middle (ret y).
Local Definition left_compare := right_returned_post variance side W E X p T u V h t z m.
Local Definition right_compare := right_returned_composition variance side W E X p T u u' ell V h t z k.
Local Definition expand_compare := transported_four_paste variance side W X A c a c (L u) unit
  f0 f1 f2 f3 f4 e0 e1 e2 e3.
Local Definition naturality := right_returned_equation_core variance side W E X p T u u' ell V h t z m k r.

Definition right_returned_last_rebased :=
  ChiRightConeRebase.rebase_right_cone_equation variance side W E X p (nested u) (nested u') z pref
    m'' m k'' k r'' (right_return_m variance side E T u V h W t z m)
    (right_return_k variance side E X p T u' V h W t z k).
Local Definition normalized := glue (view R) [x2; x; y] [(0,1,ret x);(0,2,to_y)] 1 2.
Local Definition normalize := return_paste variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
  out0 out1 middle mid1 mid2 back1 back2 back3 left (ret x) (ret y) expanded left_compare right_compare expand_compare.
Local Definition cancel := cancel_return_paste variance side W X a c x2 x y (ret x) r to_y naturality.
Definition right_returned_last := ChiTransportedEquationReflexivity.equation_chain variance side W X a c x y right_returned_last_rebased normalized r
  normalize cancel.
Definition right_returned_last_type := eqT (eqT R x y) right_returned_last_rebased r.

Local Opaque post_lift_cell pre_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
  ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison reverse_transport_readout.
Local Lemma forward_shape :
  r' = glue (view F) [f0;f1;f2;f3;f4] [(0,1,e0);(1,2,e1);(2,3,e2);(3,4,e3)] 0 4.
Proof.
  with_strategy opaque [post_lift_cell pre_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
    ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison] reflexivity.
Qed.

Local Lemma backward_shape :
  r'' = glue (view R) [x0;x1;y2;y3;y4] [(0,1,out0);(1,2,expanded);(2,3,back1);(3,4,back2)] 0 4.
Proof.
  with_strategy opaque [post_lift_cell pre_lift_cell thenm assoc3 postc PullbackLiftTotalArrow.move_lift_leg
    ChiRestrictionEquation.seq_ ChiRestrictionEquation.prefix_comparison] reflexivity.
Qed.

Local Lemma normalized_type_shape :
  return_paste_type variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x out0 middle back1 back2 back3
    left (ret x) (ret y) expanded = eqT (eqT R x y) right_returned_last_rebased normalized.
Proof. unfold return_paste_type, right_returned_last_rebased. rewrite backward_shape. reflexivity. Qed.


Local Lemma right_last_from_comparisons Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma (l u) (eqm W X A a)) ->
  derivable Sigma (j_tm Gamma (L u) (eqm W X a A)) ->
  derivable Sigma (j_tm Gamma unit (eqm W X c c)) ->
  derivable Sigma (j_tm Gamma source_cancel
    (eqq W X a a (CylinderEvaluationPostcomposition.cylinder_endpoint_chain W X a A a (L u) (l u))
      (reflT (mapT W X) a))) ->
  derivable Sigma (j_tm Gamma target_cancel
    (eqq W X c c (CylinderEvaluationPostcomposition.cylinder_endpoint_chain W X c c c unit unit)
      (reflT (mapT W X) c))) ->
  derivable Sigma (j_tm Gamma r (eqT R x y)) ->
  derivable Sigma (j_tm Gamma r' (eqT F f0 f4)) ->
  derivable Sigma (j_tm Gamma r'' (eqT R x0 y4)) ->
  derivable Sigma (j_tm Gamma left (eqT R x0 x)) ->
  derivable Sigma (j_tm Gamma back3 (eqT R y4 y)) ->
  derivable Sigma (j_tm Gamma left_compare (right_returned_post_type variance side W E X p T u V h t z m)) ->
  derivable Sigma (j_tm Gamma right_compare (right_returned_composition_type variance side W E X p T u u' ell V h t z k)) ->
  derivable Sigma (j_tm Gamma naturality (right_returned_equation_core_type variance side W E X p T u u' ell V h t z m k r)) ->
  derivable Sigma (j_tm Gamma right_returned_last right_returned_last_type).
Proof.
  intros registry W_type X_type a_type A_type c_type l_type L_type unit_type source_type target_type r_type
    forward_type backward_type left_type back3_type left_compare_type right_compare_type naturality_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry r_type)
    as (x_type & y_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X A c _ _ _ registry forward_type)
    as (f0_type & f4_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry x_type)) as R_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry f0_type)) as F_formed.
  rewrite forward_shape in forward_type.
  rewrite backward_shape in backward_type.
  assert (right_view : ty_of (view R) = R) by (destruct variance, side; reflexivity).
  assert (forward_view : ty_of (view F) = F) by (destruct variance, side; reflexivity).
  assert (right_edge : forall q q', eq_ (view R) q q' = eqT R q q') by (destruct variance, side; reflexivity).
  assert (forward_edge : forall q q', eq_ (view F) q q' = eqT F q q') by (destruct variance, side; reflexivity).
  rewrite <- right_view in R_formed. rewrite <- forward_view in F_formed.
  destruct (checked_glue_four Sigma Gamma _ _ _ _ _ _ _ _ _ _ _ F_formed forward_type)
    as (e0_type & e1_type & e2_type & e3_type).
  destruct (checked_glue_four Sigma Gamma _ _ _ _ _ _ _ _ _ _ _ R_formed backward_type)
    as (out0_type & expanded_type & back1_type & back2_type).
  rewrite forward_edge in e0_type,e1_type,e2_type,e3_type.
  rewrite right_edge in out0_type,expanded_type,back1_type,back2_type.
  pose proof (transported_four_paste_typed Sigma Gamma variance side W X A c a c (L u) unit
    f0 f1 f2 f3 f4 e0 e1 e2 e3) as distribution.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X A c _ _ _ registry e1_type)
    as (f1_type & f2_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X A c _ _ _ registry e3_type)
    as (f3_type & _).
  specialize (distribution W_type X_type A_type c_type a_type c_type L_type unit_type
    f0_type f1_type f2_type f3_type f4_type e0_type e1_type e2_type e3_type).
  unfold transported_four_paste_type in distribution. cbv zeta in distribution.
  rewrite <- forward_shape in distribution.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) unit f0 f1 e0
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e0_type) as out1_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) unit f1 f2 e1
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e1_type) as middle_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) unit f2 f3 e2
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e2_type) as mid1_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c (L u) unit f3 f4 e3
    registry W_type X_type A_type c_type a_type c_type L_type unit_type e3_type) as mid2_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry out0_type)
    as (x0_type & x1_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry middle_type)
    as (x2_type & y0_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry mid2_type)
    as (y1_type & y2_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints _ _ variance side W X a c _ _ _ registry back2_type)
    as (y3_type & y4_type).
  pose proof (ChiTransportedEquationReturn.returned_arrow_typed variance side W X a c A c (l u) unit (L u) unit
    source_cancel target_cancel Sigma Gamma) as returned.
  destruct (returned x registry W_type X_type a_type c_type A_type c_type l_type unit_type L_type unit_type
    source_type target_type x_type) as (_ & _ & ret_x_type).
  destruct (returned y registry W_type X_type a_type c_type A_type c_type l_type unit_type L_type unit_type
    source_type target_type y_type) as (_ & _ & ret_y_type).
  change (derivable Sigma (j_tm Gamma expand_compare
    (eqT (eqT R x1 y2) expanded (forward_paste R x1 x2 y0 y1 y2 out1 middle mid1 mid2)))) in distribution.
  change (derivable Sigma (j_tm Gamma left_compare (eqT (eqT R x0 x) left
    (fst (goal_paths variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
      out0 out1 mid1 mid2 back1 back2 back3 (ret x)))))) in left_compare_type.
  change (derivable Sigma (j_tm Gamma right_compare (eqT (eqT R y0 y)
    (snd (goal_paths variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
      out0 out1 mid1 mid2 back1 back2 back3 (ret x))) (ret y)))) in right_compare_type.
  pose proof (return_paste_typed Sigma Gamma variance side W X a c x0 x1 x2 y0 y1 y2 y3 y4 y x
    out0 out1 middle mid1 mid2 back1 back2 back3 left (ret x) (ret y) expanded left_compare right_compare expand_compare
    W_type X_type a_type c_type x0_type x1_type x2_type y0_type y1_type y2_type y3_type y4_type y_type x_type
    out0_type out1_type middle_type mid1_type mid2_type back1_type back2_type back3_type left_type ret_x_type ret_y_type
    expanded_type left_compare_type right_compare_type distribution) as first.
  rewrite normalized_type_shape in first.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c x2 y0 y middle (ret y)
    registry W_type X_type a_type c_type x2_type y0_type y_type middle_type ret_y_type) as to_y_type.
  change (derivable Sigma (j_tm Gamma naturality
    (eqT (eqT R x2 y) to_y (directed_arrow_equality_chain variance side W X a c x2 x y (ret x) r)))) in naturality_type.
  pose proof (cancel_return_paste_typed Sigma Gamma variance side W X a c x2 x y (ret x) r to_y naturality
    W_type X_type a_type c_type x2_type x_type y_type ret_x_type r_type to_y_type naturality_type) as second.
  destruct (pasted_equation_endpoints Sigma Gamma variance side W X a c x y _ _ _ registry first)
    as (rebased_type & normalized_type).
  exact (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma variance side W X a c x y
    right_returned_last_rebased normalized r normalize cancel
    W_type X_type a_type c_type x_type y_type rebased_type normalized_type r_type first second).
Qed.
End Last.
