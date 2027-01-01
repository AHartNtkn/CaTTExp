From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* Preserve the normalized comparison through a change of right-cone endpoints. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations
  ProductProjectionTyping PullbackEndpointProjectionPasting PullbackLiftTotalArrow SphereBridgeTyping UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiOutgoingTransportReturn ChiRestrictionEquation
  ChiRightConeRebase ChiRightEquationNormalizationStep ChiRightNormalizationReadout.
(* Prefer unfolding the local transport formulas over the common pasting. *)
Local Strategy 1000 [thenm postc glue].
Module Q := ChiRestrictionEquation.
Module S := ChiRightEquationNormalizationStep.

Record cone_normalization := {
  cone_first : tm;
  cone_second : tm;
  cone_top : tm;
  normalized_source : tm;
  normalized_target : tm;
  normalized_middle : tm;
  normalized_source_path : tm;
  normalized_target_path : tm
}.

Definition cone_normalization_type variance side W X a b from_ to_ actual data :=
  S.previous_type variance side W X a b from_ (normalized_source data) (normalized_target data) to_
    (normalized_middle data) actual (normalized_source_path data) (normalized_target_path data).

Section Step.
Context (variance : sign) (side : side)
  (W E X p a b c A B C l m r old_pref new_pref pref_path first outgoing equation x0 y0 e0 left right checked : tm).
Local Abbreviation on x := (thenm W E X x p).
Local Abbreviation post_path x y h := (PullbackEndpointProjectionPasting.post_path W E X p x y h).
Local Abbreviation image x y h := (post_lift_cell variance side W E X x y h p).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X).
Local Abbreviation E_move := (PullbackLiftTotalArrow.move_lift_leg variance side W E).
Local Abbreviation X_move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Definition l' := post_path A a l.
Local Definition m' := post_path B b m.
Local Definition r' := post_path C c r.
Local Definition old_m := image a c first.
Local Definition old_prefix := image a b old_pref.
Local Definition old_pair := compose (on a) (on b) (on c) old_prefix outgoing.
Local Definition final_m := image A C (E_move a c A C l r first).
Local Definition final_prefix := image A B new_pref.
Local Definition final_k := X_move (on b) (on c) (on B) (on C) m' r' outgoing.
Local Definition final_pair := compose (on A) (on B) (on C) final_prefix final_k.
Local Definition moved_prefix := X_move (on a) (on b) (on A) (on B) l' m' old_prefix.
Local Definition separated := compose (on A) (on B) (on C) moved_prefix final_k.
Local Definition post_move := lift_moved_arrow_postcomposition variance side W E X a c A C l r first p.
Local Definition pair_move := Q.chi_transport_composite variance side W X (on a) (on b) (on c) (on A) (on B) (on C)
  l' m' r' old_prefix outgoing.
Local Definition prefix_face := Q.prefix_comparison variance side W E X p a b A B l m old_pref new_pref pref_path.
Local Definition change_prefix := Q.chi_compose_comparison variance side W X (on A) (on B) (on C)
  moved_prefix final_prefix final_k prefix_face.
Definition normalization_move_equation :=
  Q.move_cone_equation variance side W E X p a b c A B C l m r old_pref new_pref pref_path first outgoing equation.
Definition normalized_cone_step_type :=
  normalized_equation_step_type variance side W X (on a) (on c) (on A) (on C) l' r' old_m x0 y0 old_pair e0
    equation left right final_m separated final_pair post_move pair_move change_prefix.
Definition normalized_cone_step :=
  normalized_equation_step variance side W X (on a) (on c) (on A) (on C) l' r' old_m x0 y0 old_pair e0
    equation left right checked final_m separated final_pair post_move pair_move change_prefix.

Local Definition action := X_move (on a) (on c) (on A) (on C) l' r'.
Definition normalized_cone_step_data : cone_normalization :=
  {| cone_first := E_move a c A C l r first;
     cone_second := final_k;
     cone_top := normalization_move_equation;
     normalized_source := action x0;
     normalized_target := action y0;
     normalized_middle := lift_transport_arrow_equation variance side W X (on a) (on c) (on A) (on C)
       l' r' x0 y0 e0;
     normalized_source_path := S.normalized_left variance side W X (on a) (on c) (on A) (on C)
       l' r' old_m x0 left final_m post_move;
     normalized_target_path := S.normalized_right variance side W X (on a) (on c) (on A) (on C)
       l' r' y0 old_pair right separated final_pair pair_move change_prefix |}.

Theorem normalized_cone_step_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma A (mapT W E)) ->
  derivable Sigma (j_tm Gamma B (mapT W E)) -> derivable Sigma (j_tm Gamma C (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma m (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W E C c)) ->
  derivable Sigma (j_tm Gamma old_pref (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma new_pref (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma pref_path (moved_prefix_equality variance side W E a b A B l m old_pref new_pref)) ->
  derivable Sigma (j_tm Gamma first (arrv variance side W E a c)) ->
  derivable Sigma (j_tm Gamma outgoing (arrv variance side W X (on b) (on c))) ->
  derivable Sigma (j_tm Gamma checked (S.previous_type variance side W X (on a) (on c) old_m x0 y0 old_pair e0 equation left right)) ->
  derivable Sigma (j_tm Gamma normalized_cone_step normalized_cone_step_type).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type c_type A_type B_type C_type l_type m_type r_type
    old_pref_type new_pref_type pref_path_type first_type outgoing_type checked_type.
  destruct (normalized_comparison_inputs Sigma Gamma variance side W X (on a) (on c) x0 old_m y0 old_pair
    left e0 right equation checked registry checked_type) as (equation_type & x0_type & y0_type & e0_type & left_type & right_type).
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x y h H G J => sphere_post_equation_typed Sigma Gamma W E X x y h p registry
    W_type E_type X_type H G J p_type) as post_type.
  pose proof (post_type A a l A_type a_type l_type) as l'_type.
  pose proof (post_type B b m B_type b_type m_type) as m'_type.
  pose proof (post_type C c r C_type c_type r_type) as r'_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a b old_pref p registry
    W_type E_type X_type a_type b_type old_pref_type p_type) as old_prefix_type.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X
    (on a) (on b) (on c) (on A) (on B) (on C) l' m' r' old_prefix outgoing
    W_type X_type (on_type a a_type) (on_type b b_type) (on_type c c_type) (on_type A A_type)
    (on_type B B_type) (on_type C C_type) l'_type m'_type r'_type old_prefix_type outgoing_type) as pair_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a c A C l r first p
    W_type E_type X_type a_type c_type A_type C_type l_type r_type first_type p_type) as post_move_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a b A B l m old_pref p
    W_type E_type X_type a_type b_type A_type B_type l_type m_type old_pref_type p_type) as prefix_square_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a b A B l m old_pref
    W_type E_type a_type b_type A_type B_type l_type m_type old_pref_type) as pref_move_type.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p A B _ new_pref pref_path
    W_type E_type X_type p_type A_type B_type pref_move_type new_pref_type pref_path_type) as pref_post.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on A) (on B)
    _ _ _ registry prefix_square_type) as (pref_move_post & moved_pref_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on A) (on B)
    _ _ _ registry pref_post) as (_ & final_pref_type).
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X (on A) (on B)
    _ _ _ _ _ W_type X_type (on_type A A_type) (on_type B B_type)
    pref_move_post moved_pref_type final_pref_type prefix_square_type pref_post) as prefix_face_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X (on b) (on c) (on B) (on C)
    m' r' outgoing W_type X_type (on_type b b_type) (on_type c c_type) (on_type B B_type) (on_type C C_type)
    m'_type r'_type outgoing_type) as final_k_type.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X (on A) (on B) (on C)
    _ _ _ prefix_face W_type X_type (on_type A A_type) (on_type B B_type) (on_type C C_type)
    moved_pref_type final_pref_type final_k_type prefix_face_type) as prefix_change_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on c)
    _ _ _ registry equation_type) as (old_m_type & old_pair_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on A) (on C)
    _ _ _ registry post_move_type) as (final_m_type & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on A) (on C)
    _ _ _ registry prefix_change_type) as (separated_type & final_pair_type).
  exact (normalized_equation_step_typed Sigma Gamma variance side W X (on a) (on c) (on A) (on C)
    l' r' old_m x0 y0 old_pair e0 equation left right checked final_m separated final_pair post_move pair_move change_prefix
    W_type X_type (on_type a a_type) (on_type c c_type) (on_type A A_type) (on_type C C_type) l'_type r'_type
    old_m_type x0_type y0_type old_pair_type e0_type equation_type left_type right_type checked_type
    final_m_type separated_type final_pair_type post_move_type pair_type prefix_change_type).
Qed.
Theorem normalized_cone_step_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) -> derivable Sigma (j_tm Gamma A (mapT W E)) ->
  derivable Sigma (j_tm Gamma B (mapT W E)) -> derivable Sigma (j_tm Gamma C (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma m (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W E C c)) ->
  derivable Sigma (j_tm Gamma old_pref (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma new_pref (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma pref_path (moved_prefix_equality variance side W E a b A B l m old_pref new_pref)) ->
  derivable Sigma (j_tm Gamma first (arrv variance side W E a c)) ->
  derivable Sigma (j_tm Gamma outgoing (arrv variance side W X (on b) (on c))) ->
  derivable Sigma (j_tm Gamma checked (S.previous_type variance side W X (on a) (on c) old_m x0 y0 old_pair e0 equation left right)) ->
  derivable Sigma (j_tm Gamma normalized_cone_step
    (cone_normalization_type variance side W X (on A) (on C)
      (image A C (cone_first normalized_cone_step_data))
      (compose (on A) (on B) (on C) final_prefix (cone_second normalized_cone_step_data))
      (cone_top normalized_cone_step_data) normalized_cone_step_data)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type c_type A_type B_type C_type l_type m_type r_type
    old_pref_type new_pref_type pref_path_type first_type outgoing_type checked_type.
  pose proof (normalized_cone_step_typed Sigma Gamma registry W_type E_type X_type p_type a_type b_type c_type
    A_type B_type C_type l_type m_type r_type old_pref_type new_pref_type pref_path_type first_type outgoing_type checked_type) as typed.
  unfold normalized_cone_step_type, normalized_equation_step_type, S.normalized, S.moved in typed.
  unfold cone_normalization_type, S.previous_type, S.previous.
  cbn [normalized_cone_step_data cone_first cone_second cone_top normalized_source normalized_target normalized_middle normalized_source_path normalized_target_path].
  unfold normalization_move_equation.
  cbv beta iota zeta delta [Q.move_cone_equation Q.l' Q.r' Q.last' Q.image_path
    Q.post_arrow Q.seq_base Q.old_base Q.new_base Q.moved_base Q.on Q.move].
  exact typed.
Qed.
End Step.
