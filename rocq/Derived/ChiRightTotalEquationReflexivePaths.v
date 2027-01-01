(* Compare the endpoint paths of total-coordinate transport at reflexivity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  FibrationUnaryWhiskering LiftArrowTransformEquations PullbackConeCenterComputation PullbackEndpointProjectionPasting
  Presupposition ResultTypeFormation ProductProjectionTyping SphereBridgeTyping PullbackSquarePastingLaws SubstitutionJudgment TermFormation
  PullbackLiftTotalArrow UnaryArrowTransport UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase ChiRightTotalEquationExplicit
  ChiRightTotalRebaseUnit ChiUnitTransportEquation ChiTotalRightUnitPaste.
Import ListNotations.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation join := directed_arrow_equality_chain.

Section Reflexive.
Context (variance : sign) (side : side) (W E X p a b z : tm).
Local Definition on x := thenm W E X x p.
Local Definition refl x := reflT (mapT W E) x.
Local Definition reverse_z := reverse_map_equality W E z z (refl z).
Definition image x := post W E X p x x (refl x).
Definition image_z := post W E X p z z reverse_z.
Definition image_refl x := PullbackConeCenterComputation.post_refl W E X p x.
Definition image_z_refl := ChiRightTotalRebaseUnit.posted_unit W E X p z.
Definition on_move x :=
  move variance side W X (on a) (on z) (on a) (on z) (image a) image_z x.
Definition on_move_unit x :=
  move_unit variance side W X (on a) (on z) (image a) image_z x (image_refl a) image_z_refl.

Section First.
Context (m : tm).
Local Definition M := right_total_first_moved variance side W E a z z (refl z) m.
Definition image_first m := post_lift_cell variance side W E X a z m p.
Definition first_move :=
  lift_moved_arrow_postcomposition variance side W E X a z a z (refl a) reverse_z m p.
Definition first_unit :=
  post_lift_arrow_equation variance side W E X p a z m M (right_total_first_unit variance side W E a z m).
Definition right_total_left_reflexive_type :=
  eqT (eqT (arrv variance side W X (on a) (on z)) (image_first m) (on_move (image_first m)))
    (join variance side W X (on a) (on z) (image_first m) (image_first M) (on_move (image_first m)) first_unit first_move)
    (on_move_unit (image_first m)).
End First.

Section Second.
Context (prefix k : tm).
Local Definition cmp f j := ChiRightConeRebase.prefix_compose variance side W X (on a) (on b) (on z) f j.
Definition pref := post_lift_cell variance side W E X a b prefix p.
Definition moved_pref := move variance side W X (on a) (on b) (on a) (on b) (image a) (image b) pref.
Definition k' := ChiRightTotalEquationExplicit.k_moved_with_post variance side W E X p b z z (refl z) k.
Local Definition K := right_total_second_moved variance side W E X p b z z (refl z) k.
Definition composition_move :=
  ChiRestrictionEquation.chi_transport_composite variance side W X (on a) (on b) (on z) (on a) (on b) (on z)
    (image a) (image b) image_z pref k.
Local Definition prefix_move :=
  ChiRestrictionEquation.prefix_comparison variance side W E X p a b a b (refl a) (refl b)
    prefix prefix (ChiRightTotalEquationExplicit.moved_prefix_same variance side W E a b prefix).
Local Definition prefix_unit_inverse :=
  directed_arrow_equality_reverse variance side W X (on a) (on b) pref moved_pref
    (move_unit variance side W X (on a) (on b) (image a) (image b) pref (image_refl a) (image_refl b)).
Local Definition prefix_unit_comparison_type :=
  eqT (eqT (arrv variance side W X (on a) (on b)) moved_pref pref) prefix_move prefix_unit_inverse.
Definition prefix_change :=
  ChiRestrictionEquation.chi_compose_comparison variance side W X (on a) (on b) (on z) moved_pref pref k' prefix_move.
Definition second_move :=
  ChiRightConeRebase.change_outgoing variance side W X (on a) (on b) (on z) pref k' K
    (ChiRightTotalEquationExplicit.k_comparison variance side W E X p b z z (refl z) k).
Definition second_unit :=
  ChiRightConeRebase.change_outgoing variance side W X (on a) (on b) (on z) pref k K
    (right_total_second_unit variance side W E X p b z k).
Definition right_total_right_reflexive_type :=
  let A := arrv variance side W X (on a) (on z) in
  eqT (eqT A (cmp pref k) (cmp pref K))
    (glue (view A) [cmp pref k;on_move (cmp pref k);cmp moved_pref k';cmp pref k';cmp pref K]
      [(0,1,on_move_unit (cmp pref k));(1,2,composition_move);(2,3,prefix_change);(3,4,second_move)] 0 4)
    second_unit.
End Second.
End Reflexive.

Local Definition left_parameters variance side :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 4) (v 5)].
Local Definition left_template variance side := lower_ty 7
  (right_total_left_reflexive_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Definition prefix_parameters variance side :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 4) (v 5)].
Local Definition prefix_template variance side := lower_ty 7
  (prefix_unit_comparison_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Lemma prefix_coherent variance side :
  side_holds (s_coherent (tel_ctx (prefix_parameters variance side)) (prefix_template variance side)).
Proof. apply (coherent_b_sound 115). destruct variance, side; vm_compute; reflexivity. Qed.

Definition right_total_left_reflexive variance side W E X p a z m :=
  coh (tel_ctx (left_parameters variance side)) (left_template variance side) [m;z;a;p;X;E;W].
Lemma right_total_left_reflexive_typed Sigma Gamma variance side W E X p a z m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma (right_total_left_reflexive variance side W E X p a z m)
    (right_total_left_reflexive_type variance side W E X p a z m)).
Proof.
  intros W_type E_type X_type p_type a_type endpoint_type arrow_type.
  set (args := [m;z;a;p;X;E;W]).
  assert (shape : (left_template variance side)[^args] = right_total_left_reflexive_type variance side W E X p a z m).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx (left_parameters variance side))
    (left_template variance side) args 110 115).
  - destruct variance, side. all: vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, left_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition prefix_unit_comparison variance side W E X p a b prefix :=
  coh (tel_ctx (prefix_parameters variance side)) (prefix_template variance side) [prefix;b;a;p;X;E;W].
Lemma prefix_unit_comparison_typed Sigma Gamma variance side W E X p a b prefix :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma (prefix_unit_comparison variance side W E X p a b prefix)
    (prefix_unit_comparison_type variance side W E X p a b prefix)).
Proof.
  intros W_type E_type X_type p_type a_type endpoint_type arrow_type.
  set (args := [prefix;b;a;p;X;E;W]).
  assert (shape : (prefix_template variance side)[^args] = prefix_unit_comparison_type variance side W E X p a b prefix).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx (prefix_parameters variance side))
    (prefix_template variance side) args 110 115).
  - destruct variance, side. all: vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, prefix_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Section RightSpecialized.
Context (variance : sign) (side : side) (W E X p a b z prefix k : tm).
Local Abbreviation on x := (thenm W E X x p).
Local Abbreviation source x := (image W E X p x).
Local Abbreviation source_unit x := (image_refl W E X p x).
Definition right_total_right_reflexive :=
  total_right_unit_paste variance side W X (on a) (on b) (on z)
    (source a) (source b) (image_z W E X p z) (source_unit a) (source_unit b) (image_z_refl W E X p z)
    (post_lift_cell variance side W E X a b prefix p) k
    (prefix_move variance side W E X p a b prefix)
    (prefix_unit_comparison variance side W E X p a b prefix).
Theorem right_total_right_reflexive_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma right_total_right_reflexive
    (right_total_right_reflexive_type variance side W E X p a b z prefix k)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type z_type prefix_type k_type.
  pose proof (fun g typed => thenm_typed Sigma Gamma W E X g p W_type E_type X_type typed p_type) as projected.
  pose proof (fun g typed => UnaryMapEquations.unary_map_refl_typed Sigma Gamma W E g W_type E_type typed) as point_E.
  pose proof (fun g typed => sphere_post_equation_typed Sigma Gamma W E X g g _ p
    registry W_type E_type X_type typed typed (point_E g typed) p_type) as source_type.
  pose proof (fun g typed => PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E X p g
    W_type E_type X_type p_type typed) as source_unit_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z z _ W_type E_type z_type z_type (point_E z z_type)) as inverse.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z _ p registry W_type E_type X_type z_type z_type
    inverse p_type) as target_type.
  pose proof (ChiRightTotalRebaseUnit.posted_unit_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type)
    as target_unit_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a b prefix p
    registry W_type E_type X_type a_type b_type prefix_type p_type) as pref_type.
  pose proof (prefix_unit_comparison_typed Sigma Gamma variance side W E X p a b prefix
    W_type E_type X_type p_type a_type b_type prefix_type) as prefix_compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry prefix_compared)) as comp_formed.
  assert (prefix_move_type : derivable Sigma (j_tm Gamma (prefix_move variance side W E X p a b prefix)
    (eqT (arrv variance side W X (on a) (on b))
      (move variance side W X (on a) (on b) (on a) (on b) (source a) (source b)
        (post_lift_cell variance side W E X a b prefix p)) (post_lift_cell variance side W E X a b prefix p)))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ comp_formed)). }
  pose proof (total_right_unit_paste_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    (source a) (source b) (image_z W E X p z) (source_unit a) (source_unit b) (image_z_refl W E X p z)
    (post_lift_cell variance side W E X a b prefix p) k (prefix_move variance side W E X p a b prefix)
    (prefix_unit_comparison variance side W E X p a b prefix)
    W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    (source_type _ a_type) (source_type _ b_type) target_type
    (source_unit_type _ a_type) (source_unit_type _ b_type) target_unit_type
    pref_type k_type prefix_move_type prefix_compared) as result.
  unfold right_total_right_reflexive, right_total_right_reflexive_type, second_unit,
    second_move, prefix_change, composition_move, on_move_unit, on_move, moved_pref, k', K, cmp, pref.
  unfold total_right_unit_paste_type in result.
  unfold ChiRightTotalRebaseUnit.right_total_second_unit, ChiRightTotalRebaseUnit.posted_refl_inverse,
    ChiRightTotalEquationExplicit.k_comparison, ChiRightTotalEquationExplicit.k_moved_with_post,
    ChiRightTotalEquationExplicit.k_source, ChiRightTotalEquationExplicit.k_target,
    ChiRightTotalEquationExplicit.k_identity, ChiRightTotalEquationExplicit.pZ,
    ChiRightTotalEquationExplicit.pB, right_total_second_moved.
  exact result.
Qed.
End RightSpecialized.
