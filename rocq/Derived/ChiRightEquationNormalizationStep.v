(* Normalize one transport of a right-cone equation while accumulating its two endpoint paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  FibrationUnaryWhiskering LiftArrowTransformEquations PullbackLiftTotalArrow PullbackSquarePastingLaws
  EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition ResultTypeFormation
  RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiRightMoveConePaste.
Import ListNotations.
(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.

Section Step.
Context (variance : sign) (side : side)
  (W X a b A B l r x x0 y0 y e0 e p q checked x' Y y' p' q1 q2 : tm).
Local Abbreviation S := (arrv variance side W X a b).
Local Abbreviation T := (arrv variance side W X A B).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B l r).
Local Abbreviation lift_ := (lift_transport_arrow_equation variance side W X a b A B l r).
Local Definition previous :=
  rebase_directed_equation variance side W X a b x0 x y0 y
    (directed_arrow_equality_reverse variance side W X a b x x0 p) e0 q.
Local Definition previous_type := eqT (eqT S x y) e previous.
Local Definition moved :=
  glue (view T) [x';move x;move y;Y;y']
    [(0,1,p');(1,2,lift_ x y e);(2,3,q1);(3,4,q2)] 0 4.
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X A B).
Definition normalized_left := cat x' (move x) (move x0) p' (lift_ x x0 p).
Definition normalized_right := cat (move y0) (move y) y' (lift_ y0 y q) (cat (move y) Y y' q1 q2).
Local Definition normalized :=
  rebase_directed_equation variance side W X A B (move x0) x' (move y0) y'
    (directed_arrow_equality_reverse variance side W X A B x' (move x0) normalized_left)
    (lift_ x0 y0 e0) normalized_right.
Definition normalized_equation_step_type := eqT (eqT T x' y') moved normalized.
End Step.

Local Definition parameters variance side :=
  let S := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let T := arrv variance side (v 0) (v 1) (v 4) (v 5) in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
   S;S;S;S;eqT S (v 9) (v 10);eqT S (v 8) (v 11);eqT S (v 8) (v 9);eqT S (v 10) (v 11);
   previous_type variance side (v 0) (v 1) (v 2) (v 3) (v 8) (v 9) (v 10) (v 11)
     (v 12) (v 13) (v 14) (v 15);
   T;T;T;eqT T (v 17) (move (v 8));eqT T (move (v 11)) (v 18);eqT T (v 18) (v 19)].
Local Definition template variance side := lower_ty 23 (normalized_equation_step_type variance side
  (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)
  (v 13) (v 14) (v 15) (v 17) (v 18) (v 19) (v 20) (v 21) (v 22)).
Definition normalized_equation_step variance side W X a b A B l r x x0 y0 y e0 e p q checked x' Y y' p' q1 q2 :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [q2;q1;p';y';Y;x';checked;q;p;e;e0;y;y0;x0;x;r;l;B;A;b;a;X;W].

Local Lemma template_coherent variance side : side_holds
  (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma step_formed Sigma Gamma variance side W X a b A B l r x x0 y0 y e0 e p q checked x' Y y' p' q1 q2 :
  let S := arrv variance side W X a b in
  let T := arrv variance side W X A B in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B l r in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma x S) -> derivable Sigma (j_tm Gamma x0 S) ->
  derivable Sigma (j_tm Gamma y0 S) -> derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma e0 (eqT S x0 y0)) -> derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma p (eqT S x x0)) -> derivable Sigma (j_tm Gamma q (eqT S y0 y)) ->
  derivable Sigma (j_tm Gamma checked (previous_type variance side W X a b x x0 y0 y e0 e p q)) ->
  derivable Sigma (j_tm Gamma x' T) -> derivable Sigma (j_tm Gamma Y T) -> derivable Sigma (j_tm Gamma y' T) ->
  derivable Sigma (j_tm Gamma p' (eqT T x' (move x))) ->
  derivable Sigma (j_tm Gamma q1 (eqT T (move y) Y)) -> derivable Sigma (j_tm Gamma q2 (eqT T Y y')) ->
  derivable Sigma (j_ty Gamma
    (normalized_equation_step_type variance side W X a b A B l r x x0 y0 y e0 e p q x' Y y' p' q1 q2)).
Proof.
  intros S T move registry W_type X_type a_type b_type A_type B_type l_type r_type x_type x0_type y0_type y_type
    e0_type e_type p_type q_type checked_type x'_type Y_type y'_type p'_type q1_type q2_type.
  pose proof (fun u v w H =>
    lift_transport_arrow_equation_typed Sigma Gamma variance side W X a b A B l r u v w registry
      W_type X_type a_type b_type A_type B_type l_type r_type H) as transport.
  pose proof (transport x y e e_type) as moved_e.
  pose proof (transport x x0 p p_type) as moved_p.
  pose proof (transport y0 y q q_type) as moved_q.
  pose proof (transport x0 y0 e0 e0_type) as moved_e0.
  pose proof (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    (move x) (move y) _ registry moved_e) as (mx & my).
  pose proof (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    (move x0) (move y0) _ registry moved_e0) as (mx0 & my0).
  pose proof (right_move_cone_paste_typed Sigma Gamma variance side W X A B
    x' (move x) (move y) Y y' p' _ q1 q2
    W_type X_type A_type B_type x'_type mx my Y_type y'_type p'_type moved_e q1_type q2_type) as grouping.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry grouping)) as grouping_formed.
  assert (moved_type : derivable Sigma (j_tm Gamma (moved variance side W X a b A B l r x y e x' Y y' p' q1 q2)
    (eqT T x' y'))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ grouping_formed)). }
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A B x' (move x) (move x0)
    p' _ registry W_type X_type A_type B_type x'_type mx mx0 p'_type moved_p) as left.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X A B x' registry x'_type) as refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X A B x' (move x0) x'
    _ _ W_type X_type A_type B_type x'_type mx0 x'_type left refl) as reverse_left.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A B (move y) Y y' q1 q2
    registry W_type X_type A_type B_type my Y_type y'_type q1_type q2_type) as target.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A B (move y0) (move y) y' _ _
    registry W_type X_type A_type B_type my0 my y'_type moved_q target) as right.
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X A B (move x0) x' (move y0) y'
    _ _ _ registry W_type X_type A_type B_type mx0 x'_type my0 y'_type reverse_left moved_e0 right) as normalized_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry moved_type)).
  - exact moved_type.
  - exact normalized_type.
Qed.

Local Lemma step_template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side = normalized_equation_step_type variance side
    (v 22) (v 21) (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply step_formed with (checked := var 6).
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Theorem normalized_equation_step_typed Sigma Gamma variance side W X a b A B l r x x0 y0 y e0 e p q checked x' Y y' p' q1 q2 :
  let S := arrv variance side W X a b in
  let T := arrv variance side W X A B in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B l r in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma x S) -> derivable Sigma (j_tm Gamma x0 S) ->
  derivable Sigma (j_tm Gamma y0 S) -> derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma e0 (eqT S x0 y0)) -> derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma p (eqT S x x0)) -> derivable Sigma (j_tm Gamma q (eqT S y0 y)) ->
  derivable Sigma (j_tm Gamma checked (previous_type variance side W X a b x x0 y0 y e0 e p q)) ->
  derivable Sigma (j_tm Gamma x' T) -> derivable Sigma (j_tm Gamma Y T) -> derivable Sigma (j_tm Gamma y' T) ->
  derivable Sigma (j_tm Gamma p' (eqT T x' (move x))) ->
  derivable Sigma (j_tm Gamma q1 (eqT T (move y) Y)) -> derivable Sigma (j_tm Gamma q2 (eqT T Y y')) ->
  derivable Sigma (j_tm Gamma (normalized_equation_step variance side W X a b A B l r x x0 y0 y e0 e p q checked x' Y y' p' q1 q2)
    (normalized_equation_step_type variance side W X a b A B l r x x0 y0 y e0 e p q x' Y y' p' q1 q2)).
Proof.
  intros S T move W_type X_type a_type b_type A_type B_type l_type r_type x_type x0_type y0_type y_type
    e0_type e_type p_type q_type checked_type x'_type Y_type y'_type p'_type q1_type q2_type.
  set (args := [q2;q1;p';y';Y;x';checked;q;p;e;e0;y;y0;x0;x;r;l;B;A;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    normalized_equation_step_type variance side W X a b A B l r x x0 y0 y e0 e p q x' Y y' p' q1 q2).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (step_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
