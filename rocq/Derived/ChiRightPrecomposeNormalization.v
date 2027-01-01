From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* Separate the precomposed equation from the two boundary corrections. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  LiftArrowTransformEquations PullbackLiftTotalArrow PullbackSquarePastingLaws EqualityTelescopeFormation LaxCommaProjectionTransport Presupposition ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiRestrictionEquation.
Import ListNotations.
(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section Normalize.
Context (variance : sign) (side : side)
  (W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p : tm).
Local Abbreviation compose := (DirectedArrowPrecomposition.seq_ variance side W X).
Local Abbreviation arr a b := (arrv variance side W X a b).
Local Abbreviation act := (lift_transport_arrow_equation variance side W X a c A C l r).
Local Definition x0 := move variance side W X a c A C l r x.
Local Definition y0 := move variance side W X a c A C l r y.
Local Definition k := move variance side W X b c B C q r outgoing.
Local Definition p0 := move variance side W X a b A B l q prefix.
Local Definition y1 := compose A B C p0 k.
Local Definition target := compose A B C p k.
Local Definition pair0 := compose a b c prefix outgoing.
Local Definition initial := directed_arrow_equality_chain variance side W X a c x y pair0 e pair.
Local Definition after := move variance side W X a c A C l r pair0.
Local Definition composition := ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B C l q r prefix outgoing.
Local Definition prefix_back := ChiRestrictionEquation.chi_compose_comparison variance side W X A B C p p0 k moved_p.
Local Definition changed := directed_arrow_equality_reverse variance side W X A C target y1 prefix_back.
Local Definition actual := precompose_directed_transport variance side W X a b c A B C l q r
  x prefix outgoing m p initial moved_m moved_p.
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X A C).
Definition precompose_normalized_right :=
  cat y0 after target (act y pair0 pair) (cat after y1 target composition changed).
Definition precompose_normalized_type := eqT (eqT (arr A C) m target) actual
  (rebase_directed_equation variance side W X A C x0 m y0 target
    (directed_arrow_equality_reverse variance side W X A C m x0 moved_m)
    (act x y e) precompose_normalized_right).
End Normalize.

Local Definition parameters variance side :=
  let S a b := arrv variance side (v 0) (v 1) (v a) (v b) in
  let move a b A B l r x := PullbackLiftTotalArrow.move_lift_leg variance side
    (v 0) (v 1) (v a) (v b) (v A) (v B) (v l) (v r) (v x) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 2);eqm (v 0) (v 1) (v 6) (v 3);eqm (v 0) (v 1) (v 7) (v 4);
   S 2 4; S 2 4; S 2 3; S 3 4; S 5 7; S 5 6;
   eqT (S 2 4) (v 11) (v 12);
   eqT (S 2 4) (v 12) (DirectedArrowPrecomposition.seq_ variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 13) (v 14));
   eqT (S 5 7) (v 15) (move 2 4 5 7 8 10 11);
   eqT (S 5 6) (v 16) (move 2 3 5 6 8 9 13)].
Local Definition template variance side := lower_ty 21
  (precompose_normalized_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
    (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20)).
Definition precompose_normalized variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [moved_p;moved_m;pair;e;p;m;outgoing;prefix;y;x;r;q;l;C;B;A;c;b;a;X;W].

Local Lemma template_coherent variance side : side_holds
  (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 110). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma precompose_normalized_formed Sigma Gamma variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p :
  let S := arrv variance side W X a c in
  let T := arrv variance side W X A C in
  let U := arrv variance side W X A B in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma q (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma x S) -> derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma outgoing (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma m T) -> derivable Sigma (j_tm Gamma p U) ->
  derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma pair (eqT S y (DirectedArrowPrecomposition.seq_ variance side W X a b c prefix outgoing))) ->
  derivable Sigma (j_tm Gamma moved_m (eqT T m (move variance side W X a c A C l r x))) ->
  derivable Sigma (j_tm Gamma moved_p (eqT U p (move variance side W X a b A B l q prefix))) ->
  derivable Sigma (j_ty Gamma
    (precompose_normalized_type variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p)).
Proof.
  intros S T U registry W_type X_type a_type b_type c_type A_type B_type C_type l_type q_type r_type x_type y_type
    prefix_type outgoing_type m_type p_type e_type pair_type moved_m_type moved_p_type.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X a b c A B C l q r
    prefix outgoing W_type X_type a_type b_type c_type A_type B_type C_type l_type q_type r_type prefix_type outgoing_type)
    as product_step.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a c A C l r x y e registry
    W_type X_type a_type c_type A_type C_type l_type r_type e_type) as core.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a c A C l r y
    (pair0 variance side W X a b c prefix outgoing) pair registry W_type X_type a_type c_type A_type C_type
    l_type r_type pair_type) as pair_step.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X b c B C q r outgoing
    W_type X_type b_type c_type B_type C_type q_type r_type outgoing_type) as k_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X a b A B l q prefix
    W_type X_type a_type b_type A_type B_type l_type q_type prefix_type) as p0_type.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X A B C p
    _ _ moved_p W_type X_type A_type B_type C_type p_type p0_type k_type moved_p_type) as prefix_step.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry prefix_step) as (target_type & y1_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry product_step) as (after_type & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry core) as (x0_type & y0_type).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X A C m registry m_type) as m_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X A C _ registry target_type) as target_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X A C _ _ _ moved_m _
    W_type X_type A_type C_type m_type x0_type m_type moved_m_type m_refl) as reverse_m.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X A C _ _ _ _ _
    W_type X_type A_type C_type target_type y1_type target_type prefix_step target_refl) as reverse_prefix.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A C _ _ _ _ _
    registry W_type X_type A_type C_type after_type y1_type target_type product_step reverse_prefix) as after_move.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A C _ _ _ _ _
    registry W_type X_type A_type C_type y0_type after_type target_type pair_step after_move) as right_path.
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X A C _ _ _ _ _ _ _
    registry W_type X_type A_type C_type x0_type m_type y0_type target_type reverse_m core right_path) as normalized.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a c
    _ _ _ registry pair_type) as (_ & original_product_typed).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c _ _ _ _ _
    registry W_type X_type a_type c_type x_type y_type original_product_typed e_type pair_type) as initial_type.
  pose proof (precompose_directed_transport_typed Sigma Gamma variance side W X a b c A B C l q r
    x prefix outgoing m p _ moved_m moved_p W_type X_type a_type b_type c_type A_type B_type C_type
    l_type q_type r_type x_type prefix_type outgoing_type m_type p_type initial_type moved_m_type moved_p_type) as actual_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry normalized)).
  - exact actual_type.
  - exact normalized.
Qed.

Local Lemma precompose_template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side = precompose_normalized_type variance side
    (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply precompose_normalized_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Theorem precompose_normalized_typed Sigma Gamma variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p :
  let S := arrv variance side W X a c in
  let T := arrv variance side W X A C in
  let U := arrv variance side W X A B in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma q (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma x S) -> derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma outgoing (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma m T) -> derivable Sigma (j_tm Gamma p U) ->
  derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma pair (eqT S y (DirectedArrowPrecomposition.seq_ variance side W X a b c prefix outgoing))) ->
  derivable Sigma (j_tm Gamma moved_m (eqT T m (move variance side W X a c A C l r x))) ->
  derivable Sigma (j_tm Gamma moved_p (eqT U p (move variance side W X a b A B l q prefix))) ->
  derivable Sigma (j_tm Gamma (precompose_normalized variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p)
    (precompose_normalized_type variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p)).
Proof.
  intros S T U W_type X_type a_type b_type c_type A_type B_type C_type l_type q_type r_type x_type y_type
    prefix_type outgoing_type m_type p_type e_type pair_type moved_m_type moved_p_type.
  set (args := [moved_p;moved_m;pair;e;p;m;outgoing;prefix;y;x;r;q;l;C;B;A;c;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    precompose_normalized_type variance side W X a b c A B C l q r x y prefix outgoing m p e pair moved_m moved_p).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (precompose_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
