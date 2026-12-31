(* Read typed endpoint transports and combine the two groups in the χ return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  DirectedArrowEquality DirectedEndpointTransportLaws LaxCommaProjectionTransport LiftArrowTransformEquations
  Presupposition PullbackLiftTotalArrow ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryArrowTransport
  UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Local Lemma unary_move_inputs Sigma Gamma gap W E a b A B l r z :
  derivable Sigma (j_tm Gamma (move_unary_arrow gap W E a b A B l r z) (unary_arrow gap W E A B)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) /\ derivable Sigma (j_tm Gamma b (mapT W E)) /\
  derivable Sigma (j_tm Gamma A (mapT W E)) /\ derivable Sigma (j_tm Gamma B (mapT W E)) /\
  derivable Sigma (j_tm Gamma l (eqm W E A a)) /\ derivable Sigma (j_tm Gamma r (eqm W E B b)) /\
  derivable Sigma (j_tm Gamma z (unary_arrow gap W E a b)).
Proof.
  intro typed.
  apply term_derivation_iff in typed as (premises & row & checked).
  set (D := tel_ctx (UnaryArrowTransport.move_parameters gap)).
  set (C := unary_arrow gap (v 8) (v 7) (v 4) (v 3)).
  change (Some ([j_ty D C; j_side (s_coherent D C); j_sub Gamma [z; r; l; B; A; b; a; E; W] D],
    unary_arrow gap W E A B) = Some (premises, unary_arrow gap W E A B)) in row.
  inversion row; subst premises.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as arguments.
  apply substitution_iff in arguments as [_ arguments].
  repeat (apply arguments_ext_iff in arguments as [arguments ?]).
  repeat split; assumption.
Qed.

Local Lemma move_inputs Sigma Gamma variance side W E a b A B l r z :
  derivable Sigma (j_tm Gamma (move variance side W E a b A B l r z) (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) /\ derivable Sigma (j_tm Gamma b (mapT W E)) /\
  derivable Sigma (j_tm Gamma A (mapT W E)) /\ derivable Sigma (j_tm Gamma B (mapT W E)) /\
  derivable Sigma (j_tm Gamma l (eqm W E A a)) /\ derivable Sigma (j_tm Gamma r (eqm W E B b)) /\
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)).
Proof.
  destruct variance; intro typed.
  - exact (unary_move_inputs Sigma Gamma (gap_at side) W E a b A B l r z typed).
  - destruct (unary_move_inputs Sigma Gamma (gap_at side) W E b a B A r l z typed)
      as (b_type & a_type & B_type & A_type & r_type & l_type & z_type).
    repeat split; assumption.
Qed.

Local Definition pair_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 6) (v 4); eqm (v 0) (v 1) (v 7) (v 5); arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition pair_transport_type variance side W E a b A B C D l r l' r' z :=
  eqT (arrv variance side W E C D) (move variance side W E A B C D l' r' (move variance side W E a b A B l r z))
    (move variance side W E a b C D (cylinder_endpoint_chain W E C A a l' l) (cylinder_endpoint_chain W E D B b r' r) z).
Local Definition pair_transport variance side W E a b A B C D l r l' r' z :=
  gencoh (pair_parameters variance side)
    (pair_transport_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; E; a; b; A; B; C; D; l; r; l'; r'; z].
Local Lemma pair_transport_template variance side :
  derivable [] (j_tm (tel_ctx (pair_parameters variance side))
    (pair_transport variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (pair_transport_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 59 [] _ empty).
  destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma pair_transport_typed Sigma Gamma variance side W E a b A B C D l r l' r' z :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma (move variance side W E A B C D l' r' (move variance side W E a b A B l r z))
    (arrv variance side W E C D)) ->
  derivable Sigma (j_tm Gamma (pair_transport variance side W E a b A B C D l r l' r' z)
    (pair_transport_type variance side W E a b A B C D l r l' r' z)).
Proof.
  intros registry W_type E_type typed.
  destruct (move_inputs Sigma Gamma variance side W E A B C D l' r' _ typed)
    as (_ & _ & C_type & D_type & l'_type & r'_type & first).
  destruct (move_inputs Sigma Gamma variance side W E a b A B l r z first)
    as (a_type & b_type & A_type & B_type & l_type & r_type & z_type).
  pose proof (derivable_registry_extension [] Sigma _ (pair_transport_template variance side)) as generic.
  set (args := [z; r'; l'; r; l; D; C; B; A; b; a; E; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx (pair_parameters variance side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as result.
  assert (type_instance : pair_transport_type variance side W E a b A B C D l r l' r' z =
    (pair_transport_type variance side (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
      (v 4) (v 3) (v 2) (v 1) (v 0))[^ args]) by (destruct variance, side; lazy; reflexivity).
  now rewrite <- type_instance in result.
Qed.

Section FourMoves.
Context (variance : sign) (side : side) (W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z : tm).
Local Definition step1 := move variance side W E a0 b0 a1 b1 l1 r1 z.
Local Definition step2 := move variance side W E a1 b1 a2 b2 l2 r2 step1.
Local Definition step3 := move variance side W E a2 b2 a3 b3 l3 r3 step2.
Definition four_moves := move variance side W E a3 b3 a4 b4 l4 r4 step3.

Local Lemma four_grouping_typed Sigma Gamma :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma four_moves (arrv variance side W E a4 b4)) ->
  derivable Sigma (j_tm Gamma
    (four_endpoint_transports variance side W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z)
    (four_endpoint_transports_type variance side W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z)) /\
  derivable Sigma (j_tm Gamma z (arrv variance side W E a0 b0)).
Proof.
  intros W_type E_type typed.
  destruct (move_inputs Sigma Gamma variance side W E a3 b3 a4 b4 l4 r4 step3 typed)
    as (a3_type & b3_type & a4_type & b4_type & l4_type & r4_type & third).
  destruct (move_inputs Sigma Gamma variance side W E a2 b2 a3 b3 l3 r3 step2 third)
    as (a2_type & b2_type & _ & _ & l3_type & r3_type & second).
  destruct (move_inputs Sigma Gamma variance side W E a1 b1 a2 b2 l2 r2 step1 second)
    as (a1_type & b1_type & _ & _ & l2_type & r2_type & first).
  destruct (move_inputs Sigma Gamma variance side W E a0 b0 a1 b1 l1 r1 z first)
    as (a0_type & b0_type & _ & _ & l1_type & r1_type & z_type).
  split; [|exact z_type].
  exact (four_endpoint_transports_typed Sigma Gamma variance side W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z
    W_type E_type a0_type a1_type a2_type a3_type a4_type b0_type b1_type b2_type b3_type b4_type
    l1_type r1_type l2_type r2_type l3_type r3_type l4_type r4_type z_type).
Qed.
End FourMoves.

Local Definition identity_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); arrv variance side (v 0) (v 1) (v 2) (v 3)].
Local Definition identity_transport variance side W E a b z :=
  move variance side W E a b a b (reflT (mapT W E) a) (reflT (mapT W E) b) z.
Local Definition identity_transport_type variance side W E a b z :=
  eqT (arrv variance side W E a b) (identity_transport variance side W E a b z) z.
Local Definition identity_transport_computation variance side W E a b z :=
  gencoh (identity_parameters variance side) (identity_transport_type variance side (v 0) (v 1) (v 2) (v 3) (v 4))
    [W; E; a; b; z].
Local Lemma identity_template_typed variance side :
  derivable [] (j_tm (tel_ctx (identity_parameters variance side))
    (identity_transport_computation variance side (v 4) (v 3) (v 2) (v 1) (v 0))
    (identity_transport_type variance side (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 38 [] _ empty).
  destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma identity_transport_computation_typed Sigma Gamma variance side W E a b z :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma (identity_transport_computation variance side W E a b z)
    (identity_transport_type variance side W E a b z)).
Proof.
  intros registry W_type E_type a_type b_type z_type.
  pose proof (derivable_registry_extension [] Sigma _ (identity_template_typed variance side)) as generic.
  set (args := [z; b; a; E; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx (identity_parameters variance side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as result.
  assert (type_instance : identity_transport_type variance side W E a b z =
    (identity_transport_type variance side (v 4) (v 3) (v 2) (v 1) (v 0))[^ args])
    by (destruct variance, side; lazy; reflexivity).
  now rewrite <- type_instance in result.
Qed.

Section Return.
Context (variance : sign) (side : side) (W E a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  l1 r1 l2 r2 l3 r3 l4 r4 l5 r5 l6 r6 l7 r7 l8 r8 z : tm).
Local Definition lower_stack := four_moves variance side W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4 z.
Definition eight_moves := four_moves variance side W E a4 a5 a6 a7 a0 b4 b5 b6 b7 b0 l5 r5 l6 r6 l7 r7 l8 r8 lower_stack.
Local Definition lower_source := four_endpoint_paths W E a0 a1 a2 a3 a4 l1 l2 l3 l4.
Local Definition lower_target := four_endpoint_paths W E b0 b1 b2 b3 b4 r1 r2 r3 r4.
Local Definition upper_source := four_endpoint_paths W E a4 a5 a6 a7 a0 l5 l6 l7 l8.
Local Definition upper_target := four_endpoint_paths W E b4 b5 b6 b7 b0 r5 r6 r7 r8.
Local Definition source_loop := cylinder_endpoint_chain W E a0 a4 a0 upper_source lower_source.
Local Definition target_loop := cylinder_endpoint_chain W E b0 b4 b0 upper_target lower_target.
Local Definition collapsed := move variance side W E a0 b0 a0 b0 source_loop target_loop z.
Local Definition lower_group := move variance side W E a0 b0 a4 b4 lower_source lower_target z.
Local Definition upper_group := move variance side W E a4 b4 a0 b0 upper_source upper_target.
Local Definition upper_readout := four_endpoint_transports variance side W E a4 a5 a6 a7 a0 b4 b5 b6 b7 b0
  l5 r5 l6 r6 l7 r7 l8 r8 lower_stack.
Local Definition lower_readout := four_endpoint_transports variance side W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  l1 r1 l2 r2 l3 r3 l4 r4 z.
Local Definition inner_readout := lift_transport_arrow_equation variance side W E a4 b4 a0 b0 upper_source upper_target
  lower_stack lower_group lower_readout.
Local Definition pair_readout := pair_transport variance side W E a0 b0 a4 b4 a0 b0
  lower_source lower_target upper_source upper_target z.
Local Definition equalities_of_paths sp tp :=
  directed_endpoint_transport_congruence variance side W E a0 b0 a0 b0
    source_loop target_loop (reflT (mapT W E) a0) (reflT (mapT W E) b0) z z
    sp tp (reflT (arrv variance side W E a0 b0) z).
Local Definition chain := directed_arrow_equality_chain variance side W E a0 b0.
Definition chi_triangle_eight_transport_return sp tp :=
  chain eight_moves (upper_group lower_stack) z upper_readout
    (chain (upper_group lower_stack) (upper_group lower_group) z inner_readout
      (chain (upper_group lower_group) collapsed z pair_readout
        (chain collapsed (identity_transport variance side W E a0 b0 z) z (equalities_of_paths sp tp)
          (identity_transport_computation variance side W E a0 b0 z)))).

Theorem chi_triangle_eight_transport_return_typed Sigma Gamma sp tp :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma eight_moves (arrv variance side W E a0 b0)) ->
  derivable Sigma (j_tm Gamma sp (eqq W E a0 a0 source_loop (reflT (mapT W E) a0))) ->
  derivable Sigma (j_tm Gamma tp (eqq W E b0 b0 target_loop (reflT (mapT W E) b0))) ->
  derivable Sigma (j_tm Gamma (chi_triangle_eight_transport_return sp tp) (eqT (arrv variance side W E a0 b0) eight_moves z)).
Proof.
  intros registry W_type E_type expanded source_cancel target_cancel.
  destruct (four_grouping_typed variance side W E a4 a5 a6 a7 a0 b4 b5 b6 b7 b0 l5 r5 l6 r6 l7 r7 l8 r8
    lower_stack Sigma Gamma W_type E_type expanded) as (upper_read & lower_typed).
  destruct (four_grouping_typed variance side W E a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l1 r1 l2 r2 l3 r3 l4 r4
    z Sigma Gamma W_type E_type lower_typed) as (lower_read & z_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E a0 b0
    _ _ _ registry upper_read) as (_ & upper_grouped).
  destruct (move_inputs Sigma Gamma variance side W E a4 b4 a0 b0 upper_source upper_target lower_stack upper_grouped)
    as (a4_type & b4_type & a0_type & b0_type & upper_source_type & upper_target_type & _).
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E a4 b4 a0 b0 upper_source upper_target
    lower_stack lower_group lower_readout registry W_type E_type a4_type b4_type a0_type b0_type
    upper_source_type upper_target_type lower_read) as inner_read.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E a0 b0
    _ _ _ registry inner_read) as (_ & grouped).
  pose proof (pair_transport_typed Sigma Gamma variance side W E a0 b0 a4 b4 a0 b0
    lower_source lower_target upper_source upper_target z registry W_type E_type grouped) as pair_read.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E a0 b0
    _ _ _ registry pair_read) as (_ & collapsed_type).
  destruct (move_inputs Sigma Gamma variance side W E a0 b0 a0 b0 source_loop target_loop z collapsed_type)
    as (_ & _ & _ & _ & source_type & target_type & _).
  pose proof (unary_map_refl_typed Sigma Gamma W E a0 W_type E_type a0_type) as a0_refl.
  pose proof (unary_map_refl_typed Sigma Gamma W E b0 W_type E_type b0_type) as b0_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E a0 b0 z registry z_type) as z_refl.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E a0 b0 a0 b0
    source_loop target_loop _ _ z z sp tp _ W_type E_type a0_type b0_type a0_type b0_type
    source_type target_type a0_refl b0_refl z_type z_type source_cancel target_cancel z_refl) as reflexive_paths.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E a0 b0
    _ _ _ registry reflexive_paths) as (_ & identity_type).
  pose proof (identity_transport_computation_typed Sigma Gamma variance side W E a0 b0 z registry
    W_type E_type a0_type b0_type z_type) as identity_read.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E a0 b0 _ _ _ _ _ registry
    W_type E_type a0_type b0_type collapsed_type identity_type z_type reflexive_paths identity_read) as collapsed_read.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E a0 b0 _ _ _ _ _ registry
    W_type E_type a0_type b0_type grouped collapsed_type z_type pair_read collapsed_read) as grouped_read.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E a0 b0 _ _ _ _ _ registry
    W_type E_type a0_type b0_type upper_grouped grouped z_type inner_read grouped_read) as staged_read.
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W E a0 b0 _ _ _ _ _ registry
    W_type E_type a0_type b0_type expanded upper_grouped z_type upper_read staged_read).
Qed.
End Return.

Section ReverseMove.
Context (variance : sign) (side : side) (W E a b A B l r l' r' z w comparison source_cancel target_cancel : tm).
Local Definition preimage := move variance side W E A B a b l' r' z.
Local Definition image q := move variance side W E a b A B l r q.
Local Definition source_return := cylinder_endpoint_chain W E A a A l l'.
Local Definition target_return := cylinder_endpoint_chain W E B b B r r'.
Local Definition reducing := move variance side W E A B A B source_return target_return z.
Local Definition unchanged := identity_transport variance side W E A B z.
Local Definition reverse_chain := directed_arrow_equality_chain variance side W E A B.
Local Definition replace_return :=
  directed_endpoint_transport_congruence variance side W E A B A B source_return target_return
    (reflT (mapT W E) A) (reflT (mapT W E) B) z z source_cancel target_cancel (reflT (arrv variance side W E A B) z).
Local Definition roundtrip :=
  reverse_chain (image preimage) reducing z (pair_transport variance side W E A B a b A B l' r' l r z)
    (reverse_chain reducing unchanged z replace_return (identity_transport_computation variance side W E A B z)).
Definition reverse_transport_readout :=
  LaxCommaProjectionTransport.chain variance side W E A B (image preimage) (image w) z
    (lift_transport_arrow_equation variance side W E a b A B l r preimage w comparison) roundtrip.

Theorem reverse_transport_readout_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma l' (eqm W E a A)) -> derivable Sigma (j_tm Gamma r' (eqm W E b B)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma comparison (eqT (arrv variance side W E a b) preimage w)) ->
  derivable Sigma (j_tm Gamma source_cancel (eqq W E A A source_return (reflT (mapT W E) A))) ->
  derivable Sigma (j_tm Gamma target_cancel (eqq W E B B target_return (reflT (mapT W E) B))) ->
  derivable Sigma (j_tm Gamma reverse_transport_readout (eqT (arrv variance side W E A B) (image w) z)).
Proof.
  intros registry W_type E_type a_type b_type A_type B_type l_type r_type l'_type r'_type z_type read source_eq target_eq.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E a b A B l r preimage w comparison
    registry W_type E_type a_type b_type A_type B_type l_type r_type read) as image_comparison.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E A B
    _ _ _ registry image_comparison) as (roundtrip_type & image_type).
  pose proof (pair_transport_typed Sigma Gamma variance side W E A B a b A B l' r' l r z
    registry W_type E_type roundtrip_type) as joined.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E A B
    _ _ _ registry joined) as (_ & reducing_type).
  destruct (move_inputs Sigma Gamma variance side W E A B A B source_return target_return z reducing_type)
    as (_ & _ & _ & _ & source_type & target_type & _).
  pose proof (unary_map_refl_typed Sigma Gamma W E A W_type E_type A_type) as A_refl.
  pose proof (unary_map_refl_typed Sigma Gamma W E B W_type E_type B_type) as B_refl.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E A B z registry z_type) as z_refl.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E A B A B source_return target_return
    _ _ z z source_cancel target_cancel _ W_type E_type A_type B_type A_type B_type source_type target_type A_refl B_refl
    z_type z_type source_eq target_eq z_refl) as replaced.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E A B
    _ _ _ registry replaced) as (_ & unchanged_type).
  pose proof (identity_transport_computation_typed Sigma Gamma variance side W E A B z registry W_type E_type A_type B_type z_type)
    as identity_read.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E A B _ _ _ _ _ registry W_type E_type
    A_type B_type reducing_type unchanged_type z_type replaced identity_read) as reduced_read.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E A B _ _ _ _ _ registry W_type E_type
    A_type B_type roundtrip_type reducing_type z_type joined reduced_read) as complete.
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W E A B _ _ _ _ _
    W_type E_type A_type B_type roundtrip_type image_type z_type image_comparison complete).
Qed.
End ReverseMove.
