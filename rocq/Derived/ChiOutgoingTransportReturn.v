(* Returning a composite in the base along inverse endpoint changes. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality
  NamedTermSubstitution PasteSubstitution
  EqualityTelescopeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations
  Presupposition PullbackLiftTotalArrow PullbackSquarePastingLaws ResultTypeFormation RunSound
  SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiOutgoingReturnPaths ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightConeRebase ChiRightReturnFields
  ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation action := lift_transport_arrow_equation.
Local Abbreviation seq_ := ChiRestrictionEquation.seq_.

Local Definition parameters variance side :=
  let W := v 0 in let X := v 1 in let AP := v 2 in let ap := v 3 in let l := v 4 in let L := v 5 in let H := v 6 in
  let BP := v 7 in let bp := v 8 in let r := v 9 in let R := v 10 in let K := v 11 in
  let c := v 12 in let U := v 13 in let J := v 14 in let pref := v 15 in let new_pref := v 16 in
  inverse_parameters ++
  [mapT W X; mapT W X; eqm W X BP bp; eqm W X bp BP;
   eqq W X bp BP R (reverse_map_equality W X BP bp r);
   mapT W X; eqm W X c c; eqq W X c c U (reflT (mapT W X) c);
   arrv variance side W X ap bp; arrv variance side W X AP BP;
   eqT (arrv variance side W X AP BP) (move variance side W X ap bp AP BP l r pref) new_pref;
   arrv variance side W X bp c;
   source_cancel_type W X AP ap l L;
   eqT (source_cancel_type W X AP ap l L) (v 19) (source_cancel W X AP ap l L H);
   source_cancel_type W X BP bp r R;
   eqT (source_cancel_type W X BP bp r R) (v 21) (source_cancel W X BP bp r R K);
   unit_cancel_type W X c U;
   eqT (unit_cancel_type W X c U) (v 23) (unit_cancel W X c U J);
   eqT (arrv variance side W X ap bp) (move variance side W X AP BP ap bp L R new_pref) pref;
   eqT (eqT (arrv variance side W X ap bp) (move variance side W X AP BP ap bp L R new_pref) pref)
     (v 25) (reverse_transport_readout variance side W X AP BP ap bp L R l r pref new_pref (v 17) (v 19) (v 21))].

Definition outgoing_return_type variance side W X AP ap l' L' BP bp r' R' c unit pref new_pref pref_forward k
    first_cancel second_cancel unit_cancel pref_back :=
  let fwd_k := move variance side W X bp c BP c r' unit k in
  let back_k := move variance side W X BP c bp c R' unit fwd_k in
  let return_k := reverse_transport_readout variance side W X BP c bp c R' unit r' unit k fwd_k
    (reflT (arrv variance side W X BP c) fwd_k)
    second_cancel unit_cancel in
  let before := seq_ variance side W X ap bp c pref k in
  let after := seq_ variance side W X AP BP c new_pref fwd_k in
  let after_return := seq_ variance side W X ap bp c pref back_k in
  let moved_before := move variance side W X ap c AP c l' unit before in
  let returned_before := move variance side W X AP c ap c L' unit moved_before in
  let forwarded_prefix := move variance side W X ap bp AP BP l' r' pref in
  let returned_prefix := move variance side W X AP BP ap bp L' R' new_pref in
  let forward_composite := seq_ variance side W X AP BP c forwarded_prefix fwd_k in
  let back_composite := seq_ variance side W X ap bp c returned_prefix back_k in
  let f1 := ChiRestrictionEquation.chi_transport_composite variance side W X ap bp c AP BP c l' r' unit pref k in
  let f2 := ChiRestrictionEquation.chi_compose_comparison variance side W X AP BP c forwarded_prefix new_pref fwd_k pref_forward in
  let b1 := ChiRestrictionEquation.chi_transport_composite variance side W X AP BP c ap bp c L' R' unit new_pref fwd_k in
  let b2 := ChiRestrictionEquation.chi_compose_comparison variance side W X ap bp c returned_prefix pref back_k pref_back in
  let b3 := ChiRightConeRebase.change_outgoing variance side W X ap bp c pref back_k k
    return_k in
  let returned := reverse_transport_readout variance side W X AP c ap c L' unit l' unit before moved_before
    (reflT (arrv variance side W X AP c) moved_before)
    first_cancel unit_cancel in
  let gb := move variance side W X AP c ap c L' unit in
  let p1 := action variance side W X AP c ap c L' unit moved_before forward_composite f1 in
  let p2 := action variance side W X AP c ap c L' unit forward_composite after f2 in
  let join := directed_arrow_equality_chain variance side W X ap c in
  let route := join returned_before (gb forward_composite) before p1
    (join (gb forward_composite) (gb after) before p2
      (join (gb after) back_composite before b1 (join back_composite after_return before b2 b3))) in
  eqT (eqT (arrv variance side W X ap c) returned_before before) route returned.


Local Definition template variance side := outgoing_return_type variance side
  (v 26) (v 25) (v 24) (v 23) (v 22) (v 21) (v 19) (v 18) (v 17) (v 16)
  (v 14) (v 13) (v 11) (v 10) (v 9) (v 8) (v 7) (v 5) (v 3) (v 1).

Definition outgoing_return variance side W X AP ap l L H BP bp r R K c U J pref new_pref pref_forward k
    first_cancel first_compare second_cancel second_compare unit_cancel unit_compare pref_back inverse_compare :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [inverse_compare; pref_back; unit_compare; unit_cancel; second_compare; second_cancel; first_compare; first_cancel;
     k; pref_forward; new_pref; pref; J; U; c; K; R; r; bp; BP; H; L; l; ap; AP; X; W].

Local Lemma transport_composite_typed Sigma Gamma variance side W X a b c A B C l r last m k :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma last (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma (ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B C l r last m k)
    (ChiRestrictionEquation.transport_type variance side W X a b c A B C l r last m k)).
Proof.
  intros W_type X_type a_type b_type c_type A_type B_type C_type l_type r_type last_type m_type k_type.
  set (D := tel_ctx (ChiRestrictionEquation.transport_parameters variance side)).
  set (T := ChiRestrictionEquation.transport_type variance side
    (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [k; m; last; r; l; C; B; A; c; b; a; X; W]).
  replace (ChiRestrictionEquation.transport_type variance side W X a b c A B C l r last m k)
    with (T[^ args]) by (destruct variance, side; lazy; reflexivity).
  replace (ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B C l r last m k)
    with (coh D T args) by (destruct variance, side; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D T args 104 104).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - repeat (apply arguments_ext_iff; split; [|try assumption]).
    all: try solve [apply arguments_empty_iff; exact (term_context _ _ _ _ W_type)].
    all: destruct variance, side; assumption.
Qed.

Local Lemma compose_comparison_typed Sigma Gamma variance side W X a b c m m' k path :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma m' (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma path (eqT (arrv variance side W X a b) m m')) ->
  derivable Sigma (j_tm Gamma (ChiRestrictionEquation.chi_compose_comparison variance side W X a b c m m' k path)
    (ChiRestrictionEquation.compose_type variance side W X a b c m m' k)).
Proof.
  intros W_type X_type a_type b_type c_type m_type m'_type k_type path_type.
  set (D := tel_ctx (ChiRestrictionEquation.compose_parameters variance side)).
  set (T := ChiRestrictionEquation.compose_type variance side
    (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [path; k; m'; m; c; b; a; X; W]).
  replace (ChiRestrictionEquation.compose_type variance side W X a b c m m' k)
    with (T[^ args]) by (destruct variance, side; lazy; reflexivity).
  replace (ChiRestrictionEquation.chi_compose_comparison variance side W X a b c m m' k path)
    with (coh D T args) by (destruct variance, side; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D T args 104 104).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - repeat (apply arguments_ext_iff; split; [|try assumption]).
    all: try solve [apply arguments_empty_iff; exact (term_context _ _ _ _ W_type)].
    all: destruct variance, side; assumption.
Qed.

Local Lemma change_outgoing_typed Sigma Gamma variance side W X a b c j k k' path :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma j (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma k' (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma path (eqT (arrv variance side W X b c) k k')) ->
  derivable Sigma (j_tm Gamma (ChiRightConeRebase.change_outgoing variance side W X a b c j k k' path)
    (eqT (arrv variance side W X a c) (seq_ variance side W X a b c j k) (seq_ variance side W X a b c j k'))).
Proof.
  intros W_type X_type a_type b_type c_type j_type k_type k'_type path_type.
  destruct variance, side.
  all: match type of k_type with
    | derivable _ (j_tm _ _ (arrv ?variance ?side _ _ _ _)) =>
      exact (compose_comparison_typed Sigma Gamma (ChiRightConeRebase.opposite variance) side
        W X c b a k k' j path W_type X_type c_type b_type a_type k_type k'_type j_type path_type)
    end.
Qed.

Local Lemma outgoing_return_type_formed Sigma Gamma variance side W X A a l L B b r R c unit pref new_pref
    pref_forward k first_cancel second_cancel unit_cancel pref_back :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma L (eqm W X a A)) ->
  derivable Sigma (j_tm Gamma r (eqm W X B b)) -> derivable Sigma (j_tm Gamma R (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma unit (eqm W X c c)) ->
  derivable Sigma (j_tm Gamma pref (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma new_pref (arrv variance side W X A B)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma pref_forward (moved_prefix_equality variance side W X a b A B l r pref new_pref)) ->
  derivable Sigma (j_tm Gamma pref_back (moved_prefix_equality variance side W X A B a b L R new_pref pref)) ->
  derivable Sigma (j_tm Gamma first_cancel (source_cancel_type W X A a l L)) ->
  derivable Sigma (j_tm Gamma second_cancel (source_cancel_type W X B b r R)) ->
  derivable Sigma (j_tm Gamma unit_cancel (unit_cancel_type W X c unit)) ->
  derivable Sigma (j_ty Gamma (outgoing_return_type variance side W X A a l L B b r R c unit
    pref new_pref pref_forward k first_cancel second_cancel unit_cancel pref_back)).
Proof.
  intros registry W_type X_type A_type a_type B_type b_type c_type l_type L_type r_type R_type unit_type
    pref_type new_pref_type k_type pref_forward_type pref_back_type first_type second_type cancel_unit_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X b c B c r unit k
    W_type X_type b_type c_type B_type c_type r_type unit_type k_type) as forward_k.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X B c b c R unit _
    W_type X_type B_type c_type b_type c_type R_type unit_type forward_k) as backward_k.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X a b A B l r pref
    W_type X_type a_type b_type A_type B_type l_type r_type pref_type) as forward_pref.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X A B a b L R new_pref
    W_type X_type A_type B_type a_type b_type L_type R_type new_pref_type) as backward_pref.
  pose proof (transport_composite_typed Sigma Gamma variance side W X a b c A B c l r unit pref k
    W_type X_type a_type b_type c_type A_type B_type c_type l_type r_type unit_type pref_type k_type) as f1.
  pose proof (compose_comparison_typed Sigma Gamma variance side W X A B c _ new_pref _ pref_forward
    W_type X_type A_type B_type c_type forward_pref new_pref_type forward_k pref_forward_type) as f2.
  pose proof (transport_composite_typed Sigma Gamma variance side W X A B c a b c L R unit new_pref _
    W_type X_type A_type B_type c_type a_type b_type c_type L_type R_type unit_type new_pref_type forward_k) as b1.
  pose proof (compose_comparison_typed Sigma Gamma variance side W X a b c _ pref _ pref_back
    W_type X_type a_type b_type c_type backward_pref pref_type backward_k pref_back_type) as b2.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X B c _ registry forward_k) as forward_k_refl.
  pose proof (reverse_transport_readout_typed variance side W X B c b c R unit r unit k _ _
    second_cancel unit_cancel Sigma Gamma registry W_type X_type B_type c_type b_type c_type R_type unit_type
    r_type unit_type k_type forward_k_refl second_type cancel_unit_type) as return_k.
  pose proof (change_outgoing_typed Sigma Gamma variance side W X a b c pref _ k _
    W_type X_type a_type b_type c_type pref_type backward_k k_type return_k) as b3.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c L unit _ _ _
    registry W_type X_type A_type c_type a_type c_type L_type unit_type f1) as p1.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X A c a c L unit _ _ _
    registry W_type X_type A_type c_type a_type c_type L_type unit_type f2) as p2.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry p1) as (start_type & after_p1_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry p2) as (_ & after_p2_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry b1) as (_ & after_b1_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry b3) as (after_b2_type & end_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c _ _ _ _ _ registry
    W_type X_type a_type c_type after_b1_type after_b2_type end_type b2 b3) as tail1.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c _ _ _ _ _ registry
    W_type X_type a_type c_type after_p2_type after_b1_type end_type b1 tail1) as tail2.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c _ _ _ _ _ registry
    W_type X_type a_type c_type after_p1_type after_p2_type end_type p2 tail2) as tail3.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c _ _ _ _ _ registry
    W_type X_type a_type c_type start_type after_p1_type end_type p1 tail3) as left.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X _ _ _ _ _
    registry f1) as (forward_total & _).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X A c _ registry forward_total) as forward_refl.
  pose proof (reverse_transport_readout_typed variance side W X A c a c L unit l unit _ _ _
    first_cancel unit_cancel Sigma Gamma registry W_type X_type A_type c_type a_type c_type L_type unit_type
    l_type unit_type end_type forward_refl first_type cancel_unit_type) as right.
  unfold outgoing_return_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry left)) left right).
Qed.

Local Lemma template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 165 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  unfold template.
  apply outgoing_return_type_formed; [exact no_definitions|..].
  all: try (match goal with |- derivable _ (j_tm _ (var ?index) _) =>
    apply (variable_derivable [] D index (nth index D star)); [exact formed|reflexivity]
    end).
  all: destruct variance, side.
  all: match goal with |- derivable _ (j_tm _ (var ?index) _) =>
    apply (variable_derivable [] D index (nth index D star)); [exact formed|reflexivity]
    end.
Qed.

Local Lemma outgoing_return_substitution f variance side W X A a l L B b r R c unit
    pref new_pref pref_forward k first_cancel second_cancel unit_cancel pref_back :
  sub_ty f (outgoing_return_type variance side W X A a l L B b r R c unit
    pref new_pref pref_forward k first_cancel second_cancel unit_cancel pref_back) =
  outgoing_return_type variance side (sub f W) (sub f X) (sub f A) (sub f a) (sub f l) (sub f L)
    (sub f B) (sub f b) (sub f r) (sub f R) (sub f c) (sub f unit) (sub f pref) (sub f new_pref)
    (sub f pref_forward) (sub f k) (sub f first_cancel) (sub f second_cancel) (sub f unit_cancel) (sub f pref_back).
Proof.
  unfold outgoing_return_type. cbv zeta.
  rewrite !subst_eqT, !FibrationUnaryWhiskering.whisker_type_substitution, !arrow_chain_substitution.
  unfold ChiRightConeRebase.change_outgoing.
  rewrite !equation_transport_substitution, !composite_transport_substitution, !compose_comparison_substitution.
  rewrite !ChiRightReturnFields.inverse_readout_substitution.
  rewrite !move_arrow_substitution, !ChiRightConeRebase.prefix_compose_substitution.
  rewrite !move_arrow_substitution, !subst_reflT, !FibrationUnaryWhiskering.whisker_type_substitution.
  rewrite ?move_arrow_substitution, ?ChiRightConeRebase.prefix_compose_substitution.
  reflexivity.
Qed.

Theorem outgoing_return_typed Sigma Gamma variance side W X AP ap l L H BP bp r R K c U J pref new_pref pref_forward k
    first_cancel first_compare second_cancel second_compare unit_cancel unit_compare pref_back inverse_compare :
  derivable Sigma (j_args Gamma [inverse_compare; pref_back; unit_compare; unit_cancel; second_compare; second_cancel;
    first_compare; first_cancel; k; pref_forward; new_pref; pref; J; U; c; K; R; r; bp; BP; H; L; l; ap; AP; X; W]
    (tel_ctx (parameters variance side))) ->
  derivable Sigma (j_tm Gamma (outgoing_return variance side W X AP ap l L H BP bp r R K c U J pref new_pref pref_forward k
    first_cancel first_compare second_cancel second_compare unit_cancel unit_compare pref_back inverse_compare)
    (outgoing_return_type variance side W X AP ap l L BP bp r R c U pref new_pref pref_forward k
      first_cancel second_cancel unit_cancel pref_back)).
Proof.
  intro typed_args.
  set (args := [inverse_compare; pref_back; unit_compare; unit_cancel; second_compare; second_cancel;
    first_compare; first_cancel; k; pref_forward; new_pref; pref; J; U; c; K; R; r; bp; BP; H; L; l; ap; AP; X; W]).
  assert (instance : (template variance side)[^ args] =
    outgoing_return_type variance side W X AP ap l L BP bp r R c U pref new_pref pref_forward k
      first_cancel second_cancel unit_cancel pref_back).
  { unfold template. rewrite outgoing_return_substitution. reflexivity. }
  rewrite <- instance.
  unfold outgoing_return.
  assert (formed : derivable Sigma (j_ty (tel_ctx (parameters variance side)) (template variance side))).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. exact (template_formed variance side). }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 184). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|exact typed_args].
Qed.

Theorem outgoing_return_from_entries Sigma Gamma variance side W X A a l L H B b r R K c U J
    pref new_pref pref_forward k first_cancel first_compare second_cancel second_compare unit_cancel unit_compare
    pref_back inverse_compare :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma L (eqm W X a A)) ->
  derivable Sigma (j_tm Gamma r (eqm W X B b)) -> derivable Sigma (j_tm Gamma R (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma H (eqq W X a A L (reverse_map_equality W X A a l))) ->
  derivable Sigma (j_tm Gamma K (eqq W X b B R (reverse_map_equality W X B b r))) ->
  derivable Sigma (j_tm Gamma U (eqm W X c c)) ->
  derivable Sigma (j_tm Gamma J (eqq W X c c U (reflT (mapT W X) c))) ->
  derivable Sigma (j_tm Gamma pref (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma new_pref (arrv variance side W X A B)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X b c)) ->
  derivable Sigma (j_tm Gamma pref_forward (moved_prefix_equality variance side W X a b A B l r pref new_pref)) ->
  derivable Sigma (j_tm Gamma pref_back (moved_prefix_equality variance side W X A B a b L R new_pref pref)) ->
  derivable Sigma (j_tm Gamma first_cancel (source_cancel_type W X A a l L)) ->
  derivable Sigma (j_tm Gamma first_compare (eqT (source_cancel_type W X A a l L)
    first_cancel (source_cancel W X A a l L H))) ->
  derivable Sigma (j_tm Gamma second_cancel (source_cancel_type W X B b r R)) ->
  derivable Sigma (j_tm Gamma second_compare (eqT (source_cancel_type W X B b r R)
    second_cancel (source_cancel W X B b r R K))) ->
  derivable Sigma (j_tm Gamma unit_cancel (unit_cancel_type W X c U)) ->
  derivable Sigma (j_tm Gamma unit_compare (eqT (unit_cancel_type W X c U)
    unit_cancel (ChiOutgoingReturnPaths.unit_cancel W X c U J))) ->
  derivable Sigma (j_tm Gamma inverse_compare
    (eqT (moved_prefix_equality variance side W X A B a b L R new_pref pref) pref_back
      (reverse_transport_readout variance side W X A B a b L R l r pref new_pref pref_forward first_cancel second_cancel))) ->
  derivable Sigma (j_tm Gamma (outgoing_return variance side W X A a l L H B b r R K c U J pref new_pref pref_forward k
    first_cancel first_compare second_cancel second_compare unit_cancel unit_compare pref_back inverse_compare)
    (outgoing_return_type variance side W X A a l L B b r R c U pref new_pref pref_forward k
      first_cancel second_cancel unit_cancel pref_back)).
Proof.
  intros W_type X_type A_type a_type B_type b_type c_type l_type L_type r_type R_type H_type K_type
    U_type J_type pref_type new_pref_type k_type forward_type backward_type
    first_type first_compare_type second_type second_compare_type unit_type unit_compare_type inverse_type.
  apply outgoing_return_typed.
  repeat (apply arguments_ext_iff; split; [|try assumption]).
  all: try solve [apply arguments_empty_iff; exact (term_context _ _ _ _ W_type)].
  all: destruct variance, side; assumption.
Qed.
