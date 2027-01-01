From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* Follow the outgoing equation path while retaining the separate prefix correction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TypedRenaming CoherenceSound ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  EqualityTelescopeFormation LaxCommaProjectionTransport LiftArrowTransformEquations PullbackLiftTotalArrow
  Presupposition ResultTypeFormation RunSound SignatureProjectionTyping SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiOutgoingTransportReturn ChiRestrictionEquation ChiRightConeRebase
  ChiRightIdentityPairBoundary ChiRightPrefixTransportTyping ChiRightNormalizationReadout.
Import ListNotations.

Module PrecomposePairReadout.
(* Factor the initial outgoing path into the directed-pair action and its prefix correction. *)
Local Abbreviation v := var.

Section Initial.
Context (variance : sign) (side : side) (W X a b c x y p p' k lead separate back : tm).
Local Abbreviation S := (arrv variance side W X a c).
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X a c).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X a b c).
Local Abbreviation move_prefix := (ChiRestrictionEquation.chi_compose_comparison variance side W X a b c).
Local Definition moved_pair := compose p k.
Local Definition target := compose p' k.
Local Definition reversed_whole := directed_arrow_equality_reverse variance side W X a c target moved_pair
  (move_prefix p' p k back).
Local Definition reversed_prefix := directed_arrow_equality_reverse variance side W X a b p' p back.
Local Definition actual := cat x y target lead (cat y moved_pair target separate reversed_whole).
Local Definition grouped := cat x moved_pair target (cat x y moved_pair lead separate)
  (move_prefix p p' k reversed_prefix).
Definition precompose_pair_readout_type := eqT (eqT S x target) actual grouped.
End Initial.

Local Definition parameters variance side :=
  let S a b := arrv variance side (v 0) (v 1) (v a) (v b) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   S 2 4;S 2 4;S 2 3;S 2 3;S 3 4;eqT (S 2 4) (v 5) (v 6);
   eqT (S 2 4) (v 6) (ChiRightConeRebase.prefix_compose variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9));
   eqT (S 2 3) (v 8) (v 7)].
Local Definition template variance side := lower_ty 13
  (precompose_pair_readout_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)).
Definition precompose_pair_readout variance side W X a b c x y p p' k lead separate back :=
  coh (tel_ctx (parameters variance side)) (template variance side) [back;separate;lead;k;p';p;y;x;c;b;a;X;W].

Local Lemma precompose_pair_type_formed Sigma Gamma variance side W X a b c x y p p' k lead separate back :
  let S a b := arrv variance side W X a b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma x (S a c)) -> derivable Sigma (j_tm Gamma y (S a c)) ->
  derivable Sigma (j_tm Gamma p (S a b)) -> derivable Sigma (j_tm Gamma p' (S a b)) ->
  derivable Sigma (j_tm Gamma k (S b c)) ->
  derivable Sigma (j_tm Gamma lead (eqT (S a c) x y)) ->
  derivable Sigma (j_tm Gamma separate
    (eqT (S a c) y (ChiRightConeRebase.prefix_compose variance side W X a b c p k))) ->
  derivable Sigma (j_tm Gamma back (eqT (S a b) p' p)) ->
  derivable Sigma (j_ty Gamma (precompose_pair_readout_type variance side W X a b c x y p p' k lead separate back)).
Proof.
  intros S registry W_type X_type a_type b_type c_type x_type y_type p_type p'_type k_type lead_type separate_type back_type.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a b c p' p k back
    W_type X_type a_type b_type c_type p'_type p_type k_type back_type) as forward.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a c
    _ _ _ registry forward) as (target_type & moved_type).
  pose proof (fun d e h d_type e_type j => LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X a c
    d e d h _ W_type X_type a_type c_type d_type e_type d_type j
    (directed_arrow_refl_typed Sigma Gamma variance side W X a c d registry d_type)) as reverse.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c y _ _ _ _
    registry W_type X_type a_type c_type y_type moved_type target_type separate_type (reverse _ _ _ target_type moved_type forward)) as inner.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c x y _ _ _
    registry W_type X_type a_type c_type x_type y_type target_type lead_type inner) as actual_type.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c x y _ _ _
    registry W_type X_type a_type c_type x_type y_type moved_type lead_type separate_type) as grouped_head.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X a b p' p p' _ _
    W_type X_type a_type b_type p'_type p_type p'_type back_type
    (directed_arrow_refl_typed Sigma Gamma variance side W X a b p' registry p'_type)) as prefix_inverse.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X a b c p p' k _
    W_type X_type a_type b_type c_type p_type p'_type k_type prefix_inverse) as grouped_tail.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X a c x _ _ _ _
    registry W_type X_type a_type c_type x_type moved_type target_type grouped_head grouped_tail) as grouped_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry actual_type)) actual_type grouped_type).
Qed.

Local Lemma template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side = precompose_pair_readout_type variance side
    (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  { destruct variance, side; vm_compute; reflexivity. }
  rewrite shape.
  apply precompose_pair_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Theorem precompose_pair_readout_typed Sigma Gamma variance side W X a b c x y p p' k lead separate back :
  let S a b := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma x (S a c)) -> derivable Sigma (j_tm Gamma y (S a c)) ->
  derivable Sigma (j_tm Gamma p (S a b)) -> derivable Sigma (j_tm Gamma p' (S a b)) -> derivable Sigma (j_tm Gamma k (S b c)) ->
  derivable Sigma (j_tm Gamma lead (eqT (S a c) x y)) ->
  derivable Sigma (j_tm Gamma separate
    (eqT (S a c) y (ChiRightConeRebase.prefix_compose variance side W X a b c p k))) ->
  derivable Sigma (j_tm Gamma back (eqT (S a b) p' p)) ->
  derivable Sigma (j_tm Gamma (precompose_pair_readout variance side W X a b c x y p p' k lead separate back)
    (precompose_pair_readout_type variance side W X a b c x y p p' k lead separate back)).
Proof.
  intros S W_type X_type a_type b_type c_type x_type y_type p_type p'_type k_type lead_type separate_type back_type.
  set (args := [back;separate;lead;k;p';p;y;x;c;b;a;X;W]).
  assert (shape : (template variance side)[^args] =
    precompose_pair_readout_type variance side W X a b c x y p p' k lead separate back).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply (coherent_b_sound 100). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End PrecomposePairReadout.

(* Prefer the local comparison definitions when checking the instantiated template. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.

Section Step.
Context (variance : sign) (side : side) (W X a b c A B C l m r old_pref prev_pref new_pref k
  ghost old_actor old_prefix old_path new_prefix : tm).
Local Abbreviation S a b := (arrv variance side W X a b).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X).
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X).
Local Abbreviation prefix_effect := (ChiRestrictionEquation.chi_compose_comparison variance side W X).
Local Abbreviation lift_ := (lift_transport_arrow_equation variance side W X).
Local Definition target := compose a b c prev_pref k.
Local Definition old_pair := compose a b c old_pref k.
Local Definition old_suffix := prefix_effect a b c old_pref prev_pref k old_prefix.
Local Definition old_grouped := cat a c ghost old_pair target old_actor old_suffix.
Local Definition old_checked_type := eqT (eqT (S a c) ghost target) old_path old_grouped.
Local Definition k' := move b c B C m r k.
Local Definition actor x := ChiRestrictionEquation.chi_transport_composite variance side W X a b c A B C l m r x k.
Local Definition p0 := move a b A B l m old_pref.
Local Definition p1 := move a b A B l m prev_pref.
Local Definition moved_pair := compose A B C p0 k'.
Local Definition moved_prev := compose A B C p1 k'.
Local Definition final_pair := compose A B C new_pref k'.
Local Definition source := move a c A C l r ghost.
Local Definition moved_old_pair := move a c A C l r old_pair.
Local Definition moved_target := move a c A C l r target.
Definition accumulated_prefix :=
  cat A B p0 p1 new_pref (lift_ a b A B l m old_pref prev_pref old_prefix) new_prefix.
Definition accumulated_actor :=
  cat A C source moved_old_pair moved_pair (lift_ a c A C l r ghost old_pair old_actor) (actor old_pref).
Local Definition raw_suffix := prefix_effect A B C p1 new_pref k' new_prefix.
Local Definition factored_suffix := prefix_effect A B C p0 new_pref k' accumulated_prefix.
Local Definition raw :=
  cat A C source moved_target final_pair (lift_ a c A C l r ghost target old_path)
    (cat A C moved_target moved_prev final_pair (actor prev_pref) raw_suffix).
Local Definition grouped := cat A C source moved_pair final_pair accumulated_actor factored_suffix.
Definition pair_accumulation_type := eqT (eqT (S A C) source final_pair) raw grouped.
End Step.

Local Definition parameters variance side :=
  let S a b := arrv variance side (v 0) (v 1) (v a) (v b) in
  let compose a b c p k := ChiRightConeRebase.prefix_compose variance side (v 0) (v 1) (v a) (v b) (v c) (v p) (v k) in
  let move a b A B l r x := PullbackLiftTotalArrow.move_lift_leg variance side
    (v 0) (v 1) (v a) (v b) (v A) (v B) (v l) (v r) (v x) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 2);eqm (v 0) (v 1) (v 6) (v 3);eqm (v 0) (v 1) (v 7) (v 4);
   S 2 3;S 2 3;S 5 6;S 3 4;S 2 4;
   eqT (S 2 4) (v 15) (compose 2 3 4 11 14);
   eqT (S 2 3) (v 11) (v 12);
   eqT (S 2 4) (v 15) (compose 2 3 4 12 14);
   eqT (S 5 6) (move 2 3 5 6 8 9 12) (v 13);
   old_checked_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 11) (v 12) (v 14) (v 15) (v 16) (v 17) (v 18)].
Local Definition template variance side := lower_ty 21
  (pair_accumulation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19)).
Definition pair_accumulation variance side W X a b c A B C l m r old_pref prev_pref new_pref k
  ghost old_actor old_prefix old_path new_prefix checked :=
  coh (tel_ctx (parameters variance side)) (template variance side)
    [checked;new_prefix;old_path;old_prefix;old_actor;ghost;k;new_pref;prev_pref;old_pref;r;m;l;C;B;A;c;b;a;X;W].
Local Lemma template_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 105). destruct variance, side; vm_compute; reflexivity. Qed.

Local Lemma accumulation_formed Sigma Gamma variance side W X a b c A B C l m r old_pref prev_pref new_pref k
  ghost old_actor old_prefix old_path new_prefix :
  let S a b := arrv variance side W X a b in
  let compose := ChiRightConeRebase.prefix_compose variance side W X in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma m (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma old_pref (S a b)) -> derivable Sigma (j_tm Gamma prev_pref (S a b)) ->
  derivable Sigma (j_tm Gamma new_pref (S A B)) -> derivable Sigma (j_tm Gamma k (S b c)) ->
  derivable Sigma (j_tm Gamma old_actor (eqT (S a c) ghost (compose a b c old_pref k))) ->
  derivable Sigma (j_tm Gamma old_prefix (eqT (S a b) old_pref prev_pref)) ->
  derivable Sigma (j_tm Gamma old_path (eqT (S a c) ghost (compose a b c prev_pref k))) ->
  derivable Sigma (j_tm Gamma new_prefix (eqT (S A B) (move a b A B l m prev_pref) new_pref)) ->
  derivable Sigma (j_ty Gamma (pair_accumulation_type variance side W X a b c A B C l m r old_pref prev_pref new_pref k
    ghost old_actor old_prefix old_path new_prefix)).
Proof.
  intros S compose move registry W_type X_type a_type b_type c_type A_type B_type C_type l_type m_type r_type
    old_pref_type prev_pref_type new_pref_type k_type old_actor_type old_prefix_type old_path_type new_prefix_type.
  destruct (ChiRightIdentityPairBoundary.advance_pair_typed Sigma Gamma variance side W X a b c A B C l m r
    old_pref k ghost old_actor registry W_type X_type a_type b_type c_type A_type B_type C_type
    l_type m_type r_type old_pref_type k_type old_actor_type) as (moved_old & moved_k & actor_type).
  pose proof (advance_prefix_path_typed Sigma Gamma variance side W X a b A B l m
    old_pref prev_pref new_pref old_prefix new_prefix registry W_type X_type a_type b_type A_type B_type
    l_type m_type old_prefix_type new_prefix_type) as prefix_type.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X A B C _ _ _ _
    W_type X_type A_type B_type C_type moved_old new_pref_type moved_k prefix_type) as ideal_suffix.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X a b c A B C
    l m r prev_pref k W_type X_type a_type b_type c_type A_type B_type C_type l_type m_type r_type prev_pref_type k_type)
    as raw_actor.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X a b A B l m prev_pref
    W_type X_type a_type b_type A_type B_type l_type m_type prev_pref_type) as moved_prev.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X A B C _ _ _ _
    W_type X_type A_type B_type C_type moved_prev new_pref_type moved_k new_prefix_type) as raw_suffix.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry raw_actor) as (moved_prev_pair & moved_separate).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry raw_suffix) as (_ & final_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A C _ _ _ _ _
    registry W_type X_type A_type C_type moved_prev_pair moved_separate final_type raw_actor raw_suffix) as raw_tail.
  pose proof (advance_prefix_path_typed Sigma Gamma variance side W X a c A C l r
    _ _ _ _ _ registry W_type X_type a_type c_type A_type C_type l_type r_type old_path_type raw_tail) as raw_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A C
    _ _ _ registry actor_type) as (source_type & separate_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A C _ _ _ _ _
    registry W_type X_type A_type C_type source_type separate_type final_type actor_type ideal_suffix) as grouped_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry raw_type)) raw_type grouped_type).
Qed.

Local Lemma accumulation_template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  set (D := tel_ctx (parameters variance side)).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 100 [] _ empty). destruct variance, side; vm_compute; reflexivity. }
  assert (shape : template variance side = pair_accumulation_type variance side
    (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
    (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply accumulation_formed.
  1: constructor.
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ formed eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.

Theorem pair_accumulation_typed Sigma Gamma variance side W X a b c A B C l m r old_pref prev_pref new_pref k
  ghost old_actor old_prefix old_path new_prefix checked :
  let S a b := arrv variance side W X a b in
  let compose := ChiRightConeRebase.prefix_compose variance side W X in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma m (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma old_pref (S a b)) -> derivable Sigma (j_tm Gamma prev_pref (S a b)) ->
  derivable Sigma (j_tm Gamma new_pref (S A B)) -> derivable Sigma (j_tm Gamma k (S b c)) ->
  derivable Sigma (j_tm Gamma ghost (S a c)) ->
  derivable Sigma (j_tm Gamma old_actor (eqT (S a c) ghost (compose a b c old_pref k))) ->
  derivable Sigma (j_tm Gamma old_prefix (eqT (S a b) old_pref prev_pref)) ->
  derivable Sigma (j_tm Gamma old_path (eqT (S a c) ghost (compose a b c prev_pref k))) ->
  derivable Sigma (j_tm Gamma new_prefix (eqT (S A B) (move a b A B l m prev_pref) new_pref)) ->
  derivable Sigma (j_tm Gamma checked (old_checked_type variance side W X a b c
    old_pref prev_pref k ghost old_actor old_prefix old_path)) ->
  derivable Sigma (j_tm Gamma (pair_accumulation variance side W X a b c A B C l m r old_pref prev_pref new_pref k
    ghost old_actor old_prefix old_path new_prefix checked)
    (pair_accumulation_type variance side W X a b c A B C l m r old_pref prev_pref new_pref k
    ghost old_actor old_prefix old_path new_prefix)).
Proof.
  intros S compose move W_type X_type a_type b_type c_type A_type B_type C_type l_type m_type r_type
    old_pref_type prev_pref_type new_pref_type k_type ghost_type old_actor_type old_prefix_type old_path_type new_prefix_type old_checked.
  set (args := [checked;new_prefix;old_path;old_prefix;old_actor;ghost;k;new_pref;prev_pref;old_pref;r;m;l;C;B;A;c;b;a;X;W]).
  assert (shape : (template variance side)[^args] = pair_accumulation_type variance side W X a b c A B C l m r
    old_pref prev_pref new_pref k ghost old_actor old_prefix old_path new_prefix).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  pose proof (derivable_registry_extension [] Sigma _ (accumulation_template_formed variance side)) as formed.
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply template_coherent.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold args, parameters.
    destruct variance, side;
      let take H := (apply arguments_ext_iff; split; [|lazymatch goal with |- ?G => exact (H <: G) end]) in
      take old_checked; take new_prefix_type; take old_path_type; take old_prefix_type; take old_actor_type;
      take ghost_type; take k_type; take new_pref_type; take prev_pref_type; take old_pref_type;
      take r_type; take m_type; take l_type; take C_type; take B_type; take A_type; take c_type; take b_type; take a_type;
      take X_type; take W_type; apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma outgoing_accumulation_inputs Sigma Gamma variance side W X a b c old_pref prev_pref k ghost
  old_actor old_prefix old_path checked :
  let S a b := arrv variance side W X a b in
  let compose := ChiRightConeRebase.prefix_compose variance side W X in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma checked
    (old_checked_type variance side W X a b c old_pref prev_pref k ghost old_actor old_prefix old_path)) ->
  derivable Sigma (j_tm Gamma ghost (S a c)) /\ derivable Sigma (j_tm Gamma old_pref (S a b)) /\
  derivable Sigma (j_tm Gamma prev_pref (S a b)) /\ derivable Sigma (j_tm Gamma k (S b c)) /\
  derivable Sigma (j_tm Gamma old_actor (eqT (S a c) ghost (compose a b c old_pref k))) /\
  derivable Sigma (j_tm Gamma old_prefix (eqT (S a b) old_pref prev_pref)) /\
  derivable Sigma (j_tm Gamma old_path (eqT (S a c) ghost (compose a b c prev_pref k))).
Proof.
  intros S compose registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  assert (both : derivable Sigma (j_tm Gamma old_path (eqT (S a c) ghost (compose a b c prev_pref k))) /\
    derivable Sigma (j_tm Gamma
      (old_grouped variance side W X a b c old_pref prev_pref k ghost old_actor old_prefix)
      (eqT (S a c) ghost (compose a b c prev_pref k)))).
  { destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ formed). }
  destruct both as [old_path_type grouped_type].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X a c
    _ _ _ registry old_path_type) as (ghost_type & _).
  split; [exact ghost_type|].
  unfold old_grouped, directed_arrow_equality_chain, LaxCommaProjectionTransport.chain in grouped_type.
  assert (chain_inputs :
    derivable Sigma (j_tm Gamma (old_suffix variance side W X a b c old_pref prev_pref k old_prefix)
      (eqT (S a c) (compose a b c old_pref k) (compose a b c prev_pref k))) /\
    derivable Sigma (j_tm Gamma old_actor (eqT (S a c) ghost (compose a b c old_pref k)))).
  {
    destruct variance, side;
      apply SignatureProjectionTyping.typed_coherence_arguments in grouped_type;
      apply arguments_ext_iff in grouped_type as [grouped_type suffix];
      apply arguments_ext_iff in grouped_type as [_ actor_rev];
      (split; [lazymatch goal with |- ?G => exact (suffix <: G) end|]);
      eapply ChiRightNormalizationReadout.reverse_input_typed;
      lazymatch goal with |- ?G => exact (actor_rev <: G) end.
  }
  destruct chain_inputs as [suffix_type actor_type].
  unfold old_suffix, ChiRestrictionEquation.chi_compose_comparison in suffix_type.
  destruct variance, side;
    apply SignatureProjectionTyping.typed_coherence_arguments in suffix_type;
    apply arguments_ext_iff in suffix_type as [suffix_type prefix_path];
    apply arguments_ext_iff in suffix_type as [suffix_type k_type];
    apply arguments_ext_iff in suffix_type as [suffix_type prev_pref_type];
    apply arguments_ext_iff in suffix_type as [_ old_pref_type];
    (repeat split; [exact old_pref_type | exact prev_pref_type | exact k_type
      | exact actor_type | exact prefix_path | exact old_path_type]).
Qed.

Theorem pair_accumulation_from_paths_typed Sigma Gamma variance side W X a b c A B C l m r old_pref prev_pref new_pref k
  ghost old_actor old_prefix old_path new_prefix checked :
  let S a b := arrv variance side W X a b in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma m (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X C c)) ->
  derivable Sigma (j_tm Gamma new_prefix (eqT (S A B) (move a b A B l m prev_pref) new_pref)) ->
  derivable Sigma (j_tm Gamma checked (old_checked_type variance side W X a b c
    old_pref prev_pref k ghost old_actor old_prefix old_path)) ->
  derivable Sigma (j_tm Gamma (pair_accumulation variance side W X a b c A B C l m r old_pref prev_pref new_pref k
    ghost old_actor old_prefix old_path new_prefix checked)
    (pair_accumulation_type variance side W X a b c A B C l m r old_pref prev_pref new_pref k
    ghost old_actor old_prefix old_path new_prefix)).
Proof.
  intros S move registry W_type X_type a_type b_type c_type A_type B_type C_type l_type m_type r_type
    new_path_type checked_type.
  destruct (outgoing_accumulation_inputs Sigma Gamma variance side W X a b c old_pref prev_pref k ghost
    old_actor old_prefix old_path checked registry checked_type)
    as (ghost_type & old_pref_type & prev_pref_type & k_type & actor_type & prefix_path_type & old_path_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B
    _ _ _ registry new_path_type) as (_ & new_pref_type).
  exact (pair_accumulation_typed Sigma Gamma variance side W X a b c A B C l m r old_pref prev_pref new_pref k
    ghost old_actor old_prefix old_path new_prefix checked W_type X_type a_type b_type c_type A_type B_type C_type
    l_type m_type r_type old_pref_type prev_pref_type new_pref_type k_type ghost_type actor_type prefix_path_type
    old_path_type new_path_type checked_type).
Qed.
