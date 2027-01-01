From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* Factor the initial outgoing path into the directed-pair action and its prefix correction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  Presupposition EqualityTelescopeFormation ResultTypeFormation TypedRenaming CoherenceSound RunSound TermFormation LaxCommaProjectionTransport SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiOutgoingTransportReturn ChiRestrictionEquation ChiRightConeRebase.
Import ListNotations.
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
