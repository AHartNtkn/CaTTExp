(* A two-sided inverse of constant-result application lifts paths with their prescribed action. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConstantResultCongruenceComposition
  ConstantResultCongruenceDifference ConstantResultCongruenceTransport ContractionReflexivityTyping
  EqualityCongruenceTyping EqualityPointElimination ConeSubstitution SignatureContextSubstitution SubstitutionJudgment Presupposition EqualityDifferenceReadback EqualityNormalizationNaturality EqualityPathTransport EqualityTargetTransportLaws
  EqualityTransportPrefixCancellation ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Comparison.
Context (Sigma : list opaque) (Gamma : list ty) (g : nat) (T : ty) (u v : tm).
Context (checked : definitions_ok Sigma) (T_type : derivable Sigma (j_ty Gamma T)).

Local Definition compared x y := exists r,
  derivable Sigma (j_tm Gamma r (eqT (cell Eq g T u v) x y)).

Local Lemma compared_join x y z p q :
  derivable Sigma (j_tm Gamma x (cell Eq g T u v)) ->
  derivable Sigma (j_tm Gamma y (cell Eq g T u v)) ->
  derivable Sigma (j_tm Gamma z (cell Eq g T u v)) ->
  derivable Sigma (j_tm Gamma p (eqT (cell Eq g T u v) x y)) ->
  derivable Sigma (j_tm Gamma q (eqT (cell Eq g T u v) y z)) ->
  compared x z.
Proof.
  intros Hx Hy Hz Hp Hq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Hx)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g (cell Eq g T u v))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_equality_type _ _ _ _ _ _ x y span_type) as xy.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ y z span_type) as yz.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ x z span_type) as xz.
  unfold compared. rewrite xy in Hp. rewrite yz in Hq. rewrite xz.
  eexists. exact (equality_path_rebase_typed _ _ true _ _ _ _ _ _ _
    checked span_type span_gap Hx Hy Hz Hp Hq).
Qed.

Local Lemma compared_reverse x y p :
  derivable Sigma (j_tm Gamma x (cell Eq g T u v)) ->
  derivable Sigma (j_tm Gamma y (cell Eq g T u v)) ->
  derivable Sigma (j_tm Gamma p (eqT (cell Eq g T u v) x y)) ->
  compared y x.
Proof.
  intros Hx Hy Hp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Hy)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g (cell Eq g T u v))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type Hy) as id_type.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ x y span_type) as xy.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ y y span_type) as yy.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ y x span_type) as yx.
  unfold compared. rewrite xy in Hp. rewrite yy in id_type. rewrite yx.
  eexists. exact (equality_path_rebase_typed _ _ false _ _ _ _ _ _ _
    checked span_type span_gap Hy Hy Hx id_type Hp).
Qed.
End Comparison.

Section Lift.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G unit counit s t c : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition fx x := F[! [x]].
Local Definition gy y := G[! [y]].
Local Definition FG := compose_open_terms F G.
Local Definition GF := compose_open_terms G F.
Local Definition eta x := unit[! [x]].
Local Definition eps y := counit[! [y]].
Local Definition apF x y p := square_result_congruence g A B F x y p.
Local Definition apG x y p := square_result_congruence g B A G x y p.
Local Definition step T x y z p q := target_transport g T x y z p q.
Local Definition unit_inv x := equality_path_rebase false g A x x (gy (fx x)) (reflT A x) (eta x).
Local Definition alpha x := apF x (gy (fx x)) (unit_inv x).
Local Definition loop x := step B (fx x) (fx (gy (fx x))) (fx x) (alpha x) (eps (fx x)).
Local Definition final_c := step B (fx s) (fx t) (fx t) c (loop t).
Local Definition input_c := fixed_endpoint_transport false true g B (fx s) (fx s) (fx t) (loop s) final_c.
Local Definition moved := apG (fx s) (fx t) input_c.
Local Definition mapped_move := apF (gy (fx s)) (gy (fx t)) moved.
Local Definition moved_prefix := step A s (gy (fx s)) (gy (fx t)) (unit_inv s) moved.
Definition constant_result_coherent_lift :=
  equality_path_rebase false g A s (gy (fx t)) t moved_prefix (unit_inv t).

Theorem constant_result_coherent_lift_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) G (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) unit (eqT (wk_ty 1 A) GF (var 0))) ->
  derivable Sigma (j_tm (B :: Gamma) counit (eqT (wk_ty 1 B) FG (var 0))) ->
  derivable Sigma (j_tm Gamma s A) ->
  derivable Sigma (j_tm Gamma t A) ->
  derivable Sigma (j_tm Gamma c (cell Eq g B (fx s) (fx t))) ->
  derivable Sigma (j_tm Gamma constant_result_coherent_lift (cell Eq g A s t)) /\
  exists agreement, derivable Sigma (j_tm Gamma agreement
    (eqT (cell Eq g B (fx s) (fx t)) (apF s t constant_result_coherent_lift) c)).
Proof.
  intros checked A_type B_type F_type G_type eta_type eps_type s_type t_type c_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_gap : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (A_shape : forall x y, eqT A x y = cell Eq g A x y)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g A0 a a' _ _ A_type)).
  assert (B_shape : forall x y, eqT B x y = cell Eq g B x y)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g B0 b b' _ _ B_type)).
  assert (fx_typed : forall x, derivable Sigma (j_tm Gamma x A) ->
    derivable Sigma (j_tm Gamma (fx x) B)).
  { intros. eapply constant_body_instance; eassumption. }
  assert (gy_typed : forall y, derivable Sigma (j_tm Gamma y B) ->
    derivable Sigma (j_tm Gamma (gy y) A)).
  { intros. eapply constant_body_instance; eassumption. }
  assert (apF_typed : forall x y p, derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
    derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (apF x y p) (cell Eq g B (fx x) (fx y)))).
  { intros. rewrite <- B_shape. apply constant_result_congruence_typed; try assumption.
    exact (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z B_type). }
  assert (apG_typed : forall x y p, derivable Sigma (j_tm Gamma x B) -> derivable Sigma (j_tm Gamma y B) ->
    derivable Sigma (j_tm Gamma p (cell Eq g B x y)) ->
    derivable Sigma (j_tm Gamma (apG x y p) (cell Eq g A (gy x) (gy y)))).
  { intros. rewrite <- A_shape. apply constant_result_congruence_typed; try assumption.
    exact (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z A_type). }
  pose proof (compose_open_terms_typed Sigma Gamma B A B F G checked F_type G_type) as FG_type.
  assert (eta_typed : forall x, derivable Sigma (j_tm Gamma x A) ->
    derivable Sigma (j_tm Gamma (unit_inv x) (cell Eq g A x (gy (fx x))))).
  { intros x x_type.
    assert (args : derivable Sigma (j_args Gamma [x] [A])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context Sigma Gamma x A x_type).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [x] unit _
      checked args eta_type) as eta_x.
    rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening in eta_x.
    unfold GF in eta_x. rewrite compose_open_terms_instance in eta_x.
    change (derivable Sigma (j_tm Gamma (eta x) (eqT A (gy (fx x)) x))) in eta_x.
    rewrite A_shape in eta_x.
    assert (id_x : derivable Sigma (j_tm Gamma (reflT A x) (cell Eq g A x x))).
    { rewrite <- A_shape. exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type x_type). }
    unfold unit_inv. apply equality_path_rebase_typed; try assumption.
    now apply gy_typed, fx_typed. }
  assert (eps_typed : forall y, derivable Sigma (j_tm Gamma y B) ->
    derivable Sigma (j_tm Gamma (eps y) (cell Eq g B (fx (gy y)) y))).
  { intros y y_type.
    assert (args : derivable Sigma (j_args Gamma [y] [B])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context Sigma Gamma y B y_type).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [B] [y] counit _
      checked args eps_type) as eps_y.
    rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening in eps_y.
    unfold FG in eps_y. rewrite compose_open_terms_instance in eps_y.
    change (derivable Sigma (j_tm Gamma (eps y) (eqT B (fx (gy y)) y))) in eps_y.
    now rewrite <- B_shape. }
  pose proof (fx_typed _ s_type) as Fs.
  pose proof (fx_typed _ t_type) as Ft.
  pose proof (gy_typed _ Fs) as GFs.
  pose proof (gy_typed _ Ft) as GFt.
  pose proof (fx_typed _ GFs) as FGFs.
  pose proof (fx_typed _ GFt) as FGFt.
  pose proof (eps_typed _ Fs) as eps_s.
  pose proof (eps_typed _ Ft) as eps_t.
  pose proof (eta_typed _ s_type) as inv_s.
  pose proof (eta_typed _ t_type) as inv_t.
  pose proof (apF_typed _ _ _ s_type GFs inv_s) as alpha_s.
  pose proof (apF_typed _ _ _ t_type GFt inv_t) as alpha_t.
  pose proof (target_transport_typed Sigma Gamma g B (fx s) (fx (gy (fx s))) (fx s)
    (alpha s) (eps (fx s)) checked B_type B_gap Fs FGFs Fs alpha_s eps_s) as loop_s.
  pose proof (target_transport_typed Sigma Gamma g B (fx t) (fx (gy (fx t))) (fx t)
    (alpha t) (eps (fx t)) checked B_type B_gap Ft FGFt Ft alpha_t eps_t) as loop_t.
  pose proof (target_transport_typed Sigma Gamma g B (fx s) (fx t) (fx t)
    c (loop t) checked B_type B_gap Fs Ft Ft c_type loop_t) as final_type.
  pose proof (fixed_endpoint_transport_typed Sigma Gamma false true g B (fx s) (fx s) (fx t)
    (loop s) final_c checked B_type B_gap Fs Fs Ft loop_s final_type) as input_type.
  pose proof (fixed_endpoint_transport_roundtrip_typed false true g B (fx s) (fx t) final_c Sigma Gamma (fx s) (loop s)
    checked B_type B_gap Fs Fs Ft loop_s final_type) as adjust.
  pose proof (apG_typed _ _ _ Fs Ft input_type) as moved_type.
  pose proof (apF_typed _ _ _ GFs GFt moved_type) as mapped_type.
  pose proof (target_transport_typed Sigma Gamma g A s (gy (fx s)) (gy (fx t))
    (unit_inv s) moved checked A_type A_gap s_type GFs GFt inv_s moved_type) as prefix_type.
  split.
  - exact (equality_path_rebase_typed Sigma Gamma false g A s (gy (fx t)) t moved_prefix (unit_inv t)
      checked A_type A_gap s_type GFt t_type prefix_type inv_t).
  - pose proof (constant_result_congruence_composition_typed g B0 A0 B0 b b' a a' b b' F G (fx s)
      Sigma Gamma (fx t) input_c checked B_type A_type B_type Fs Ft input_type G_type F_type) as iteration.
    pose proof (equality_normalization_naturality_typed g B0 b b' FG counit (fx s)
      Sigma Gamma (fx t) input_c checked B_type Fs Ft input_type FG_type eps_type) as natural.
    rewrite normalization_naturality_type_expansion in natural.
    unfold FG in natural. rewrite !compose_open_terms_instance in natural.

    set (FG_action := square_result_congruence g B B FG (fx s) (fx t) input_c).
    set (j_tail := step B (fx (gy (fx s))) (fx (gy (fx t))) (fx t) mapped_move (eps (fx t))).
    set (comp_tail := step B (fx (gy (fx s))) (fx (gy (fx t))) (fx t) FG_action (eps (fx t))).
    set (eps_head := step B (fx (gy (fx s))) (fx s) (fx t) (eps (fx s)) input_c).

    assert (iter_shape : eqT B (fx (gy (fx s))) (fx (gy (fx t))) =
        cell Eq g B (fx (gy (fx s))) (fx (gy (fx t)))) by apply B_shape.
    change (derivable Sigma (j_tm Gamma
      (constant_result_congruence_composition g B0 A0 B0 b b' a a' b b' F G (fx s) (fx t) input_c)
      (eqT (eqT B (fx (gy (fx s))) (fx (gy (fx t)))) FG_action mapped_move))) in iteration.
    rewrite iter_shape in iteration.
    pose proof (constant_result_congruence_typed Sigma Gamma g B B FG (fx s) (fx t) input_c
      checked B_type B_type B_gap (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z B_type)
      FG_type Fs Ft input_type) as FG_action_type.
    unfold FG in FG_action_type. rewrite !compose_open_terms_instance in FG_action_type.
    change (derivable Sigma (j_tm Gamma FG_action
      (eqT B (fx (gy (fx s))) (fx (gy (fx t)))))) in FG_action_type.
    rewrite iter_shape in FG_action_type.
    pose proof (target_transport_path_change_typed g B (fx (gy (fx s))) (fx (gy (fx t))) (fx t) (eps (fx t))
      Sigma Gamma FG_action mapped_move _ checked B_type B_gap FGFs FGFt Ft eps_t FG_action_type mapped_type iteration) as align.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _
      checked B_type B_gap FGFs FGFt Ft FG_action_type eps_t) as comp_tail_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _
      checked B_type B_gap FGFs FGFt Ft mapped_type eps_t) as j_tail_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _
      checked B_type B_gap FGFs Fs Ft eps_s input_type) as eps_head_type.
    destruct (compared_reverse _ _ g B (fx (gy (fx s))) (fx t) checked
      comp_tail j_tail _ comp_tail_type j_tail_type align) as [unmap unmap_type].
    destruct (compared_join _ _ g B (fx (gy (fx s))) (fx t) checked
      j_tail comp_tail eps_head unmap _ j_tail_type comp_tail_type eps_head_type unmap_type natural)
      as [square square_type].
    pose proof (target_transport_witness_change_typed g B (fx s) (fx (gy (fx s))) (fx t) (alpha s)
      Sigma Gamma j_tail eps_head square checked B_type B_gap Fs FGFs Ft alpha_s j_tail_type eps_head_type square_type)
      as prefixed.

    set (ap_prefix := step B (fx s) (fx (gy (fx s))) (fx (gy (fx t))) (alpha s) mapped_move).
    set (c_prefix := step B (fx s) (fx t) (fx (gy (fx t))) c (alpha t)).
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs FGFs FGFt alpha_s mapped_type) as ap_prefix_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs Ft FGFt c_type alpha_t) as c_prefix_type.
    pose proof (target_transport_associativity_typed g B (fx (gy (fx s))) (fx (gy (fx t))) (fx t)
      mapped_move (eps (fx t)) Sigma Gamma (fx s) (alpha s)
      checked B_type B_gap Fs FGFs FGFt Ft alpha_s mapped_type eps_t) as assoc_ap.
    pose proof (target_transport_associativity_typed g B (fx (gy (fx s))) (fx s) (fx t)
      (eps (fx s)) input_c Sigma Gamma (fx s) (alpha s)
      checked B_type B_gap Fs FGFs Fs Ft alpha_s eps_s input_type) as assoc_eps.
    pose proof (target_transport_associativity_typed g B (fx t) (fx (gy (fx t))) (fx t)
      (alpha t) (eps (fx t)) Sigma Gamma (fx s) c
      checked B_type B_gap Fs Ft FGFt Ft c_type alpha_t eps_t) as assoc_c.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs FGFs Ft alpha_s j_tail_type)
      as ap_prefixed_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs FGFs Ft alpha_s eps_head_type)
      as eps_prefixed_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs FGFt Ft ap_prefix_type eps_t)
      as ap_then_eps_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs FGFt Ft c_prefix_type eps_t)
      as c_then_eps_type.
    pose proof (target_transport_typed Sigma Gamma g B _ _ _ _ _ checked B_type B_gap Fs Fs Ft loop_s input_type)
      as adjusted_type.
    destruct (compared_reverse _ _ g B (fx s) (fx t) checked _ _ _
      ap_prefixed_type ap_then_eps_type assoc_ap) as [back back_type].
    destruct (compared_join _ _ g B (fx s) (fx t) checked _ _ _ _ _
      ap_then_eps_type ap_prefixed_type eps_prefixed_type back_type prefixed) as [first first_type].
    destruct (compared_join _ _ g B (fx s) (fx t) checked _ _ _ _ _
      ap_then_eps_type eps_prefixed_type adjusted_type first_type assoc_eps) as [second second_type].
    destruct (compared_join _ _ g B (fx s) (fx t) checked _ _ _ _ _
      ap_then_eps_type adjusted_type final_type second_type adjust) as [third third_type].
    destruct (compared_join _ _ g B (fx s) (fx t) checked _ _ _ _ _
      ap_then_eps_type final_type c_then_eps_type third_type assoc_c) as [last last_type].
    pose proof (target_transport_cancel_prefix_typed g B (fx s) (fx (gy (fx t))) (fx t)
      (eps (fx t)) ap_prefix c_prefix last Sigma Gamma checked B_type B_gap Fs FGFt Ft eps_t
      ap_prefix_type c_prefix_type last_type) as prefix_agrees.
    pose proof (constant_result_congruence_transport_typed g A0 B0 a a' b b' F s (gy (fx s)) (gy (fx t))
      (unit_inv s) moved Sigma Gamma checked A_type B_type F_type s_type GFs GFt inv_s moved_type) as comp_action.
    pose proof (apF_typed _ _ _ s_type GFt prefix_type) as ap_moved_prefix_type.
    destruct (compared_reverse _ _ g B (fx s) (fx (gy (fx t))) checked _ _ _
      ap_prefix_type ap_moved_prefix_type comp_action) as [comp_back comp_back_type].
    destruct (compared_join _ _ g B (fx s) (fx (gy (fx t))) checked _ _ _ _ _
      ap_moved_prefix_type ap_prefix_type c_prefix_type comp_back_type prefix_agrees) as [agrees agrees_type].
    pose proof (constant_result_congruence_difference_typed g A0 B0 a a' b b' F s (gy (fx t))
      moved_prefix Sigma Gamma t (unit_inv t) checked A_type B_type F_type s_type t_type GFt prefix_type inv_t)
      as diff_action.
    pose proof (fixed_endpoint_transport_congruence_typed true false g B (fx (gy (fx t))) (fx t) (fx s)
      (alpha t) Sigma Gamma (apF s (gy (fx t)) moved_prefix) c_prefix agrees
      checked B_type B_gap FGFt Ft Fs alpha_t ap_moved_prefix_type c_prefix_type agrees_type) as diff_change.
    pose proof (equality_path_rebase_typed Sigma Gamma false g B _ _ _ _ _
      checked B_type B_gap Fs FGFt Ft ap_moved_prefix_type alpha_t) as diff_map_type.
    pose proof (equality_path_rebase_typed Sigma Gamma false g B _ _ _ _ _
      checked B_type B_gap Fs FGFt Ft c_prefix_type alpha_t) as diff_c_type.
    pose proof (equality_difference_readback_typed Sigma Gamma g B _ _ _ _ _
      checked B_type B_gap Fs Ft FGFt c_prefix_type alpha_t) as diff_c_readback.
    pose proof (target_transport_cancel_prefix_typed g B (fx s) (fx t) (fx (gy (fx t))) (alpha t) _ c _
      Sigma Gamma checked B_type B_gap Fs Ft FGFt alpha_t diff_c_type c_type diff_c_readback) as diff_c_cancel.
    pose proof (equality_path_rebase_typed Sigma Gamma false g A s (gy (fx t)) t moved_prefix (unit_inv t)
      checked A_type A_gap s_type GFt t_type prefix_type inv_t) as lift_type.
    pose proof (apF_typed _ _ _ s_type t_type lift_type) as mapped_lift_type.
    assert (out_shape : eqT B (fx s) (fx t) = cell Eq g B (fx s) (fx t)) by apply B_shape.
    change (derivable Sigma (j_tm Gamma (constant_result_congruence_difference g A0 B0 a a' b b' F s (gy (fx t)) moved_prefix t (unit_inv t))
      (eqT (eqT B (fx s) (fx t)) (apF s t constant_result_coherent_lift)
        (equality_path_rebase false g B (fx s) (fx (gy (fx t))) (fx t) (apF s (gy (fx t)) moved_prefix) (alpha t)))))
      in diff_action.
    rewrite out_shape in diff_action.
    destruct (compared_join _ _ g B (fx s) (fx t) checked _ _ _ _ _
      mapped_lift_type diff_map_type diff_c_type diff_action diff_change) as [almost almost_type].
    exact (compared_join _ _ g B (fx s) (fx t) checked _ _ _ _ _
      mapped_lift_type diff_c_type c_type almost_type diff_c_cancel).
Qed.
End Lift.
