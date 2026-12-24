(* Conjugating the determined action by the comma comparisons gives
   the ordinary map of pullbacks for that change of test. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.GroupoidPullback Core.PullLiftLoops Core.CommaPullbackInverse.
From CaTTExp Require Import Core.SectionActionPullbackCone Core.SectionActionPullbackComparison Core.PullbackTestConeChange Core.PullbackTestChangeMap.
From CaTTExp Require Core.SectionExtensionActionArrow.
Import ListNotations.
Module Action := SectionExtensionActionArrow.
Module Cone := SectionActionPullbackCone.
Module ToPullback := SectionActionPullbackComparison.
Module Inverse := CommaPullbackInverse.
Module Pull := GroupoidPullback.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_action_groupoid_context.
Local Abbreviation C := Action.C.
Local Abbreviation C' := Action.C'.
Local Abbreviation R := Action.R.
Local Abbreviation W := Action.W.
Local Abbreviation V := Action.W'.
Local Abbreviation S0 := Action.S0.
Local Abbreviation u := Action.u.
Local Abbreviation w := Action.w.
Local Abbreviation w' := Action.w'.
Local Abbreviation g := Action.g.
Local Abbreviation h := Action.h.
Local Definition P := pull st R S0 (tm u) W (tm w).
Local Definition Q := pull st R S0 (tm u) V (tm w').
Local Definition source_span := subs [R; S0; tm u; W; tm w; v 11; v 12].
Local Definition target_span := subs [R; S0; tm u; V; tm w'; v 11; v 12].
Local Definition q := mp P C (subst_tm Pull.pullback_to_comma source_span).
Local Definition i := mp C' Q (subst_tm Pull.comma_to_pullback target_span).
Local Definition l := mp P R (p_up st R S0 (tm u) W (tm w)).
Local Definition r := mp P W (p_down st R S0 (tm u) W (tm w)).
Local Definition d := eqn P S0 (tm (cmp l u)) (tm (cmp r w)) (p_cell st R S0 (tm u) W (tm w)).
Local Definition old_left := eqn P R (tm l) (tm (cmp q Action.l))
  (subst_tm Inverse.left_cmp source_span).
Local Definition old_right := eqn P W (tm r) (tm (cmp q Action.r))
  (subst_tm Inverse.right_cmp source_span).
Local Definition cone_change_args :=
  subs [P; C; R; W; V; S0; tm q; tm u; tm w; tm w'; tm g; tm l; tm r; tm Action.l; tm Action.r;
    pf old_left; pf old_right; pf Action.label; Cone.source; pf d].
Local Definition changed_source := pullback_test_changed_cone r g w' d Action.label.
Local Definition changed_right := pullback_test_changed_comparison q Action.r g old_right.
Local Definition compare_args :=
  subs [R; S0; tm u; W; tm w; V; tm w'; tm g; pf Action.label].
Local Definition j := mp P Q (subst_tm pullback_test_change compare_args).
Local Definition k := mp C Q section_action_pullback_lift.
Local Definition fusion_prefix :=
  subs [R; S0; tm u; V; tm w'; P; tm l; tm (cmp r g); pf changed_source;
    C; tm Action.l; tm (cmp Action.r g); section_action_pullback_cone;
    tm q; pf old_left; pf changed_right].

Local Lemma source_span_ok : ok_sub K bare_kernel G source_span Pull.groupoid_span_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Lemma cone_change_args_ok :
  ok_sub K bare_kernel G cone_change_args (Brep.take 20 pullback_test_cone_change_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.
Local Lemma fusion_prefix_ok :
  ok_sub K bare_kernel G fusion_prefix (Brep.take 16 Inverse.fusion_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.

Local Definition old_compatibility := subst_tm (projT1 Inverse.compatible) source_span.
Local Definition compatibility := subst_tm pullback_test_cone_change (sub_extend cone_change_args old_compatibility).
Local Definition fusion_args := sub_extend fusion_prefix compatibility.
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args Inverse.fusion_context.
Proof.
  assert (args : ok_sub K bare_kernel G (sub_extend cone_change_args old_compatibility)
    pullback_test_cone_change_context).
  { apply ok_snoc; [exact cone_change_args_ok|].
    exact (tm_subst K bare_kernel _ _ _ source_span_ok eq_refl _ _ (projT2 Inverse.compatible)). }
  apply ok_snoc; [exact fusion_prefix_ok|].
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ pullback_test_cone_change_ok).
Qed.

Local Definition fused := eqn P Q (tm (cmp q k)) (tm j) (subst_tm PullLiftLoops.PFs fusion_args).
Local Definition reassociated := assoc cell q h i.
Definition section_action_on_pullbacks_type :=
  eqv (hom P Q) (lhs reassociated) (tm j).
Local Definition comparison_context :=
  let H := ob 0 1 in
  ctx_of [star; star; H; H; H; H; eqv H (v 2) (v 3); eqv H (v 3) (v 4); eqv H (v 4) (v 5)].
Local Definition chain :=
  let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in
  pf (path cell (e 2 3 6) [e 3 4 7; e 4 5 8]).
Local Lemma chain_ok :
  ok_tm K bare_kernel comparison_context chain (eqv (ob 0 1) (v 2) (v 5)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Definition action_converted c :=
  eqn C Q (tm (cmp h i)) (tm k) (section_action_pullback_comparison c).
Local Definition attach c := pre_ cell q (action_converted c).
Local Definition link_prefix := subs [P; Q; lhs reassociated; rhs reassociated; lhs fused; rhs fused; pf reassociated].
Local Lemma link_prefix_ok :
  ok_sub K bare_kernel G link_prefix (Brep.take 7 comparison_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.
Local Lemma attach_ok c (dc : ok_tm K bare_kernel G c section_action_pullback_cone_type) :
  good G (attach c).
Proof.
  pose (E := ctx_of [star; star; star; ob 0 1; ob 1 2; ob 1 2;
    eqv (ob 1 2) (v 4) (v 5)]).
  pose (p := pre_ cell (mp (v 0) (v 1) (v 3)) (eqn (v 1) (v 2) (v 4) (v 5) (v 6))).
  assert (typed : good E p).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  assert (args : ok_sub K bare_kernel G
    (subs [P; C; Q; tm q; tm (cmp h i); tm k; pf (action_converted c)]) E).
  { apply ok_snoc; [|exact (section_action_pullback_comparison_ok c dc)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
      (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ typed).
Qed.
Definition section_action_on_pullbacks_from_cone c :=
  pf (path cell reassociated [attach c; fused]).

Theorem section_action_on_pullbacks_from_cone_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_on_pullbacks_from_cone c) section_action_on_pullbacks_type.
Proof.
  intro dc.
  pose (args := sub_extend (sub_extend link_prefix (pf (attach c))) (pf fused)).
  assert (typed : ok_sub K bare_kernel G args comparison_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ Inverse.fusion_rule_ok)].
    apply ok_snoc; [exact link_prefix_ok|exact (attach_ok c dc)]. }
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ chain_ok).
Qed.

Theorem section_action_on_pullbacks_ok :
  { a : Tm K & ok_tm K bare_kernel G a section_action_on_pullbacks_type }.
Proof.
  destruct section_action_pullback_cone_ok as [c dc].
  exists (section_action_on_pullbacks_from_cone c).
  exact (section_action_on_pullbacks_from_cone_ok c dc).
Qed.
Print Assumptions section_action_on_pullbacks_ok.
