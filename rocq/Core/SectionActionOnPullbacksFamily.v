(* The conjugation of the section action preserves the prescribed
   triangle over the fixed family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.PointMorphisms.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops Core.CommaPullbackInverse.
From CaTTExp Require Import Core.SectionActionProjectionJoin Core.SectionActionOnPullbacks Core.SectionActionPullbackComparison Core.SectionActionPullbackCone.
From CaTTExp Require Core.SectionExtensionActionArrow.
Import ListNotations.
Module Action := SectionActionOnPullbacks.
Module Span := SectionExtensionActionArrow.
Module Projection := SectionActionPullbackComparison.
Module Inverse := CommaPullbackInverse.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := SectionActionPullbackCone.section_action_groupoid_context.
Local Abbreviation P := Action.P.
Local Abbreviation Q := Action.Q.
Local Abbreviation R := Span.R.
Local Abbreviation C := Span.C.
Local Abbreviation C' := Span.C'.
Local Definition p := mp Q R (p_up st R Span.S0 (tm Span.u) Span.W' (tm Span.w')).
Local Definition i_left := Projection.beta false.
Local Definition j_left := Projection.beta' false.
Local Definition k_left := lk 5 PullLifts.PS Projection.span
  [P; tm Action.l; tm (cmp Action.r Span.g); pf Action.changed_source] 6 R.

Local Definition generic_solved := sub_extend (ids 16) PullLiftLoops.FKK.
Local Lemma generic_solved_ok :
  ok_sub K bare_kernel Inverse.fusion_context generic_solved (ctx_of PullLifts.Mg).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
    (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity.
Qed.
Local Definition fuse_projection :=
  subst_tm (subst_tm PullLifts.PAt generic_solved) Action.fusion_args.
Local Definition displayed_fuse :=
  path cell (assoc cell Action.q Action.k p)
    [pre_ cell Action.q (turn cell j_left); turn cell Action.old_left; k_left].
Local Lemma fuse_projection_ok :
  ok_tm K bare_kernel G fuse_projection
    (eqv (eq_ty displayed_fuse) (pf (post_ cell Action.fused p)) (pf displayed_fuse)).
Proof.
  exact (tm_subst K bare_kernel _ _ _ Action.fusion_args_ok eq_refl _ _
    (tm_subst K bare_kernel _ _ _ generic_solved_ok eq_refl _ _ (fst PullLifts.pull_fuse_at))).
Qed.

Local Definition projection_prefix :=
  subs [P; C; C'; Q; R; tm Action.q; tm Span.h; tm Action.i; tm Action.k; tm Action.j;
    tm p; tm Action.l; tm Span.l; tm Span.l';
    pf i_left; pf Span.left; pf Action.old_left; pf j_left; pf k_left].
Local Lemma projection_prefix_ok :
  ok_sub K bare_kernel G projection_prefix (Brep.take 19 section_action_projection_join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 80)
    (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
Qed.
Local Definition projection_args c :=
  sub_extend (sub_extend (sub_extend (sub_extend projection_prefix
    (pf (Action.action_converted c))) (pf Action.fused))
    (section_action_pullback_projection false c)) fuse_projection.
Local Lemma projection_args_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_sub K bare_kernel G (projection_args c) section_action_projection_join_context.
Proof.
  intro dc.
  apply ok_snoc; [|exact fuse_projection_ok].
  apply ok_snoc; [|exact (section_action_pullback_projection_ok false c dc)].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Action.fusion_args_ok eq_refl _ _ Inverse.fusion_rule_ok)].
  apply ok_snoc; [exact projection_prefix_ok|exact (section_action_pullback_comparison_ok c dc)].
Qed.

Definition section_action_on_pullbacks_path c :=
  pf (path cell Action.reassociated [Action.attach c; Action.fused]).
Theorem section_action_on_pullbacks_path_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_on_pullbacks_path c) section_action_on_pullbacks_type.
Proof.
  intro dc.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend Action.link_prefix (pf (Action.attach c))) (pf Action.fused))
    Action.comparison_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ Action.fusion_args_ok eq_refl _ _ Inverse.fusion_rule_ok)].
    apply ok_snoc; [exact Action.link_prefix_ok|exact (Action.attach_ok c dc)]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ Action.chain_ok).
Qed.

Local Definition projected c :=
  post_ cell (eqn P Q (lhs Action.reassociated) (tm Action.j) (section_action_on_pullbacks_path c)) p.
Local Definition displayed :=
  path cell (assoc cell (cmp Action.q Span.h) Action.i p)
    [pre_ cell (cmp Action.q Span.h) (turn cell i_left); assoc cell Action.q Span.h Span.l';
      pre_ cell Action.q (turn cell Span.left); turn cell Action.old_left; k_left].
Definition section_action_on_pullbacks_family_type c :=
  eqv (eq_ty (projected c)) (pf (projected c)) (pf displayed).
Definition section_action_on_pullbacks_family c :=
  subst_tm section_action_projection_join (projection_args c).
Theorem section_action_on_pullbacks_family_ok c :
  ok_tm K bare_kernel G c section_action_pullback_cone_type ->
  ok_tm K bare_kernel G (section_action_on_pullbacks_family c) (section_action_on_pullbacks_family_type c).
Proof.
  intro dc.
  exact (tm_subst K bare_kernel _ _ _ (projection_args_ok c dc) eq_refl _ _ section_action_projection_join_ok).
Qed.
Print Assumptions section_action_on_pullbacks_path_ok.
Print Assumptions section_action_on_pullbacks_family_ok.
