(* Converting the arrow comparison of a section action into a
   compatible ordinary pullback cone. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.StructureNames Core.CarrierData Core.GroupoidFibrations Core.SectionExtensionAction.
From CaTTExp Require Core.GroupoidArrowBoundary Core.GroupoidArrowWhiskering
  Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.SectionExtensionActionArrow Core.SectionActionPathNormalization.
From CaTTExp Require Core.SectionExtensionActionTransport.
Import ListNotations.
Module Action := SectionExtensionActionArrow.
Module Boundary := GroupoidArrowBoundary.
Module Whisker := GroupoidArrowWhiskering.Precomposition.
Module Transport := SectionExtensionActionTransport.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation S0 := Action.S0.
Local Abbreviation R := Action.R.
Local Abbreviation W := Action.W.
Local Abbreviation W' := Action.W'.
Local Abbreviation C := Action.C.
Local Abbreviation C' := Action.C'.
Local Abbreviation h := Action.h.
Local Abbreviation l := Action.l.
Local Abbreviation l' := Action.l'.
Local Abbreviation r := Action.r.
Local Abbreviation r' := Action.r'.
Local Abbreviation u := Action.u.
Local Abbreviation w := Action.w.
Local Abbreviation w' := Action.w'.
Local Abbreviation g := Action.g.

Definition section_action_groupoid_context :=
  extend (extend section_extension_action_context (datum_c st S0)) (datum_r st cell S0 11).
Local Abbreviation G := section_action_groupoid_context.
Local Definition left := Transport.left_endpoint u l' h Action.left.
Local Definition right := Transport.right_endpoint w' r r' h g Action.label Action.right.
Local Definition A := Action.a.
Local Definition B := Action.b.
Local Definition A' := tm (cmp l' u).
Local Definition B' := tm (cmp r' w').
Local Definition moved :=
  lwhisker C C' (tm h) S0 A' B' Action.delta'.
Local Definition core := subs [S0; v 11; v 12; C; A; rhs left; rhs right; B;
  pf left; moved; pf right; Action.delta; section_extension_action_arrow].
Local Definition source := subst_tm phi_bar (subs [S0; v 11; v 12; C; A; B; Action.delta]).
Local Definition target := subst_tm phi_bar (subs [S0; v 11; v 12; C'; A'; B'; Action.delta']).
Local Definition whisker_arguments :=
  subs [S0; v 11; v 12; C'; A'; B'; Action.delta'; C; tm h].

Local Definition converted_source := eqn C S0 A B source.
Local Definition converted_target := eqn C' S0 A' B' target.
Local Definition label := pre_ cell r Action.label.
Local Definition reposition := turn cell (assoc cell r g w').
Definition section_action_pullback_cone :=
  pf (path cell converted_source [label; reposition]).
Local Definition fusion_prefix :=
  subs [R; S0; tm u; W'; tm w'; C; tm l; tm (cmp r g); section_action_pullback_cone;
    C'; tm l'; tm r'; target; tm h; pf Action.left; pf Action.right].
Definition section_action_pullback_cone_type :=
  subst_ty (eqv (eq_ty PullLiftLoops.Fc) (pf PullLiftLoops.Fc) (pf PullLiftLoops.Fsol)) fusion_prefix.

Local Lemma core_ok :
  ok_sub K bare_kernel G core Boundary.groupoid_arrow_boundary_context.
Proof.
  apply ok_snoc.
  2: { assert (args : ok_sub K bare_kernel G (ids 11) section_extension_action_context).
       { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
           (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
       pose proof (tm_subst K bare_kernel _ _ _ args eq_refl _ _ section_extension_action_arrow_ok) as typed.
       rewrite (proj1 (subst_ids 11)), (proj1 (proj2 (subst_ids 11))) in typed.
       exact typed. }
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.

Local Lemma whisker_arguments_ok :
  ok_sub K bare_kernel G whisker_arguments Whisker.groupoid_arrow_precomposition_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
    (check_premises_sound K bare_kernel 70)). vm_compute. reflexivity.
Qed.

Local Definition normalized_prefix :=
  subs [C; S0; A; tm (cmp (cmp h l') u); rhs left; rhs right; B;
    rhs label; rhs reposition; tm (cmp (cmp h r') w');
    pf (post_ cell Action.left u); pf (assoc cell h l' u);
    subst_tm phi_bar (subs [S0; v 11; v 12; C; rhs left; rhs right; moved]);
    pf (pre_ cell h converted_target); pf label; pf reposition; pf (post_ cell Action.right w');
    pf (assoc cell h r' w'); source].
Local Lemma normalized_prefix_ok :
  ok_sub K bare_kernel G normalized_prefix (Brep.take 19 section_action_path_normalization_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 75)
    (check_premises_sound K bare_kernel 75)). vm_compute. reflexivity.
Qed.

Theorem section_action_pullback_cone_ok :
  { p : Tm K & ok_tm K bare_kernel G p section_action_pullback_cone_type }.
Proof.
  destruct Boundary.groupoid_arrow_boundary_ok as [boundary d_boundary].
  destruct Whisker.groupoid_arrow_precomposition_ok as [whiskered d_whiskered].
  pose (args := sub_extend (sub_extend normalized_prefix (subst_tm boundary core))
    (subst_tm whiskered whisker_arguments)).
  assert (typed : ok_sub K bare_kernel G args section_action_path_normalization_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ whisker_arguments_ok eq_refl _ _ d_whiskered)].
    apply ok_snoc; [exact normalized_prefix_ok|exact (tm_subst K bare_kernel _ _ _ core_ok eq_refl _ _ d_boundary)]. }
  exists (subst_tm section_action_path_normalization args).
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ section_action_path_normalization_ok).
Qed.
Print Assumptions section_action_pullback_cone_ok.
