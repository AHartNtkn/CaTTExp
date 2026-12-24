(* Restriction along the identity preserves a section and its triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.SectionEvaluationPrecompose.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition X := v 0.
Local Definition M := v 1.
Local Definition R := v 2.
Local Definition e := mp X M (v 3).
Local Definition m := mp M R (v 4).
Local Definition p := mp X R (v 5).
Local Definition d := eqn X R (tm (cmp e m)) (tm p) (v 6).
Local Definition restricted :=
  SectionEvaluationPrecompose.pre_triangle (id_ X) m e d (turn cell (one_l cell p)).
Definition section_precomposition_identity_context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty d].
Definition section_precomposition_identity_type :=
  eqv (eq_ty restricted) (pf restricted) (pf (thn cell (post_ cell (one_l cell e) m) d)).
Definition section_precomposition_identity :=
  coh_ cell section_precomposition_identity_context section_precomposition_identity_type (ids 7).
Theorem section_precomposition_identity_ok :
  ok_tm K bare_kernel section_precomposition_identity_context section_precomposition_identity
    section_precomposition_identity_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_precomposition_identity_ok.
