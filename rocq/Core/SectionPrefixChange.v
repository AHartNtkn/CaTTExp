(* Changing the raw triangle of a section prefix changes its evaluation
   by a path together with a comparison over the family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Cells Core.Equations
  Core.Structures Core.PointMorphisms Core.SectionExtensionAction Core.InductionEvery.
Import ListNotations.
Module Action := SectionExtensionAction.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition P := Action.source.
Local Definition Z := Action.target.
Local Definition M := v 3.
Local Definition R := v 1.
Local Definition m := mp M R (v 4).
Local Definition e := mp Z M (v 11).
Local Definition law := eqn Z R (tm (cmp e m)) Action.second (v 12).
Local Definition G := extend (extend section_extension_action_context (hom Z M)) (eq_ty law).
Local Definition raw_type := entry section_extension_action_context 10.
Local Definition args (raw : Tm K) := sub_extend (ids 10) raw.
Local Definition action raw := mp P Z (subst_tm section_extension_action (args raw)).
Local Definition evaluation raw := cmp (action raw) e.
Local Definition ltriangle raw := eqn P R Action.first (tm (cmp (action raw) (mp Z R Action.second)))
  (subst_tm section_extension_action_projection (args raw)).
Local Definition triangle raw := path cell (assoc cell (action raw) e m)
  [pre_ cell (action raw) law; turn cell (ltriangle raw)].
Definition section_prefix_change_context := motive_ctx G raw_type (v 10).

Local Definition evaluation_boundary := hom P M.
Local Definition evaluation_motive := eqv evaluation_boundary (tm (evaluation (v 10))) (tm (evaluation (v 13))).
Local Definition unit := same cell (evaluation (v 10)).
Definition section_prefix_evaluation_change :=
  J cell G raw_type (v 10) evaluation_motive (ids 13) (pf unit) (v 13) (v 14).
Local Definition comparison := eqn P M (tm (evaluation (v 10))) (tm (evaluation (v 13)))
  section_prefix_evaluation_change.

Theorem section_prefix_evaluation_change_ok :
  ok_tm K bare_kernel section_prefix_change_context section_prefix_evaluation_change
    evaluation_motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition pasted a := thn cell (turn cell (post_ cell a m)) (triangle (v 10)).
Local Definition triangle_motive := eqv (eq_ty (triangle (v 13))) (pf (pasted comparison)) (pf (triangle (v 13))).
Local Definition reflexive_comparison := eqn P M (tm (evaluation (v 10))) (tm (evaluation (v 10)))
  (J cell G raw_type (v 10) evaluation_motive (ids 13) (pf unit) (v 10) (refl_ cell raw_type (v 10))).
Local Definition beta := J_comp cell G raw_type (v 10) evaluation_motive (ids 13) (pf unit).
Local Definition beta_trivial :=
  let F := mp (v 0) (v 1) (v 3) in let m := mp (v 1) (v 2) (v 4) in
  let e := eqn (v 0) (v 1) (tm F) (tm F) (v 5) in
  let H := eqn (v 0) (v 2) (tm (cmp F m)) (v 7) (v 8) in
  let paste a := thn cell (turn cell (post_ cell a m)) H in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; eq_ty e;
    eqv (eq_ty e) (pf e) (pf (same cell F)); ob 0 2; eq_ty H]
    (eq_ty H) (pf (paste e)) (pf (paste (same cell F)))
    [P; M; R; tm (evaluation (v 10)); tm m; pf reflexive_comparison; beta;
     rhs (triangle (v 10)); pf (triangle (v 10))].
Local Definition beta_unit :=
  let F := mp (v 0) (v 1) (v 3) in let m := mp (v 1) (v 2) (v 4) in
  let H := eqn (v 0) (v 2) (tm (cmp F m)) (v 5) (v 6) in
  let G := ctx_of [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty H] in
  subst_tm (coh_ cell G (eqv (eq_ty H) (pf (thn cell (turn cell (post_ cell (same cell F) m)) H)) (pf H)) (ids 7))
    (subs [P; M; R; tm (evaluation (v 10)); tm m; rhs (triangle (v 10)); pf (triangle (v 10))]).
Local Definition base := tr2 P R (lhs (triangle (v 10))) (rhs (triangle (v 10)))
  (pf (pasted reflexive_comparison)) (pf (pasted unit)) (pf (triangle (v 10))) beta_trivial beta_unit.

Definition section_prefix_triangle_change :=
  J cell G raw_type (v 10) triangle_motive (ids 13) base (v 13) (v 14).
Theorem section_prefix_triangle_change_ok :
  ok_tm K bare_kernel section_prefix_change_context section_prefix_triangle_change triangle_motive.
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_prefix_evaluation_change_ok.
Print Assumptions section_prefix_triangle_change_ok.
