(* Transport an evaluation along the conjugate pullback maps and
   their comparison with composition. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition P := v 0.
Local Definition P' := v 1.
Local Definition Q := v 2.
Local Definition C := v 3.
Local Definition C' := v 4.
Local Definition D := v 5.
Local Definition M := v 6.
Local Definition p := mp P C (v 7).
Local Definition p' := mp P' C' (v 8).
Local Definition h := mp C D (v 9).
Local Definition h' := mp C' D (v 10).
Local Definition i := mp D Q (v 11).
Local Definition q := mp Q D (v 12).
Local Definition e := mp D M (v 13).
Local Definition f := mp P P' (v 14).
Local Definition change := mp P Q (v 15).
Local Definition change' := mp P' Q (v 16).
Local Definition inverse := eqn D D (tm (cmp i q)) (tm (id_ D)) (v 17).
Local Definition to_change := eqn P Q (tm (cmp (cmp p h) i)) (tm change) (v 18).
Local Definition to_change' := eqn P' Q (tm (cmp (cmp p' h') i)) (tm change') (v 19).
Local Definition compose_change := eqn P Q (tm (cmp f change')) (tm change) (v 20).

Definition section_evaluation_restriction_context : Ctx K :=
  ctx_of [star; star; star; star; star; star; star; ob 0 3; ob 1 4; ob 3 5; ob 4 5;
    ob 5 2; ob 2 5; ob 5 6; ob 0 1; ob 0 2; ob 1 2;
    eq_ty inverse; eq_ty to_change; eq_ty to_change'; eq_ty compose_change].
Local Definition pulled_evaluation := cmp q e.
Local Definition remove_round_trip x :=
  path cell (assoc cell x i pulled_evaluation)
    [pre_ cell x (turn cell (assoc cell i q e)); pre_ cell x (post_ cell inverse e);
      pre_ cell x (one_l cell e)].
Local Definition restriction_path :=
  path cell (turn cell (assoc cell p h e))
    [turn cell (remove_round_trip (cmp p h)); post_ cell to_change pulled_evaluation;
      post_ cell (turn cell compose_change) pulled_evaluation; assoc cell f change' pulled_evaluation;
      pre_ cell f (post_ cell (turn cell to_change') pulled_evaluation);
      pre_ cell f (remove_round_trip (cmp p' h')); pre_ cell f (assoc cell p' h' e)].
Definition section_evaluation_restriction_path := pf restriction_path.
Definition section_evaluation_restriction_type :=
  eqv (hom P M) (tm (cmp p (cmp h e))) (tm (cmp f (cmp p' (cmp h' e)))).
Theorem section_evaluation_restriction_path_ok :
  ok_tm K bare_kernel section_evaluation_restriction_context section_evaluation_restriction_path
    section_evaluation_restriction_type.
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_evaluation_restriction_path_ok.
