(* The canonical first projection at the identity carrier morphism. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CompleteSubstitution ContractionReflexivityTyping
  CylinderEvaluationPostcomposition Presupposition RunSound SourceSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition part T W t :=
  part_at (Sg Last [field (mapT (v 0) (wk 1 T)) [Some 1]; carrier]) [t; W] 1.
Local Definition center W := [id_ob W; W].
Local Definition carried T W t := carried_ (part T W t) (center W).
Local Definition comparison T W t := drop_ (part T W t) (center W).
Local Definition appearing T W t := thenm W W T (id_ob W) t.
Local Definition canonical T W t :=
  unary_map_span W T (carried T W t) (appearing T W t) t (carried_one (part T W t)) (comparison T W t).

Local Definition pasting_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 2) (v 4);
   eqq (v 0) (v 1) (v 2) (v 4) (v 7) (cylinder_endpoint_chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))].
Local Definition cancellation_type W T a b c h unit d :=
  eqq W T b c unit (unary_map_span W T a b c h d).
Local Definition cancellation W T a b c h unit d agreement :=
  gencoh pasting_parameters (cancellation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; T; a; b; c; h; unit; d; agreement].
Local Definition proof T W t :=
  cancellation W T (carried T W t) (appearing T W t) t
    (carried_one (part T W t)) (unit_l W T t) (comparison T W t) (drop_one (part T W t)).
Local Definition result_type T W t :=
  eqq W T (appearing T W t) t (unit_l W T t) (canonical T W t).

Local Definition frame := [mapT (v 0) (v 1); star; star].
Local Lemma frame_formed : derivable [] (j_ctx frame).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 8 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma template_typed : derivable [] (j_tm frame (proof (v 2) (v 1) (v 0)) (result_type (v 2) (v 1) (v 0))).
Proof. apply (run_at_sound [] 56 75 _ _ frame_formed). vm_compute. reflexivity. Qed.
