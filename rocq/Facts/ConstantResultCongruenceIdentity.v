(* A constant-result application respects an equality witness compared to reflexivity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConstantResultPathChange ContractionReflexivityTyping EqualityActionComputation
  EqualityPathTransport EqualityTelescopeFormation Presupposition ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Identity.
Context (g : nat) (A0 B0 : ty) (a b c d F x q beta : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition B := cell Eq g B0 c d.
Local Definition P := cell Eq g A x x.
Local Definition image := F[! [x]].
Local Definition Q := cell Eq g B image image.
Local Definition id := refl (inverse_hom g A) x.
Local Definition ap := square_result_congruence g A B F x x.
Local Definition path_change := constant_result_path_change g A B x x F q id beta.

Definition constant_result_congruence_identity_type :=
  eqT (cell Eq g B (F[! [x]]) (F[! [x]]))
    (square_result_congruence g A B F x x q) (reflT B (F[! [x]])).

Theorem constant_result_congruence_identity_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm Gamma q P) ->
  derivable Sigma (j_tm Gamma beta (eqT P q id)) ->
  exists result, derivable Sigma (j_tm Gamma result constant_result_congruence_identity_type).
Proof.
  intros checked At Bt xt Ft qt betat.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked qt)) as Pt.
  assert (B_refl : forall t, derivable Sigma (j_tm Gamma t B) -> derivable Sigma (j_tm Gamma (reflT B t) (eqT B t t)))
    by (intros; now apply formed_higher_reflexivity_typed).
  assert (B_refl' : forall t, derivable Sigma (j_tm (P :: Gamma) t (wk_ty 1 B)) ->
    derivable Sigma (j_tm (P :: Gamma) (reflT (wk_ty 1 B) t) (eqT (wk_ty 1 B) t t))).
  { intros t tt. pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) as Bt'.
    unfold wk_ty,B in *. eapply formed_higher_reflexivity_typed; eassumption. }
  pose proof (constant_body_instance _ _ A B F x checked Ft xt) as image_t.
  assert (B_shape : forall u v, eqT B u v = cell Eq g B u v).
  { intros u v. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt). }
  assert (Q_t : derivable Sigma (j_ty Gamma (eqT B image image))).
  { rewrite B_shape. apply reflexivity_cell_formation; [exact Bt|exact image_t|exact image_t|].
    split; [discriminate|reflexivity]. }
  assert (Q_refl : forall t, derivable Sigma (j_tm Gamma t (eqT B image image)) ->
    derivable Sigma (j_tm Gamma (reflT (eqT B image image) t) (eqT (eqT B image image) t t))).
  { intros t tt. rewrite B_shape in *; now apply formed_higher_reflexivity_typed. }
  assert (id_t : derivable Sigma (j_tm Gamma id P)).
  { unfold id. exact (ContractionReflexivity.refl_at_typed Sigma Gamma g A x x Pt). }
  pose proof (constant_result_path_change_typed g A B x x F Sigma Gamma q id beta checked At Bt A_gap
    B_refl B_refl' Q_refl Ft xt xt qt id_t betat) as change_t.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F x x q
    checked At Bt A_gap B_refl Ft xt xt qt) as aq.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F x x id
    checked At Bt A_gap B_refl Ft xt xt id_t) as ai.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ aq) as cap.
  pose proof (B_refl _ image_t) as rid.
  change (derivable Sigma (j_tm Gamma path_change (eqT (eqT B image image) (ap q) (ap id)))) in change_t.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A B F x)
    (eqT (eqT B image image) (ap id) (reflT B image)))) in cap.
  rewrite B_shape in Q_t,change_t,aq,ai,cap,rid.
  assert (Q_gap : derivable Sigma (j_side (s_gap Eq g Q)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall u v, eqT Q u v = cell Eq g Q u v).
  { intros u v. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Q_t). }
  change (exists result, derivable Sigma (j_tm Gamma result (eqT Q (ap q) (reflT B image)))).
  rewrite shape in change_t,cap |- *.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true g Q _ _ _ _ _
    checked Q_t Q_gap aq ai rid change_t cap).
Qed.
End Identity.
