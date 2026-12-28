(* Scope of the generated contraction points outside morphism telescopes. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope ScopeTraversal.
Import ListNotations.

Local Lemma contraction_point_eq K K' :
  Some K = Some K' -> point_ K' = point_ K.
Proof. now intros [= <-]. Qed.

Lemma equality_point_scope Γ lf g A u K :
  contracts_to Γ (ePt lf g A u) = Some K ->
  scoped_tel (length Γ) (ePt lf g A u) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. intros row [base point].
  rewrite (contraction_point_eq _ _ row). cbn [point_].
  split; [|now split]. apply refl_scope; [|exact point].
  pose proof (view_scope _ _ base) as scoped.
  destruct (faces (view A)); [now apply scoped_view_unchanged_gap|exact scoped].
Qed.

Lemma lift_point_scope Γ P s K :
  contracts_to Γ (eLift P s) = Some K ->
  scoped_tel (length Γ) (eLift P s) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); try discriminate.
  all: intros row [signature args]; rewrite (contraction_point_eq _ _ row); cbn [point_].
  all: unfold lifts, scoped_args; rewrite scoped_all_map; apply scoped_all_iff_Forall, Forall_forall;
    intros i _; now split.
Qed.

Lemma arrow_point_scope Γ Xs Ys A bs p q r K :
  contracts_to Γ (eArr Xs Ys A bs p q r) = Some K ->
  scoped_tel (length Γ) (eArr Xs Ys A bs p q r) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. intros row display.
  rewrite (contraction_point_eq _ _ row). cbn [point_].
  unfold scoped_args. rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
  intros i _. exact display.
Qed.

Lemma residual_point_scope Γ lf A C Ws t K :
  contracts_to Γ (eRes lf A C Ws t) = Some K ->
  scoped_tel (length Γ) (eRes lf A C Ws t) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. intros row display.
  rewrite (contraction_point_eq _ _ row). cbn [point_].
  exact (conj display (conj display I)).
Qed.
