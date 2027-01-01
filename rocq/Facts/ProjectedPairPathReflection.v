(* Reflect a path when both transported pairs give the same terminal evaluation. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition EqualityPathTransport
  PointMotiveNaturality Presupposition ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Reflection.
Context (g : nat) (A0 : ty) (a b M x eta0 eta y p q cap finish p_eta q_eta p_nat q_nat : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition ix := M[! [x]].
Local Definition iy := M[! [y]].
Local Definition K := cell Eq g A y iy.
Local Definition V := cell Eq g A ix iy.
Local Definition path := cell Eq g A x y.
Local Definition act := square_result_congruence g A A M x y.
Local Definition value t := eta[! [t;y]].
Local Definition eta_agree :=
  equality_path_rebase false g K (value p) finish (value q) p_eta q_eta.

Definition projected_pair_path_reflection :=
  point_motive_path_reflect g A0 a b M x eta0 eta y p q cap eta_agree p_nat q_nat.

Theorem projected_pair_path_reflection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p path) ->
  derivable Sigma (j_tm Gamma q path) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm Gamma eta0 (cell Eq g A x ix)) ->
  derivable Sigma (j_tm Gamma cap (eqT V (act p) (act q))) ->
  derivable Sigma (j_tm Gamma p_eta (eqT K (value p) finish)) ->
  derivable Sigma (j_tm Gamma q_eta (eqT K (value q) finish)) ->
  derivable Sigma (j_tm Gamma p_nat (point_motive_naturality_type g A0 a b M x eta0 eta y p)) ->
  derivable Sigma (j_tm Gamma q_nat (point_motive_naturality_type g A0 a b M x eta0 eta y q)) ->
  derivable Sigma (j_tm Gamma projected_pair_path_reflection (eqT path p q)).
Proof.
  intros checked At xt yt pt qt Mt eta0t cap_t p_t q_t p_nat_t q_nat_t.
  assert (Kt : derivable Sigma (j_ty Gamma K)).
  { pose proof (constant_body_instance Sigma Gamma A A M y checked Mt yt) as it.
    apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption.
    split; [discriminate|reflexivity]. }
  assert (gap : derivable Sigma (j_side (s_gap Eq g K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall t s, eqT K t s = cell Eq g K t s).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Kt). }
  rewrite shape in p_t,q_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked p_t)))
    as [p_value finish_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked q_t)))
    as [q_value _].
  pose proof (equality_path_rebase_typed Sigma Gamma false g K (value p) finish (value q) p_eta q_eta
    checked Kt gap p_value finish_t q_value p_t q_t) as agreement.
  rewrite <- shape in agreement.
  exact (point_motive_path_reflect_typed g A0 a b M x eta0 eta y p q cap eta_agree p_nat q_nat
    Sigma Gamma checked At xt yt pt qt Mt eta0t cap_t agreement p_nat_t q_nat_t).
Qed.
End Reflection.
