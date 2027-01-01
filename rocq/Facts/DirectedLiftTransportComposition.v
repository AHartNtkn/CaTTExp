(* Compose endpoint transports in either fibration variance. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedEndpointTransportComposition PullbackLiftTotalArrow.

Definition lift_endpoint_transport_composition variance s W X a b A B C D z l r l' r' :=
  match variance with
  | Cocart => directed_endpoint_transport_composition s W X a b A B C D z l r l' r'
  | Cart => directed_endpoint_transport_composition s W X b a B A D C z r l r' l'
  end.

Definition lift_endpoint_transport_composition_type variance s W X a b A B C D z l r l' r' :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance s W X in
  eqT (arrv variance s W X C D)
    (move A B C D l' r' (move a b A B l r z))
    (move a b C D (DirectedEndpointTransportComposition.chain W X C A a l' l)
      (DirectedEndpointTransportComposition.chain W X D B b r' r) z).

Theorem lift_endpoint_transport_composition_typed Σ Γ variance s W X a b A B C D z l r l' r' :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ z (arrv variance s W X a b)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ l' (eqm W X C A)) -> derivable Σ (j_tm Γ r' (eqm W X D B)) ->
  derivable Σ (j_tm Γ (lift_endpoint_transport_composition variance s W X a b A B C D z l r l' r')
    (lift_endpoint_transport_composition_type variance s W X a b A B C D z l r l' r')).
Proof.
  intros Wt Xt atype btype At Bt Ct Dt zt lt rt l't r't.
  destruct variance.
  - exact (directed_endpoint_transport_composition_typed Σ Γ s W X a b A B C D z l r l' r'
      Wt Xt atype btype At Bt Ct Dt zt lt rt l't r't).
  - exact (directed_endpoint_transport_composition_typed Σ Γ s W X b a B A D C z r l r' l'
      Wt Xt btype atype Bt At Dt Ct zt rt lt r't l't).
Qed.
