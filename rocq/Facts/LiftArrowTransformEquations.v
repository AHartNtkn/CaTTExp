(* Equations for the variance-aware whiskering and transport of lift arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity DirectedArrowEquality DirectedEndpointTransportCongruence
  EqualityTelescopeFormation FibrationUnaryWhiskering MovedArrowPostcomposition Presupposition PullbackLiftTotalArrow
  ResultTypeFormation UnaryWhiskeringInterchange.
Import ListNotations.

Local Definition pre := pre_lift_cell.
Local Definition post := post_lift_cell.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg.

Local Lemma map_path_refl_typed Σ Γ W X a b k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ k (eqm W X a b)) ->
  derivable Σ (j_tm Γ (reflT (eqm W X a b) k) (eqT (eqm W X a b) k k)).
Proof.
  intros registry typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry typed)) as formed.
  change (derivable Σ (j_tm Γ (refl_at 1 (eqm W X a b) k) (cell Eq 1 (eqm W X a b) k k))).
  apply (refl_at_typed Σ Γ 1 (eqm W X a b) k k).
  exact (equality_type_formation_at_last_gap Σ Γ (eqm W X a b) k k formed typed typed).
Qed.

Definition lift_transport_arrow_equation variance side W X a b A B l r z w comparison :=
  directed_endpoint_transport_congruence variance side W X a b A B l r l r z w
    (reflT (eqm W X A a) l) (reflT (eqm W X B b) r) comparison.

Theorem lift_transport_arrow_equation_typed Σ Γ variance side W X a b A B l r z w comparison :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ comparison (eqT (arrv variance side W X a b) z w)) ->
  derivable Σ (j_tm Γ (lift_transport_arrow_equation variance side W X a b A B l r z w comparison)
    (eqT (arrv variance side W X A B) (move variance side W X a b A B l r z) (move variance side W X a b A B l r w))).
Proof.
  intros registry W_type X_type a_type b_type A_type B_type l_type r_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry e_type)) as formed.
  assert (ends : derivable Σ (j_tm Γ z (arrv variance side W X a b)) /\
    derivable Σ (j_tm Γ w (arrv variance side W X a b))).
  { destruct variance, side; now apply typed_cell_endpoints in formed. }
  destruct ends as [z_type w_type].
  unfold lift_transport_arrow_equation.
  apply directed_endpoint_transport_congruence_typed; try assumption;
    now apply map_path_refl_typed.
Qed.

Definition lift_moved_arrow_postcomposition_type variance side W E X a b A B l r z p :=
  let on u := thenm W E X u p in
  let post_path a b e := term (postc (Cel (Hm W E a b) e) X p) in
  eqT (arrv variance side W X (on A) (on B))
    (post variance side W E X A B (move variance side W E a b A B l r z) p)
    (move variance side W X (on a) (on b) (on A) (on B)
      (post_path A a l) (post_path B b r) (post variance side W E X a b z p)).

Definition lift_moved_arrow_postcomposition variance side W E X a b A B l r z p :=
  match variance with
  | Cocart => moved_arrow_postcomposition side W E X a b A B l r z p
  | Cart => moved_arrow_postcomposition side W E X b a B A r l z p
  end.

Theorem lift_moved_arrow_postcomposition_typed Σ Γ variance side W E X a b A B l r z p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A a)) -> derivable Σ (j_tm Γ r (eqm W E B b)) ->
  derivable Σ (j_tm Γ z (arrv variance side W E a b)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (lift_moved_arrow_postcomposition variance side W E X a b A B l r z p)
    (lift_moved_arrow_postcomposition_type variance side W E X a b A B l r z p)).
Proof.
  intros W_type E_type X_type a_type b_type A_type B_type l_type r_type z_type p_type.
  destruct variance.
  - exact (moved_arrow_postcomposition_typed Σ Γ side W E X a b A B l r z p
      W_type E_type X_type a_type b_type A_type B_type l_type r_type z_type p_type).
  - exact (moved_arrow_postcomposition_typed Σ Γ side W E X b a B A r l z p
      W_type E_type X_type b_type a_type B_type A_type r_type l_type z_type p_type).
Qed.

Definition lift_arrow_whiskering_interchange variance side W U E X h a b z p :=
  match variance with
  | Cocart => unary_whiskering_interchange side W U E X h a b z p
  | Cart => unary_whiskering_interchange side W U E X h b a z p
  end.

Definition lift_arrow_whiskering_interchange_type variance side W U E X h a b z p :=
  match variance with
  | Cocart => unary_whiskering_interchange_type side W U E X h a b z p
  | Cart => unary_whiskering_interchange_type side W U E X h b a z p
  end.

Lemma lift_arrow_whiskering_interchange_shape variance side W U E X h a b z p :
  lift_arrow_whiskering_interchange_type variance side W U E X h a b z p =
  let pre_e f := thenm W U E h f in let post_e f := thenm U E X f p in
  let A := thenm W E X (pre_e a) p in let B := thenm W E X (pre_e b) p in
  let A' := thenm W U X h (post_e a) in let B' := thenm W U X h (post_e b) in
  eqT (arrv variance side W X A B)
    (post variance side W E X (pre_e a) (pre_e b) (pre variance side W U E h a b z) p)
    (move variance side W X A' B' A B (assoc3 W U E X h a p) (assoc3 W U E X h b p)
      (pre variance side W U X h (post_e a) (post_e b) (post variance side U E X a b z p))).

Proof.
  destruct variance.
  all: cbv [lift_arrow_whiskering_interchange_type unary_whiskering_interchange_type pre post move
    pre_lift_cell post_lift_cell PullbackLiftTotalArrow.move_lift_leg celv arrv].
  all: reflexivity.
Qed.

Theorem lift_arrow_whiskering_interchange_typed Σ Γ variance side W U E X h a b z p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W U)) -> derivable Σ (j_tm Γ a (mapT U E)) ->
  derivable Σ (j_tm Γ b (mapT U E)) -> derivable Σ (j_tm Γ z (arrv variance side U E a b)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (lift_arrow_whiskering_interchange variance side W U E X h a b z p)
    (lift_arrow_whiskering_interchange_type variance side W U E X h a b z p)).
Proof.
  intros W_type U_type E_type X_type h_type a_type b_type z_type p_type.
  destruct variance.
  - exact (unary_whiskering_interchange_typed Σ Γ side W U E X h a b z p
      W_type U_type E_type X_type h_type a_type b_type z_type p_type).
  - exact (unary_whiskering_interchange_typed Σ Γ side W U E X h b a z p
      W_type U_type E_type X_type h_type b_type a_type z_type p_type).
Qed.
