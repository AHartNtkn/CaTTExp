(* The first six Fib fields on the exact map into a groupoid. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import FibrationCommaTyping GroupoidUnaryArrow InvertibleUnaryLift
  ProductProjectionTyping UnaryDirectedTransport.
Import ListNotations.

Theorem groupoid_identity_lift_data Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let a := T 1 in
  let l := identity_lift_arrow side (T 0) E a in
  exists o over, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 a o l over (var 0));
     j_tm Γ p (fib_ty sign side X E p 1 a o l over (var 0));
     j_tm Γ a (fib_ty sign side X E p 2 a o l over (var 0));
     j_tm Γ o (fib_ty sign side X E p 3 a o l over (var 0));
     j_tm Γ l (fib_ty sign side X E p 4 a o l over (var 0));
     j_tm Γ over (fib_ty sign side X E p 5 a o l over (var 0))].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T a l.
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (T_typed & a_typed & b_typed & phi_typed).
  destruct (groupoid_lax_comma_arrow_invertible Σ Γ sign side E X p c c' checked E_typed X_typed p_typed c_typed c'_typed)
    as (e & h & e_typed & h_typed).
  set (x := thenm (T 0) E X a p).
  set (o := identity_lift_projection sign (T 0) X x (T 2) e).
  set (over := identity_lift_face sign side E X p (T 0) a (T 2) (T 3) e h).
  assert (x_typed : derivable Σ (j_tm Γ x (mapT (T 0) X)))
    by exact (thenm_typed _ _ _ _ _ _ _ T_typed E_typed X_typed a_typed p_typed).
  assert (o_typed : derivable Σ (j_tm Γ o (eqm (T 0) X x (T 2)))).
  { exact (identity_lift_projection_typed Σ Γ sign (T 0) X x (T 2) e T_typed X_typed x_typed b_typed e_typed). }
  assert (l_typed : derivable Σ (j_tm Γ l (arrv sign side (T 0) E a a))).
  { destruct sign; exact (identity_lift_arrow_typed Σ Γ side (T 0) E a T_typed E_typed a_typed). }
  assert (over_typed : derivable Σ (j_tm Γ over (identity_lift_face_type sign side E X p (T 0) a (T 2) (T 3) e))).
  { exact (identity_lift_face_typed Σ Γ sign side E X p (T 0) a (T 2) (T 3) e h E_typed X_typed T_typed p_typed a_typed b_typed phi_typed e_typed h_typed). }
  exists o, over. repeat constructor; assumption.
Qed.
