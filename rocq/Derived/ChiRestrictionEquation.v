(* The right χ cone equation after reindexing the arrow and its two outgoing legs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations
  PullbackLiftTotalArrow RunSound UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures.
Import ListNotations.
Local Abbreviation v := var.

Local Definition move := PullbackLiftTotalArrow.move_lift_leg.
Local Definition pre_cell := pre_lift_cell.

Local Definition precompose_parameters variance side :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2);
   mapT (v 2) (v 3); mapT (v 2) (v 3); arrv variance side (v 2) (v 3) (v 6) (v 7)].

Definition moved_prefix_equality variance side W E a b A B l r old_arrow new_arrow :=
  eqT (arrv variance side W E A B) (move variance side W E a b A B l r old_arrow) new_arrow.

Local Definition precompose_type variance side W V T E t h u u' a :=
  let on q := thenm V T E h q in
  let nested q := thenm W V E t (on q) in
  let th := thenm W V T t h in
  let flat q := thenm W T E th q in
  let twice := pre_cell variance side W V E t (on u) (on u') (pre_cell variance side V T E h u u' a) in
  let once := pre_cell variance side W T E th u u' a in
  moved_prefix_equality variance side W E (nested u) (nested u') (flat u) (flat u')
    (assoc3 W V T E t h u) (assoc3 W V T E t h u') twice once.

Local Definition chi_precompose_comparison variance side W V T E t h u u' a :=
  gencoh (precompose_parameters variance side)
    (precompose_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; V; T; E; t; h; u; u'; a].

Local Definition seq_ variance side W X a b c l r :=
  term (thenv variance (celv variance side W X a b l) (celv variance side W X b c r)).

Local Definition transport_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 5) (v 2); eqm (v 0) (v 1) (v 6) (v 3); eqm (v 0) (v 1) (v 7) (v 4);
   arrv variance side (v 0) (v 1) (v 2) (v 3); arrv variance side (v 0) (v 1) (v 3) (v 4)].
Local Definition transport_type variance side W X a b c A B C l r last m k :=
  let move := move variance side W X in
  let seq := seq_ variance side W X in
  eqT (arrv variance side W X A C)
    (move a c A C l last (seq a b c m k))
    (seq A B C (move a b A B l r m) (move b c B C r last k)).

Local Definition chi_transport_composite variance side W X a b c A B C l r last m k :=
  gencoh (transport_parameters variance side)
    (transport_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; X; a; b; c; A; B; C; l; r; last; m; k].

Local Definition compose_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 2) (v 3); arrv variance side (v 0) (v 1) (v 2) (v 3);
   arrv variance side (v 0) (v 1) (v 3) (v 4);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 5) (v 6)].
Local Definition compose_type variance side W X a b c m m' k :=
  let seq := seq_ variance side W X in
  eqT (arrv variance side W X a c) (seq a b c m k) (seq a b c m' k).

Local Definition chi_compose_comparison variance side W X a b c m m' k e :=
  gencoh (compose_parameters variance side)
    (compose_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; X; a; b; c; m; m'; k; e].


Section TransportCone.
Context (variance : sign) (side : side) (W E X p a b c A B C l r last old_arrow new_arrow prefix : tm).
Local Definition on f := thenm W E X f p.
Local Definition image_path f g h := term (postc (Cel (Hm W E f g) h) X p).
Local Definition l' := image_path A a l.
Local Definition r' := image_path B b r.
Local Definition last' := image_path C c last.
Local Definition post_arrow := post_lift_cell variance side W E X.
Local Definition seq_base := seq_ variance side W X.
Local Definition old_base := post_arrow a b old_arrow p.
Local Definition new_base := post_arrow A B new_arrow p.
Local Definition moved_arrow := move variance side W E a b A B l r old_arrow.
Local Definition moved_base := move variance side W X (on a) (on b) (on A) (on B) l' r' old_base.
Local Definition prefix_comparison :=
  LaxCommaProjectionTransport.chain variance side W X (on A) (on B)
    (post_arrow A B moved_arrow p) moved_base new_base
    (lift_moved_arrow_postcomposition variance side W E X a b A B l r old_arrow p)
    (post_lift_arrow_equation variance side W E X p A B moved_arrow new_arrow prefix).

Definition move_cone_equation m k equation :=
  let move_base := move variance side W X (on a) (on c) (on A) (on C) l' last' in
  let old_m := post_arrow a c m p in
  let old_composite := seq_base (on a) (on b) (on c) old_base k in
  let moved_k := move variance side W X (on b) (on c) (on B) (on C) r' last' k in
  let moved_m := move_base old_m in
  let moved_composite := move_base old_composite in
  let separate_composite := seq_base (on A) (on B) (on C) moved_base moved_k in
  let new_composite := seq_base (on A) (on B) (on C) new_base moved_k in
  let final_m := post_arrow A C (move variance side W E a c A C l last m) p in
  let post_move := lift_moved_arrow_postcomposition variance side W E X a c A C l last m p in
  let move_equation := lift_transport_arrow_equation variance side W X (on a) (on c) (on A) (on C)
    l' last' old_m old_composite equation in
  let move_composite := chi_transport_composite variance side W X (on a) (on b) (on c)
    (on A) (on B) (on C) l' r' last' old_base k in
  let compose_equation := chi_compose_comparison variance side W X (on A) (on B) (on C)
    moved_base new_base moved_k prefix_comparison in
  glue (view (arrv variance side W X (on A) (on C)))
    [final_m; moved_m; moved_composite; separate_composite; new_composite]
    [(0, 1, post_move); (1, 2, move_equation); (2, 3, move_composite); (3, 4, compose_equation)] 0 4.
End TransportCone.

Section Arrow.
Context (variance : sign) (side : side) (E X p T u u' a V h : tm).
Local Definition restrict z := thenm V T E h z.
Local Definition arrow := pre_lift_cell variance side V T E h u u' a.
Definition restricted_chi_right := Rsg variance side E X p V (restrict u) (restrict u') arrow.

Section Cone.
Context (W t z : tm).
Local Definition tt_ := thenm W V T t h.
Local Definition source f := thenm W V E t (restrict f).
Local Definition target f := thenm W T E tt_ f.
Local Definition projected f := thenm W E X f p.
Local Definition reassociate f := assoc3 W V T E t h f.
Local Definition post_path a b h := term (postc (Cel (Hm W E a b) h) X p).
Local Definition posted_reassociate f := post_path (target f) (source f) (reassociate f).
Local Definition final_path := post_path z z (reflT (mapT W E) z).

Definition restrict_m m :=
  PullbackLiftTotalArrow.move_lift_leg variance side W E (source u) z (target u) z
    (reassociate u) (reflT (mapT W E) z) m.
Definition restrict_k k :=
  PullbackLiftTotalArrow.move_lift_leg variance side W X (projected (source u')) (projected z)
    (projected (target u')) (projected z) (posted_reassociate u')
    final_path k.
Definition comparison_type m k :=
  right_cone_comparison_type variance side E X p T u u' a W tt_ z (restrict_m m) (restrict_k k).

Local Definition old_arrow := pre_cell variance side W V E t (restrict u) (restrict u') arrow.
Local Definition new_arrow := pre_cell variance side W T E tt_ u u' a.

(* Move the original equation along the same endpoint paths as the arrows. *)
Definition cone_comparison m k r :=
  move_cone_equation variance side W E X p (source u) (source u') z (target u) (target u') z
    (reassociate u) (reassociate u') (reflT (mapT W E) z) old_arrow new_arrow
    (chi_precompose_comparison variance side W V T E t h u u' a) m k r.

End Cone.
End Arrow.

Definition arrow_parameters variance side :=
  [star; star; mapT (v 0) (v 1); star; mapT (v 3) (v 0); mapT (v 3) (v 0);
   arrv variance side (v 3) (v 0) (v 4) (v 5); star; mapT (v 7) (v 3)].
Definition cone_parameters variance side :=
  arrow_parameters variance side ++
  [star; mapT (v 9) (v 7); mapT (v 9) (v 0);
   arrv variance side (v 9) (v 0)
     (thenm (v 9) (v 7) (v 0) (v 10) (thenm (v 7) (v 3) (v 0) (v 8) (v 4))) (v 11);
   right_cone_base_type variance side (v 0) (v 1) (v 2) (v 7)
     (thenm (v 7) (v 3) (v 0) (v 8) (v 5)) (v 9) (v 10) (v 11);
   right_cone_comparison_type variance side (v 0) (v 1) (v 2) (v 7)
     (thenm (v 7) (v 3) (v 0) (v 8) (v 4)) (thenm (v 7) (v 3) (v 0) (v 8) (v 5))
     (pre_lift_cell variance side (v 7) (v 3) (v 0) (v 8) (v 4) (v 5) (v 6))
     (v 9) (v 10) (v 11) (v 12) (v 13)].

Local Definition empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Lemma cone_context_typed variance side :
  derivable [] (j_ctx (tel_ctx (cone_parameters variance side))).
Proof. destruct variance, side; apply (run_sound [] 90 [] _ empty_context); vm_compute; reflexivity. Qed.

Local Definition comparison_judgment variance side :=
  j_tm (tel_ctx (cone_parameters variance side))
    (cone_comparison variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (comparison_type variance side (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 5) (v 4) (v 3) (v 2) (v 1)).
Local Lemma comparison_cocart_after : derivable [] (comparison_judgment Cocart After).
Proof.
  apply (run_sound [] 100 _ _ (cone_context_typed Cocart After)).
  vm_compute. reflexivity.
Qed.

Local Lemma comparison_cocart_before : derivable [] (comparison_judgment Cocart Before).
Proof.
  apply (run_sound [] 100 _ _ (cone_context_typed Cocart Before)).
  vm_compute. reflexivity.
Qed.

Local Lemma comparison_cart_after : derivable [] (comparison_judgment Cart After).
Proof.
  apply (run_sound [] 100 _ _ (cone_context_typed Cart After)).
  vm_compute. reflexivity.
Qed.

Local Lemma comparison_cart_before : derivable [] (comparison_judgment Cart Before).
Proof.
  apply (run_sound [] 100 _ _ (cone_context_typed Cart Before)).
  vm_compute. reflexivity.
Qed.

Lemma cone_comparison_typed variance side :
  derivable [] (comparison_judgment variance side).
Proof.
  destruct variance, side;
    [exact comparison_cocart_after | exact comparison_cocart_before |
     exact comparison_cart_after | exact comparison_cart_before].
Qed.
