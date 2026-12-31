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

Local Definition precompose_type variance side W V T E t h u u' a :=
  let on q := thenm V T E h q in
  let nested q := thenm W V E t (on q) in
  let th := thenm W V T t h in
  let flat q := thenm W T E th q in
  let twice := pre_cell variance side W V E t (on u) (on u') (pre_cell variance side V T E h u u' a) in
  let once := pre_cell variance side W T E th u u' a in
  eqT (arrv variance side W E (flat u) (flat u'))
    (move variance side W E (nested u) (nested u') (flat u) (flat u')
      (assoc3 W V T E t h u) (assoc3 W V T E t h u') twice) once.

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
Local Definition post := post_lift_cell variance side W E X.
Local Definition old_base_arrow := post (source u) (source u') old_arrow p.
Local Definition new_base_arrow := post (target u) (target u') new_arrow p.
Local Definition moved_arrow := move variance side W E (source u) (source u') (target u) (target u')
  (reassociate u) (reassociate u') old_arrow.
Local Definition moved_base_arrow := move variance side W X
  (projected (source u)) (projected (source u')) (projected (target u)) (projected (target u'))
  (posted_reassociate u) (posted_reassociate u') old_base_arrow.
Local Definition posted_moved_arrow := post (target u) (target u') moved_arrow p.

Local Definition prefix_comparison :=
  LaxCommaProjectionTransport.chain variance side W X (projected (target u)) (projected (target u'))
    posted_moved_arrow moved_base_arrow new_base_arrow
    (lift_moved_arrow_postcomposition variance side W E X (source u) (source u') (target u) (target u')
      (reassociate u) (reassociate u') old_arrow p)
    (post_lift_arrow_equation variance side W E X p (target u) (target u') moved_arrow new_arrow
      (chi_precompose_comparison variance side W V T E t h u u' a)).

Local Definition seq_base := seq_ variance side W X.
Local Definition transport_to_target m := move variance side W X
  (projected (source u)) (projected z) (projected (target u)) (projected z)
  (posted_reassociate u) final_path m.

(* Postcomposition commutes with the endpoint moves. Move the original
   equation along the same endpoint paths, then reassociate the two prefixes. *)
Definition cone_comparison m k r :=
  let original_m := post (source u) z m p in
  let original_composite := seq_base (projected (source u)) (projected (source u')) (projected z) old_base_arrow k in
  let moved_m := transport_to_target original_m in
  let moved_composite := transport_to_target original_composite in
  let separate_composite := seq_base (projected (target u)) (projected (target u')) (projected z)
    moved_base_arrow (restrict_k k) in
  let new_composite := seq_base (projected (target u)) (projected (target u')) (projected z)
    new_base_arrow (restrict_k k) in
  let final_m := post (target u) z (restrict_m m) p in
  let post_move := lift_moved_arrow_postcomposition variance side W E X (source u) z (target u) z
    (reassociate u) (reflT (mapT W E) z) m p in
  let move_equation := lift_transport_arrow_equation variance side W X (projected (source u)) (projected z)
    (projected (target u)) (projected z) (posted_reassociate u) final_path original_m original_composite r in
  let move_composite := chi_transport_composite variance side W X (projected (source u)) (projected (source u')) (projected z)
    (projected (target u)) (projected (target u')) (projected z) (posted_reassociate u) (posted_reassociate u')
    final_path old_base_arrow k in
  let compose_equation := chi_compose_comparison variance side W X (projected (target u)) (projected (target u')) (projected z)
    moved_base_arrow new_base_arrow (restrict_k k) prefix_comparison in
  glue (view (arrv variance side W X (projected (target u)) (projected z)))
    [final_m; moved_m; moved_composite; separate_composite; new_composite]
    [(0, 1, post_move); (1, 2, move_equation); (2, 3, move_composite); (3, 4, compose_equation)] 0 4.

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
