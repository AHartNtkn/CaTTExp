(* Composition of displayed inverses over a common base. The arrows and
   each triangle are ordinary kernel terms. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.LastLifts.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation ca := (assoc cell).
Local Abbreviation ct := (turn cell).
Local Abbreviation cp := (path cell).
Local Abbreviation cpre := (pre_ cell).
Local Abbreviation cpost := (post_ cell).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation C := (v 2).
Local Abbreviation R := (v 3).
Local Definition f := mp A B (v 4).
Local Definition r := mp B A (v 5).
Local Definition g := mp B C (v 6).
Local Definition s := mp C B (v 7).
Local Definition fr := eqn A A (tm (cmp f r)) (tm (id_ A)) (v 8).
Local Definition rf := eqn B B (tm (cmp r f)) (tm (id_ B)) (v 9).
Local Definition gs := eqn B B (tm (cmp g s)) (tm (id_ B)) (v 10).
Local Definition sg := eqn C C (tm (cmp s g)) (tm (id_ C)) (v 11).
Local Definition a := mp A R (v 12).
Local Definition b := mp B R (v 13).
Local Definition c := mp C R (v 14).
Local Definition af := eqn A R (tm a) (tm (cmp f b)) (v 15).
Local Definition br := eqn B R (tm b) (tm (cmp r a)) (v 16).
Local Definition bg := eqn B R (tm b) (tm (cmp g c)) (v 17).
Local Definition cs := eqn C R (tm c) (tm (cmp s b)) (v 18).

Definition inverse_composition_over_base_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 1 0; ob 1 2; ob 2 1;
    eq_ty fr; eq_ty rf; eq_ty gs; eq_ty sg;
    ob 0 3; ob 1 3; ob 2 3; eq_ty af; eq_ty br; eq_ty bg; eq_ty cs].
Local Abbreviation G := inverse_composition_over_base_context.

Local Definition join_retractions f r g s fr gs :=
  cp (ca f g (cmp s r))
    [cpre f (ct (ca g s r)); cpre f (cpost gs r); cpre f (one_l cell r); fr].
Definition forward_backward := pf (join_retractions f r g s fr gs).
Definition backward_forward := pf (join_retractions s g r f sg rf).
Definition composed_forward_over_base := pf (cp af [cpre f bg; ct (ca f g c)]).
Definition composed_backward_over_base := pf (cp cs [cpre s br; ct (ca s r a)]).

Theorem inverse_composition_over_base_ok :
  (ok_tm K bare_kernel G forward_backward (eqv (hom A A)
    (tm (cmp (cmp f g) (cmp s r))) (tm (id_ A))) *
   ok_tm K bare_kernel G backward_forward (eqv (hom C C)
    (tm (cmp (cmp s r) (cmp f g))) (tm (id_ C))) *
   ok_tm K bare_kernel G composed_forward_over_base
    (eqv (hom A R) (tm a) (tm (cmp (cmp f g) c))) *
   ok_tm K bare_kernel G composed_backward_over_base
    (eqv (hom C R) (tm c) (tm (cmp (cmp s r) a))))%type.
Proof. repeat split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions inverse_composition_over_base_ok.
