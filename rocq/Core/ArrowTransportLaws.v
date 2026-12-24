(* Endpoint transport respects arrow comparisons and cancels against reverse
   transport. The two endpoints are kept separate in each coherence. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.GroupoidFibrations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition W := v 0.
Local Definition A := v 1.
Local Definition H := hom W A.
Local Definition s := v 2.
Local Definition t := v 3.
Local Definition a := v 4.
Local Definition b := v 5.
Local Definition p := eqn W A s a (v 6).
Local Definition q := eqn W A t b (v 7).
Local Definition transported f := carry W A s t a b (pf p) (pf q) f.
Local Definition again f := carry W A a b s t (pf (turn cell p)) (pf (turn cell q)) f.
Local Definition S := arr H s t.
Local Definition U := arr H a b.
Local Definition prefix := ctx_of [star; star; H; H; H; H; eq_ty p; eq_ty q].

Definition arrow_transport_inverse_context := extend prefix U.
Definition arrow_transport_inverse :=
  coh_ cell arrow_transport_inverse_context (eqv U (again (transported (v 8))) (v 8)) (ids 9).
Theorem arrow_transport_inverse_ok :
  ok_tm K bare_kernel arrow_transport_inverse_context
    arrow_transport_inverse (eqv U (again (transported (v 8))) (v 8)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition arrow_transport_congruence_context :=
  extend (extend (extend prefix U) U) (eqv U (v 8) (v 9)).
Definition arrow_transport_congruence :=
  coh_ cell arrow_transport_congruence_context
    (eqv S (transported (v 8)) (transported (v 9))) (ids 11).
Theorem arrow_transport_congruence_ok :
  ok_tm K bare_kernel arrow_transport_congruence_context
    arrow_transport_congruence (eqv S (transported (v 8)) (transported (v 9))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions arrow_transport_inverse_ok.
Print Assumptions arrow_transport_congruence_ok.
