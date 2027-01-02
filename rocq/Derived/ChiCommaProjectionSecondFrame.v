(* Checked formation for the second-coordinate comma projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import RunSound.
From CaTTExp.Derived Require Import ChiCommaProjectionFormalFrame.
Import ChiCommaProjectionFormalFrame.

Local Lemma formed_cart_before_second :
  derivable [] (j_ty (ChiCommaProjectionFormalFrame.context Cart Before) (ChiCommaProjectionFormalFrame.template false Cart Before)).
Proof.
  eapply (run_sound [] 120 (ChiCommaProjectionFormalFrame.context Cart Before)); [apply ChiCommaProjectionFormalFrame.context_formed|].
  vm_compute. reflexivity.
Qed.
Local Lemma formed_cart_after_second :
  derivable [] (j_ty (ChiCommaProjectionFormalFrame.context Cart After) (ChiCommaProjectionFormalFrame.template false Cart After)).
Proof.
  eapply (run_sound [] 120 (ChiCommaProjectionFormalFrame.context Cart After)); [apply ChiCommaProjectionFormalFrame.context_formed|].
  vm_compute. reflexivity.
Qed.
Local Lemma formed_cocart_before_second :
  derivable [] (j_ty (ChiCommaProjectionFormalFrame.context Cocart Before) (ChiCommaProjectionFormalFrame.template false Cocart Before)).
Proof.
  eapply (run_sound [] 120 (ChiCommaProjectionFormalFrame.context Cocart Before)); [apply ChiCommaProjectionFormalFrame.context_formed|].
  vm_compute. reflexivity.
Qed.
Local Lemma formed_cocart_after_second :
  derivable [] (j_ty (ChiCommaProjectionFormalFrame.context Cocart After) (ChiCommaProjectionFormalFrame.template false Cocart After)).
Proof.
  eapply (run_sound [] 120 (ChiCommaProjectionFormalFrame.context Cocart After)); [apply ChiCommaProjectionFormalFrame.context_formed|].
  vm_compute. reflexivity.
Qed.
Theorem comma_projection_frame_formed first variance side :
  derivable [] (j_ty (ChiCommaProjectionFormalFrame.context variance side) (ChiCommaProjectionFormalFrame.template first variance side)).
Proof.
  destruct first, variance, side.
  - exact ChiCommaProjectionFormalFrame.formed_cocart_after.
  - exact ChiCommaProjectionFormalFrame.formed_cocart_before.
  - exact ChiCommaProjectionFormalFrame.formed_cart_after.
  - exact ChiCommaProjectionFormalFrame.formed_cart_before.
  - exact formed_cocart_after_second.
  - exact formed_cocart_before_second.
  - exact formed_cart_after_second.
  - exact formed_cart_before_second.
Qed.
