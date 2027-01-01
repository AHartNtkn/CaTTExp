(* Checked formation in the formal lax-comma morphism frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import RunSound.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaProjectionMotive.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); star; mapT (v 3) (v 0); mapT (v 3) (v 1);
   arrv variance side (v 3) (v 1) (thenm (v 3) (v 0) (v 1) (v 4) (v 2)) (v 5)].
Local Definition context variance side := comma_morphism_context variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) ++
  tel_ctx (parameters variance side).
Local Definition template variance side :=
  comma_projection_motive variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma parameters_formed variance side :
  derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  eapply (run_sound [] 80 []); [eapply derive; [apply r_empty|constructor]|].
  destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma context_formed variance side : derivable [] (j_ctx (context variance side)).
Proof.
  eapply (run_sound [] 120 (tel_ctx (parameters variance side))); [apply parameters_formed|].
  destruct variance, side; vm_compute; reflexivity.
Qed.
Local Lemma formed_cart_before :
  derivable [] (j_ty (context Cart Before) (template Cart Before)).
Proof.
  eapply (run_sound [] 120 (context Cart Before)); [apply context_formed|].
  vm_compute. reflexivity.
Qed.
Local Lemma formed_cart_after :
  derivable [] (j_ty (context Cart After) (template Cart After)).
Proof.
  eapply (run_sound [] 120 (context Cart After)); [apply context_formed|].
  vm_compute. reflexivity.
Qed.
Local Lemma formed_cocart_before :
  derivable [] (j_ty (context Cocart Before) (template Cocart Before)).
Proof.
  eapply (run_sound [] 120 (context Cocart Before)); [apply context_formed|].
  vm_compute. reflexivity.
Qed.
Local Lemma formed_cocart_after :
  derivable [] (j_ty (context Cocart After) (template Cocart After)).
Proof.
  eapply (run_sound [] 120 (context Cocart After)); [apply context_formed|].
  vm_compute. reflexivity.
Qed.
Theorem comma_projection_frame_formed variance side :
  derivable [] (j_ty (context variance side) (template variance side)).
Proof.
  destruct variance, side;
    first [apply formed_cart_before | apply formed_cart_after |
           apply formed_cocart_before | apply formed_cocart_after].
Qed.
