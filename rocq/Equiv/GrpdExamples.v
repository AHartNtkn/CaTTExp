(* Checks for Equiv/Grpd.v: the grpd_1 datum, use_1 and Lemma R at k = 1,
   by the sound checker of Equiv/Rules.v with globular CaTT's conditions. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Equiv.Syntax Equiv.Rules Equiv.Catt Equiv.Derived Equiv.Grpd.
Import ListNotations.

Definition Tk := check_tm false coherence_case operation_case pasting.
Definition Ck := check_ctx false coherence_case operation_case pasting.

(* the stand-ins and the datum telescope are well formed *)
Example context_ok : Ck Gam = true. Proof. vm_compute. reflexivity. Qed.

(* use_1: Inv(u) = (r ≡ t, |·| ≡ u) from the datum *)
Example use1_cell_ok : Tk Gam (use1_cell c) (eqv A1 r t) = true.
Proof. vm_compute. reflexivity. Qed.
Example use1_data_ok :
  Tk Gam (use1_data c) (eqv (arr A1 r t) (bar A1 r t (use1_cell c)) u) = true.
Proof. vm_compute. reflexivity. Qed.

(* Lemma R at k = 1: s ≡ r *)
Example lemma_R_ok : Tk Gam (lemma_R c) (eqv A1 s r) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused: ε itself put where the element of Inv(ε) is expected *)
Example use1_needs_element :
  Tk Gam (use1_data eps) (eqv (arr A1 r t) (bar A1 r t (use1_cell eps)) u) = false.
Proof. vm_compute. reflexivity. Qed.
Example lemma_R_needs_element : Tk Gam (lemma_R eps) (eqv A1 s r) = false.
Proof. vm_compute. reflexivity. Qed.

(* Every instance by substitution is derivable (Equiv/Subst.v). *)
Lemma use1_derivable :
  derivable false coherence_case operation_case pasting Gam
    (use1_data c) (eqv (arr A1 r t) (bar A1 r t (use1_cell c)) u).
Proof. apply check_derivable; vm_compute; reflexivity. Qed.
Lemma lemma_R_derivable :
  derivable false coherence_case operation_case pasting Gam (lemma_R c) (eqv A1 s r).
Proof. apply check_derivable; vm_compute; reflexivity. Qed.
