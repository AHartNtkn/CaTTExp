(* The free arrow object is closed under ambient weakening. *)
From CaTTExp.Kernel Require Import Judgments.

Lemma wk_interval width : wk width I_ = I_.
Proof. reflexivity. Qed.
