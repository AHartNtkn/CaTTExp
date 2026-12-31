(* Read one of the typing premises of an ordinary fibration. *)
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.

Lemma fibration_part_typed Σ Γ X v s G i :
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  i < fib_size ->
  derivable Σ (j_tm Γ (part_of G i) (fib_ty_at v s X G i)).
Proof.
  intros premises inside.
  change (Forall (derivable Σ)
    (map (fun j => j_tm Γ (part_of G j) (fib_ty_at v s X G j)) (seq 0 fib_size) ++ [])) in premises.
  rewrite app_nil_r, Forall_map, Forall_forall in premises.
  apply premises, in_seq. split; [apply Nat.le_0_l|exact inside].
Qed.
