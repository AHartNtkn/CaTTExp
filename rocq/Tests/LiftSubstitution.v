(* The morphism type of a lift may depend on the syntax of an ambient source. *)
From CaTTExp.Facts Require Import Equality RunSound UniqueTypes.
From CaTTExp.Checker Require Import Check.
Import ListNotations.

Local Definition Γlift := [maps [var 0] (var 0); star].
Local Definition Plift := Sg First [field (maps [var 2] (var 0)) [Some 0]; carrier].
Local Definition tlift := lft Plift [var 0; var 1] 1.
Local Definition σlift := [id_ob top; top].

Theorem lift_substitution_counterexample :
  exists A, derivable [] (j_tm Γlift tlift A) /\
    derivable [] (j_sub [] σlift Γlift) /\
    ~ derivable [] (j_tm [] (tlift[! σlift]) (A[^ σlift])).
Proof.
  assert (accepted : check_ [] Γlift tlift = fine) by (vm_compute; reflexivity).
  assert (substituted : check_ [] [] (tlift[! σlift]) = fine) by (vm_compute; reflexivity).
  destruct (check__sound [] _ _ accepted) as (A & inferred & typed).
  destruct (check__sound [] _ _ substituted) as (B & inferred_sub & typed_sub).
  assert (different :
    match infer [] Γlift tlift, infer [] [] (tlift[! σlift]) with
    | Some A0, Some B0 => eqty (A0[^ σlift]) B0 = false
    | _, _ => False
    end) by (vm_compute; reflexivity).
  rewrite inferred, inferred_sub in different.
  exists A. split; [exact typed|]. split.
  - apply (run_sound [] 400 []).
    + eapply derive; [apply r_empty|constructor].
    + vm_compute. reflexivity.
  - intros typed_expected.
    pose proof (unique_types [] [] _ _ _ typed_expected typed_sub) as same.
    apply eqty_eq in same. congruence.
Qed.
