(* An ambient source retains its recorded naturality prefix under substitution. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality RunSound StructureSourceSubstitution.
Import ListNotations.

Local Definition Γlift := [maps [var 0] (var 0); star].
Local Definition Plift := Sg First [field (maps [var 2] (var 0)) [Some 0]; carrier].
Local Definition tlift := lft Plift [var 0; var 1] 1.
Local Definition σlift := [id_ob top; top].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem lift_substitution_regression :
  exists A, derivable [] (j_tm Γlift tlift A) /\
    derivable [] (j_ty Γlift A) /\
    derivable [] (j_sub [] σlift Γlift) /\
    derivable [] (j_tm [] (tlift[! σlift]) (A[^ σlift])) /\
    derivable [] (j_ty [] (A[^ σlift])).
Proof.
  assert (accepted : check_ [] Γlift tlift = fine) by (vm_compute; reflexivity).
  assert (substituted : check_ [] [] (tlift[! σlift]) = fine) by (vm_compute; reflexivity).
  destruct (check__sound [] _ _ accepted) as (A & inferred & typed).
  destruct (check__sound [] _ _ substituted) as (B & inferred_sub & typed_sub).
  assert (same :
    match infer [] Γlift tlift, infer [] [] (tlift[! σlift]) with
    | Some A0, Some B0 => eqty (A0[^ σlift]) B0 = true
    | _, _ => False
    end) by (vm_compute; reflexivity).
  rewrite inferred, inferred_sub in same. apply eqty_eq in same.
  assert (formed :
    match infer [] Γlift tlift with
    | Some A0 => run [] 400 [] (j_ty Γlift A0) = fine
    | None => False
    end) by (vm_compute; reflexivity).
  assert (formed_sub :
    match infer [] [] (tlift[! σlift]) with
    | Some B0 => run [] 400 [] (j_ty [] B0) = fine
    | None => False
    end) by (vm_compute; reflexivity).
  rewrite inferred in formed. rewrite inferred_sub in formed_sub.
  exists A. repeat split; try assumption.
  - exact (run_sound [] 400 [] _ empty_context formed).
  - apply (run_sound [] 400 [] _ empty_context). vm_compute. reflexivity.
  - now rewrite same.
  - rewrite same. exact (run_sound [] 400 [] _ empty_context formed_sub).
Qed.

Example recorded_family_total_uses_naturality :
  let w := itself (var 8) (Fam Cocart After (vs 0 fib_size)) in
  source_map self_pull First [] [] [] [] [] (of_value w (Some 0)) =
  Some ([var 7], con (eMor (Sg First []) []) (maps [var 7] (var 7)) (id_ob (var 7)) []).
Proof. vm_compute. reflexivity. Qed.

(* A concrete nonidentity substitution into the kernel's self-pull witness. *)
Example self_pull_first_substitution_at_top :
  first_self_component_substitutes self_pull (at_ [id_ob top; top; top])
    (var 2) (var 1) (var 0).
Proof.
  unfold first_self_component_substitutes.
  apply eqtm_eq. vm_compute. reflexivity.
Qed.
