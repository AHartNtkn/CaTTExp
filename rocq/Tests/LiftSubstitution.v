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
  assert (context : derivable [] (j_ctx Γlift)).
  { apply (run_sound [] 400 [] _ empty_context). vm_compute. reflexivity. }
  assert (checks :
    match rule_tm [] Γlift tlift, rule_tm [] [] (tlift[! σlift]) with
    | Some (_, A), Some (_, B) =>
        eqty (A[^ σlift]) B = true /\
        run [] 400 Γlift (j_tm Γlift tlift A) = fine /\
        run [] 400 [] (j_tm [] (tlift[! σlift]) B) = fine /\
        run [] 400 [] (j_ty Γlift A) = fine /\
        run [] 400 [] (j_ty [] B) = fine
    | _, _ => False
    end) by (vm_compute; repeat split).
  destruct (rule_tm [] Γlift tlift) as [[ps A]|],
    (rule_tm [] [] (tlift[! σlift])) as [[qs B]|]; try contradiction.
  destruct checks as (same & typed & typed_sub & formed & formed_sub).
  apply eqty_eq in same.
  exists A. repeat split.
  - exact (run_sound [] 400 Γlift _ context typed).
  - exact (run_sound [] 400 [] _ empty_context formed).
  - apply (run_sound [] 400 [] _ empty_context). vm_compute. reflexivity.
  - rewrite same. exact (run_sound [] 400 [] _ empty_context typed_sub).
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
