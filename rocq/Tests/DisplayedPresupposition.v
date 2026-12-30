(* A standalone naturality test can succeed for an unformed motive type. *)
From CaTTExp.Kernel Require Import Judgments.

Example naturality_test_does_not_form_its_motive :
  let C := maps [var 0] (var 0) in
  derivable [] (j_natural [] (Sg First []) C no_families) /\
  ~ derivable [] (j_ty [] C).
Proof.
  cbn zeta. split.
  - eapply derive; [apply r_natural|constructor].
    apply displayed_maps.
    + exact I.
    + constructor; [now exists (var 0)|constructor].
    + apply cov_fixed, fixed_over. now exists (var 0).
  - inversion 1 as [J ps row premises]; subst. inversion row; subst.
    pose proof (Forall_inv (Forall_inv_tail premises)) as impossible.
    apply term_derivation_iff in impossible as (ps & row_ok & _). discriminate.
Qed.

Print Assumptions naturality_test_does_not_form_its_motive.
