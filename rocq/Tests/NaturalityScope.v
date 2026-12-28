(* The isolated side judgment checks places. Its enclosing term rule
   separately checks the type in the extended context. *)
From CaTTExp.Kernel Require Import Rules Scope.
Import ListNotations.

Example standalone_natural_type_unscoped Σ :
  derivable Σ (j_natural [] (Sg First []) (maps [] (var 0))) /\
  ~ scoped_ty 0 (maps [] (var 0)).
Proof.
  split.
  - eapply (derive Σ _ (families_ok [] [])).
    + apply r_natural, natural_maps.
      * exact I.
      * constructor.
      * apply cov_fixed, fixed_over. exists (var 0). reflexivity.
    + constructor.
  - cbn [scoped_ty scoped_all scoped_tm]. intros [_ impossible]. lia.
Qed.
