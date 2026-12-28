(* A one-part morphism signature keeps face data its telescope does not type. *)
From CaTTExp.Facts Require Import RunSound.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Kernel Require Import Scope.
Import ListNotations.

Definition base_fib : list ty := sg_ctx [el Cocart After 8; carrier].
Definition ambient : list ty :=
  eqT (maps [var 8] (var 8)) (var 0) (var 0) :: maps [var 7] (var 7) :: base_fib.
Definition F := itself (var 10) (Fam Cocart After (vs 2 8)).
Definition dangling := var 11.
Definition P := Sg Last [star_cell Eq F F None [(var 1, dangling); (var 1, dangling)] 1].
Definition E := eMor P [var 0].
Definition C := maps [var 11] (var 11).
Definition probe := conb E C (id_ob (var 9)).

Example cut_probe_accepted : check_ [] ambient probe = fine.
Proof. vm_compute. reflexivity. Qed.

Example cut_probe_unscoped : ~ scoped_tm (length ambient) probe.
Proof.
  intros [[signature_scope _] _].
  destruct signature_scope as [[_ [_ [[_ bad] _]]] _].
  change (11 < 11) in bad. lia.
Qed.

Example cut_probe_finite_identity_fails : probe [! ids (length ambient)] <> probe.
Proof. vm_compute. discriminate. Qed.

Theorem derivable_cut_term_unscoped :
  (exists A, derivable [] (j_tm ambient probe A)) /\
  ~ scoped_tm (length ambient) probe /\
  probe [! ids (length ambient)] <> probe.
Proof.
  destruct (check__sound [] ambient probe cut_probe_accepted) as (A & _ & derivation).
  split; [now exists A|]. split; [exact cut_probe_unscoped|exact cut_probe_finite_identity_fails].
Qed.

(* A scoped control with the same family, declared first part and motive. *)
Definition scoped_signature :=
  Sg Last [star_cell Eq F F None [(var 1, var 0); (var 1, var 0)] 1].
Definition scoped_control := conb (eMor scoped_signature [var 0]) C (id_ob (var 9)).

Example scoped_cut_control :
  (exists A, derivable [] (j_tm ambient scoped_control A)) /\
  scoped_tm (length ambient) scoped_control.
Proof.
  split.
  - assert (accepted : check_ [] ambient scoped_control = fine) by (vm_compute; reflexivity).
    destruct (check__sound [] ambient scoped_control accepted) as (A & _ & checked).
    now exists A.
  - vm_compute. repeat split; lia.
Qed.
