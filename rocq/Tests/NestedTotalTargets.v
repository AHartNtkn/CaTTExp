(* A nested signature may target the total object of an enclosing carrier's El. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import PlacesSound.
Import ListNotations.

Local Definition carrier_with_family := [el Cocart After; carrier].
Local Definition enclosing := field (maps [top] (var fib_size)) [None] :: carrier_with_family.
Local Definition pullback_over_carrier :=
  pull (var fib_size) top (var (S fib_size)) (var (fib_size - 1)) (var 0).

Example pullback_to_enclosing_total_is_covariant : cov enclosing [] None pullback_over_carrier.
Proof. apply (covariant_places_sound depth). vm_compute. reflexivity. Qed.

Example entry_cannot_target_its_own_total :
  let E := var (fib_size - 1) in
  cov_b depth carrier_with_family [] None E = true /\
  not_total_b carrier_with_family E = false /\
  side_b (s_any (Sg First (field (maps [top] E) [None] :: carrier_with_family))) = false.
Proof. vm_compute. now repeat split. Qed.

Local Definition pullback_signature := Sg First enclosing.
Local Definition pullback_motive :=
  maps [top] (wk (sg_mor pullback_signature) pullback_over_carrier).

Example pullback_to_enclosing_total_is_an_ordinary_motive :
  natural_b depth pullback_signature pullback_motive no_families = true.
Proof. vm_compute. reflexivity. Qed.

Example ordinary_motive_checker_accepts_the_pullback Γ :
  run [] 1 [] (j_natural Γ pullback_signature pullback_motive no_families) = fine.
Proof.
  cbn [run]. unfold natural_premises.
  now rewrite pullback_to_enclosing_total_is_an_ordinary_motive.
Qed.
