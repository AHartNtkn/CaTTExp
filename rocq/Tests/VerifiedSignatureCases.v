(* Signature and lift regressions for the complete kernel decision procedures. *)
From CaTTExp.Kernel Require Import Notions Rules.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import KernelDecidable.

From CaTTExp.Tests Require Import H6CircleLoop VerifiedCorpus.

Example long_carrier_signature_accepted :
  check_kernel_b [] (j_side (s_signature (Sg First (repeat carrier 64)))) = true.
Proof. lazy. reflexivity. Qed.

Example single_carrier_signature_accepted :
  check_kernel_b [] (j_side (s_signature (Sg First [carrier]))) = true.
Proof. lazy. reflexivity. Qed.

Local Definition malformed_projection := j_side (s_signature (Sg First [proj (var 0)])).

Example projection_without_carrier_refused :
  check_kernel [] malformed_projection = side_fails malformed_projection.
Proof. lazy. reflexivity. Qed.

Local Definition mixed_carriers :=
  Sg First [el Cart Before; carrier; el Cocart After; carrier].

Example mixed_star_carriers_accepted :
  check_kernel_b [] (j_side (s_signature mixed_carriers)) = true.
Proof. lazy. reflexivity. Qed.

Local Definition coinductive_target := gen (Sg Last [carrier]) 0.

Example first_field_with_coinductive_target_refused :
  check_kernel_b [] (j_side (s_signature
    (Sg First [field (maps [top] coinductive_target) [None]; carrier]))) = false.
Proof. lazy. reflexivity. Qed.

Local Definition value_with_total (E : tm) :=
  let F := Fam Cocart After (repeat top (fib_size - 1) ++ [E]) in
  Sg First [over_value (itself top F) (Some 2);
    field (maps [top] (var fib_size)) [None]; el Cocart After; carrier].

(* These side judgments isolate placement of the total object of the value. *)
Example fixed_value_total_accepted :
  check_kernel_b [] (j_side (s_signature (value_with_total top))) = true.
Proof. lazy. reflexivity. Qed.

Example constantly_the_carrier_refused :
  check_kernel_b [] (j_side (s_signature (value_with_total (var (S fib_size))))) = false.
Proof. lazy. reflexivity. Qed.

Local Definition notion_on_last_carrier (notion : tm -> ty * (tm -> ty)) :=
  Sg Last [field (snd (notion (var 1)) (var 0)) [Some 1];
    field (fst (notion (var 0))) [Some 1]; carrier].

Example truncation_at_last_carrier_refused :
  check_kernel_b [] (j_side (s_signature (notion_on_last_carrier (trunc 1 2)))) = false.
Proof. lazy. reflexivity. Qed.

Example groupoid_at_last_carrier_refused :
  check_kernel_b [] (j_side (s_signature (notion_on_last_carrier (grpd 1 1)))) = false.
Proof. lazy. reflexivity. Qed.

(* The external terms in the comma are the components of the identity
   family over ⊤ and the El family of X. The side judgments check the
   variance and the placement of the corresponding comma signatures. *)
Local Definition star_comma flip v s :=
  let X := var (2 * fib_size - 2) in
  let F := Fam v s (vs 0 (fib_size - 2) ++ [id_ob top; top]) in
  let G := Fam v s (vs (fib_size - 2) fib_size) in
  star_comma_sg flip top X F None X G (Some 3).

Example terminal_before_cocartesian_family_accepted :
  check_kernel_b [] (j_side (s_signature (star_comma false Cocart After))) = true.
Proof. lazy. reflexivity. Qed.

Example cartesian_family_before_terminal_accepted :
  check_kernel_b [] (j_side (s_signature (star_comma true Cart Before))) = true.
Proof. lazy. reflexivity. Qed.

Example last_source_tensor_repeats_the_carrier :
  check_kernel_b [] (j_side (s_signature
    (Sg Last [field (maps [tensor (var 0) (var 0)] top) [Some 1]; carrier]))) = false.
Proof. lazy. reflexivity. Qed.

Example first_map_to_ambient_object_refused :
  check_kernel_b [] (j_side (s_signature
    (Sg First [field (maps [var 0] (var 1)) [Some 1]; carrier]))) = false.
Proof. lazy. reflexivity. Qed.

Example object_base_and_star_base_refused :
  check_kernel_b [] (j_side (s_signature
    (Sg First [el Cocart After; proj (wk 1 top); carrier]))) = false.
Proof. lazy. reflexivity. Qed.

(* The two endpoints are distinct variables of the same equality type. *)
Local Definition parallel_equalities :=
  let A := maps [var 0] (var 1) in
  let C := cell Eq 1 A (var 2) (var 3) in
  tel_ctx [star; star; A; A; C; C].

Example arrow_between_equalities_refused :
  let C := cell Eq 1 (maps [var 5] (var 4)) (var 3) (var 2) in
  check_kernel [] (j_ty parallel_equalities (cell To 1 C (var 1) (var 0))) =
    side_fails (j_side (s_gap To 1 C)).
Proof. lazy. reflexivity. Qed.

Example pointwise_circle_generator_checks :
  check_kernel_b [] (j_tm [] pointwise_circle_loop
    (eqT (maps [circle] circle) (id_ob circle) (id_ob circle))) = true.
Proof. apply verified_acceptance_from_stage. vm_compute. reflexivity. Qed.
