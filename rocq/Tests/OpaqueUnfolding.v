(* Opaque body expansion through a registry and under a signature binder. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Checker Require Import Check Registry.
From CaTTExp.Facts Require Import RegistrySound.

Local Definition first_def := Opaque [] star top.
Local Definition second_def := Opaque [] star (op symbol_count []).
Local Definition registry := [first_def; second_def].

Example registry_accepts_earlier_head : check_definitions 400 registry = registry_ok.
Proof. vm_compute. reflexivity. Qed.

Example checked_registry : definitions_ok registry.
Proof. exact (check_definitions_sound 400 _ registry_accepts_earlier_head). Qed.

Example registry_refuses_forward_reference :
  check_definitions 400 [second_def; first_def] =
  registry_check_failed 0 (no_rule (j_tm [] (body second_def) star)).
Proof. vm_compute. reflexivity. Qed.

Example registry_refuses_ill_typed_second_body :
  let earlier_head := body second_def in
  let claimed_type := maps [top] top in
  check_definitions 400 [first_def; Opaque [] claimed_type earlier_head] =
  registry_check_failed 1 (other_type earlier_head star claimed_type).
Proof. vm_compute. reflexivity. Qed.

Example unfolds_later_body_then_earlier_body :
  unfold_registry registry (j_tm [] (op (S symbol_count) []) star) =
  j_tm [] top star.
Proof. reflexivity. Qed.

Local Definition use_in_signature (f : tm) :=
  gen (Sg First
    [field (cell Eq 1 (maps [var 1] (var 1)) f (var 0)) [Some 1];
      field (maps [var 0] (var 0)) [Some 1]; carrier]) 0.

Example unfolds_at_a_bound_argument :
  unfold_tm symbol_count (id_ob (var 0)) (use_in_signature (op symbol_count [var 1])) =
  use_in_signature (id_ob (var 1)).
Proof. reflexivity. Qed.

(* H.6: the source of e records (X, a, b), even after o drops b. *)

Local Definition point_into (X : tm) := maps [top] X.
(* The arity arguments are X, x, y, with y at index zero. *)
Local Definition point_arity := [point_into (var 1); point_into (var 0); star].
Local Definition point_result := point_into (var 2).
Local Definition compose_body := thenm top (var 2) (var 2) (var 1) (id_ob (var 2)).
Local Definition compose_registry := [Opaque point_arity point_result compose_body].

Example registry_accepts_composition : check_definitions 400 compose_registry = registry_ok.
Proof. vm_compute. reflexivity. Qed.

Example checked_composition_registry : definitions_ok compose_registry.
Proof. exact (check_definitions_sound 400 _ registry_accepts_composition). Qed.

Example composition_declaration_checks_at_fuel_400 :
  forall earlier o later, compose_registry = earlier ++ o :: later ->
    run earlier 400 [] (j_ty (arity o) (result o)) = fine /\
    run earlier 400 [] (j_tm (arity o) (body o) (result o)) = fine.
Proof.
  intros [|first earlier] o later same.
  - inversion same. split; vm_compute; reflexivity.
  - destruct earlier; discriminate same.
Qed.

Example registry_admission_reports_fuel_exhaustion :
  check_definitions 0 compose_registry = registry_check_failed 0 out_of_fuel.
Proof. reflexivity. Qed.

Local Definition comparison_source (X a lhs : tm) : tm :=
  let W := var 0 in
  let precompose f := thenm W top (wk 1 X) (bang W) (wk 1 f) in
  gen (Sg Last [field (eqT (maps [W] (wk 1 X)) (precompose lhs) (precompose a)) [Some 1]; carrier]) 0.

Local Definition opaque_source :=
  comparison_source (var 2) (var 1) (op symbol_count [var 0; var 1; var 2]).
Local Definition expanded_source := comparison_source (var 2) (var 1) compose_body.
Local Definition signature_prefix :=
  [field (point_into (var 1)) [None]; field (point_into (var 0)) [None]; carrier].
Local Definition signature_with_source (F : tm) :=
  Sg First (field (maps [F] (var 2)) [Some 3] :: signature_prefix).
Local Definition signature_judgment F := j_tm [] (gen (signature_with_source F) 0) star.

Example opaque_signature_checked :
  match check_definitions 400 compose_registry with
  | registry_ok => run compose_registry 400 [] (signature_judgment opaque_source) = fine
  | _ => False
  end.
Proof.
  rewrite (check_definitions_complete 400 _ checked_composition_registry
    composition_declaration_checks_at_fuel_400).
  vm_compute. reflexivity.
Qed.

Example expanded_source_drops_b :
  shortest signature_prefix opaque_source = Some 3 /\
  shortest signature_prefix expanded_source = Some 2.
Proof. vm_compute. auto. Qed.

Example unfolded_signature_keeps_source_record :
  unfold_registry compose_registry (signature_judgment opaque_source) = signature_judgment expanded_source.
Proof. reflexivity. Qed.

Example unfolded_signature_checked : run [] 400 [] (signature_judgment expanded_source) = fine.
Proof. vm_compute. reflexivity. Qed.

Local Definition lift_judgment F :=
  let P := signature_with_source F in
  let es := entries P in
  let generic := gens P in
  let target := vs 0 4 in
  j_tm (sg_ctx es) (lft P target 3)
    (mor_ty First es 3 generic target (lifts P target 3) (one_mor First es generic)).

Example opaque_lift_checked : run compose_registry 400 [] (lift_judgment opaque_source) = fine.
Proof. vm_compute. reflexivity. Qed.

Example unfolded_lift_keeps_type :
  unfold_registry compose_registry (lift_judgment opaque_source) = lift_judgment expanded_source.
Proof. vm_compute. reflexivity. Qed.

Example unfolded_lift_checked : run [] 400 [] (lift_judgment expanded_source) = fine.
Proof. vm_compute. reflexivity. Qed.

(* The term checker accepts the body. Registry admission also requires [not_var]. *)
Example variable_body_has_declared_type : check [] point_arity (var 1) point_result = fine.
Proof. vm_compute. reflexivity. Qed.

Example variable_body_refused_by_checker :
  check_definitions 400 [Opaque point_arity point_result (var 1)] = variable_body 0.
Proof. reflexivity. Qed.

Local Lemma admitted_bodies_are_nonvariables Σ :
  definitions_ok Σ -> Forall (fun o => not_var (body o)) Σ.
Proof.
  induction 1; [constructor|].
  apply Forall_app. split; [assumption|].
  constructor; [assumption|constructor].
Qed.

Example variable_body_refused : ~ definitions_ok [Opaque point_arity point_result (var 1)].
Proof.
  intros admitted. apply admitted_bodies_are_nonvariables, Forall_inv in admitted.
  exact admitted.
Qed.

(* Check the same opaque and expanded judgments with the total checker. *)
From CaTTExp.Facts Require Import KernelDecidable.
From CaTTExp.Tests Require Import VerifiedCorpus.

Example verified_opaque_signature :
  check_kernel_b compose_registry (signature_judgment opaque_source) = true.
Proof. apply verified_acceptance_from_stage. vm_compute. reflexivity. Qed.

Example verified_unfolded_signature :
  check_kernel_b [] (signature_judgment expanded_source) = true.
Proof. apply verified_acceptance_from_stage. vm_compute. reflexivity. Qed.

Definition opaque_lift_test := (compose_registry, lift_judgment opaque_source).
Definition expanded_lift_test := (([] : list opaque), lift_judgment expanded_source).
