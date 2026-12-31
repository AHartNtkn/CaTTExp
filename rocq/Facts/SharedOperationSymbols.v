(* Share the closed built-in declarations between their uses. *)
From CaTTExp.Kernel Require Import Rules.

Local CoInductive suspended {A : Type} := suspension (value : A).

Local CoFixpoint delay {A} (make : unit -> A) : @suspended A := suspension (make tt).
Local Definition force {A} (entry : @suspended A) :=
  match entry with suspension value => value end.

Local Definition prepare_arity D := (length D, tel_ctx D).
Local Definition image_arity := delay (fun _ => prepare_arity (image_symbol_arity tt)).
Local Definition filler_arity := delay (fun _ => prepare_arity (filler_symbol_arity tt)).
Local Definition image_signature_cache := delay image_symbol_signature.

Local Definition from_arity (arity : @suspended (nat * list ty)) result first :=
  let '(width, context) := force arity in
  (context, symbol_result width result first).

Local Definition prepare_operation h :=
  delay (fun _ =>
    match h with
    | 4 => from_arity image_arity
             (image_symbol_inverse (force image_signature_cache)) 4
    | 5 => from_arity image_arity
             (image_symbol_inverse_comparison (force image_signature_cache)) 4
    | 6 => from_arity filler_arity filler_symbol_inverse 6
    | 7 => from_arity filler_arity filler_symbol_inverse_comparison 6
    | _ => kernel_symbol h
    end).

Local Definition built_in_operations := map prepare_operation kernel_symbol_ids.

Local Lemma built_in_operation_list_exact :
  map force built_in_operations = map kernel_symbol kernel_symbol_ids.
Proof. reflexivity. Qed.

Local Lemma built_in_operation_at_exact h :
  option_map force (nth_error built_in_operations h) =
  option_map kernel_symbol (nth_error kernel_symbol_ids h).
Proof. now rewrite <- !nth_error_map, built_in_operation_list_exact. Qed.

Definition shared_kernel_symbol h :=
  match nth_error built_in_operations h with
  | Some entry => force entry
  | None => kernel_symbol h
  end.

Theorem shared_kernel_symbol_exact h : shared_kernel_symbol h = kernel_symbol h.
Proof.
  unfold shared_kernel_symbol.
  destruct (nth_error built_in_operations h) as [entry|] eqn:found; [|reflexivity].
  pose proof (built_in_operation_at_exact h) as equality.
  unfold kernel_symbol_ids in equality. rewrite found, nth_error_seq in equality.
  destruct (h <? symbol_count); now inversion equality.
Qed.

Definition shared_symbol Σ h :=
  match nth_error built_in_operations h with
  | Some entry => Some (force entry)
  | None => option_map (fun o => (arity o, result o)) (nth_error Σ (h - symbol_count))
  end.

Theorem shared_symbol_exact Σ h : shared_symbol Σ h = symbol Σ h.
Proof.
  unfold shared_symbol, symbol. pose proof (built_in_operation_at_exact h) as equality.
  destruct (nth_error built_in_operations h), (nth_error kernel_symbol_ids h);
    cbn in equality; congruence.
Qed.
