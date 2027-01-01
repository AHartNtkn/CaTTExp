From Stdlib Require Import List Bool Lia.
From CaTTExp.Facts Require Import ProjectedTransportSources SharedArgumentSubstitution.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19RecordedTensor Def19FillerRegistry Def19FillerContextStages Def19PlanarTargetTyping Def19DependentTargetTyping Def19SecondComparison.
From CaTTExp.Checker Require Import Check FreeVariableTests.
From CaTTExp.Facts Require Import FreeVariableTestsCorrect PlaceChecks PlacesSound
  KernelDecidable CompleteSubstitution SubstitutionInduction Presupposition
  NullaryProductFormation Substitution SourceSubstitution TermFormation SignatureContextSubstitution Equality TypedRenaming.
Import ListNotations.

Local Definition Σ := compact_filler_registry tt.
Local Definition terminal := Def19TensorShape.terminal_family_context.
Local Definition d_prefix := [el Cart Before; carrier].
Local Definition c := op (S symbol_count) opaque_filler_arguments.
Local Definition w := recorded_first tt.
Local Definition e_prefix_values := tabulate (fun _ => over_cell w c [] (Some 2) :: Def19FillerClassifier.fullness_e) 0.
Local Definition e_prefix := Streams.hd e_prefix_values.
Local Definition P := recorded_full_tensor_fixture w c.

Local Definition placement_entry fuel later e :=
  match e with
  | over_cell t s i r =>
      forallb (fast_over_last (from_declaration later)) (t :: s :: i) &&
      match later with
      | field A _ :: rest => negb (opt (proj_of rest (target_of A)))
      | _ => true
      end &&
      projected_cell_fits_fast later (Some i) r
  | _ => entry_b fuel FirstOnly [] [] None later e
  end.

Local Lemma placement_entry_exact fuel later e :
  placement_entry (S fuel) later e = entry_b (S fuel) FirstOnly [] [] None later e.
Proof.
  destruct e; try reflexivity. cbn [placement_entry entry_b checks_at check_entry entry_step mode_eqb negb].
  rewrite projected_cell_fits_fast_exact.
  assert (same : forall ts, forallb (fast_over_last (from_declaration later)) ts =
      forallb (over_last (from_declaration later)) ts).
  { induction ts as [|t ts IH]; cbn [forallb]; [reflexivity|]. now rewrite fast_over_last_eq, IH. }
  now rewrite same.
Qed.

Local Fixpoint placement_entries fuel es :=
  match es with
  | [] => true
  | e :: rest => placement_entry (S fuel) rest e && placement_entries fuel rest
  end.

Local Lemma placement_entries_sound fuel es :
  placement_entries fuel es = true -> all_entries FirstOnly [] [] None es.
Proof.
  induction es as [|e rest IH]; intro checked; [constructor|].
  apply andb_true_iff in checked as [head tail].
  constructor; [now apply IH|].
  rewrite placement_entry_exact in head.
  exact (check_entry_sound _ (checks_at_sound (S fuel)) _ _ _ _ _ _ head).
Qed.

Definition full_outer_placement (_ : unit) :=
  placement_entries 32 (entries P) &&
  forallb full_entry_b (entries P) && closed_b (entries P).

Local Lemma fixture_direction : mode_of P = FirstOnly.
Proof. reflexivity. Qed.
Local Opaque P.

Theorem full_outer_placement_sound :
  full_outer_placement tt = true -> first_or_last P.
Proof.
  intro checked. unfold full_outer_placement in checked.
  apply andb_true_iff in checked as [checked closed_].
  apply andb_true_iff in checked as [checked full].
  apply ordinary_signature, placed_sg.
  - rewrite fixture_direction. exact (placement_entries_sound 32 _ checked).
  - exact (forallb_sound full_entry_b full_entry full_entry_b_sound _ full).
  - now apply closed_b_sound.
Qed.

Local Transparent P.

(* Each fullness declaration has a field and a two-part over-value. *)
Local Definition pad_width := 2 * Def19FillerClassifier.d_components.
Local Definition padded_entries := repeat (field star []) pad_width ++ d_prefix.
Local Definition padded_base := sg_ctx padded_entries ++ terminal.
Local Definition padded_fixture_values := tabulate (fun _ => tensor_fixture_at padded_entries) 0.
Local Definition padded_fixture := Streams.hd padded_fixture_values.
Local Definition entry_types e es :=
  map (part_ty es e) (rev (seq 0 (entry_size e))).

Local Fixpoint entry_types_prefix n es :=
  match n, es with
  | S h, e :: tail => entry_types e tail ++ entry_types_prefix h tail
  | _, _ => []
  end.

Local Lemma entry_types_prefix_exact n es :
  sg_ctx es = entry_types_prefix n es ++ sg_ctx (skipn n es).
Proof.
  revert es. induction n as [|n IH]; intros [|e es]; [reflexivity|reflexivity|reflexivity|].
  cbn [sg_ctx entry_types_prefix skipn]. unfold entry_types.
  rewrite <- app_assoc, <- IH. reflexivity.
Qed.

Local Definition outer_types es := entry_types_prefix 4 (entries (tensor_fixture_at es)).

Local Lemma outer_types_exact es :
  sg_ctx (entries (tensor_fixture_at es)) = outer_types es ++ sg_ctx es.
Proof.
  unfold outer_types. rewrite (entry_types_prefix_exact 4).
  reflexivity.
Qed.

Local Definition padded_outer_context_values := tabulate (fun _ => outer_types padded_entries) 0.
Local Definition padded_outer_context := Streams.hd padded_outer_context_values.
Local Definition exact_old_context := sg_ctx e_prefix ++ terminal.

Definition outer_context_template_acceptance (_ : unit) :=
  check_kernel [] (j_ctx (padded_outer_context ++ padded_base)).

Definition outer_family_template_acceptance (_ : unit) :=
  all_fine (check_kernel []) (entry_premises terminal (entries padded_fixture)).

Local Definition common_base := sg_ctx d_prefix ++ terminal.
Local Definition padding_action i := if i <? pad_width then top else var i.

Local Lemma padded_base_exact : padded_base = repeat star pad_width ++ common_base.
Proof. reflexivity. Qed.

Local Lemma old_context_shape :
  exists pre, length pre = pad_width /\ exact_old_context = pre ++ common_base.
Proof.
  exists (firstn pad_width (sg_ctx e_prefix)). split; reflexivity.
Qed.

Local Lemma boxed_old_context :
  [Def19DependentTargetTyping.exact_second_stage_type; Def19PlanarTargetTyping.first_stage_type] ++
  Def19FillerArguments.fixture_context = exact_old_context.
Proof. reflexivity. Qed.

Local Opaque w c transport shortest Def19TensorShape.tensor_slice Inv1 Inv2 into_pull pull_sg.
Definition outer_type_alignment (_ : unit) :=
  leqb eqty (outer_types e_prefix) padded_outer_context.

Local Lemma padded_outer_context_exact :
  outer_type_alignment tt = true ->
  sg_ctx (entries P) ++ terminal = padded_outer_context ++ exact_old_context.
Proof.
  intro aligned. unfold outer_type_alignment in aligned.
  apply (leqb_eq _ eqty_eq) in aligned.
  unfold P, recorded_full_tensor_fixture.
  change (sg_ctx (entries (tensor_fixture_at e_prefix)) ++ terminal =
    padded_outer_context ++ exact_old_context).
  rewrite outer_types_exact, aligned.
  unfold exact_old_context. now rewrite app_assoc.
Qed.

Local Lemma padding_action_tail_type i A :
  pad_width <= i ->
  sub_ty padding_action (wk_ty (S i) A) = wk_ty (S i) A.
Proof.
  intro above. unfold wk_ty. rewrite ren_ty_as_sub.
  apply sub_ty_comp. intro j.
  change (padding_action (S i + j) = var (S i + j)).
  unfold padding_action. rewrite (Logic.proj2 (Nat.ltb_ge _ _)) by lia. reflexivity.
Qed.

Local Lemma padding_action_typed :
  derivable Σ (j_ctx padded_base) ->
  derivable Σ (j_ctx exact_old_context) ->
  typed_substitution_action Σ padded_base exact_old_context padding_action.
Proof.
  intros generic formed. split; [exact generic|]. split; [exact formed|].
  intros i U found. rewrite padded_base_exact in found.
  destruct (i <? pad_width) eqn:inside.
  - assert (bound : i < length (repeat star pad_width)).
    { rewrite repeat_length; now apply Nat.ltb_lt. }
    rewrite nth_error_app1, nth_error_repeat in found by (rewrite ?repeat_length in *; lia).
    injection found as <-.
    unfold padding_action. rewrite inside.
    change (derivable Σ (j_tm exact_old_context top star)).
    exact (top_typed Σ exact_old_context formed).
  - apply Nat.ltb_ge in inside.
    rewrite nth_error_app2, repeat_length in found by (rewrite repeat_length; exact inside).
    assert (actual : nth_error exact_old_context i = Some U).
    { destruct old_context_shape as (pre & width & shape).
      rewrite shape, nth_error_app2, width by (rewrite width; exact inside). exact found. }
    rewrite padding_action_tail_type by exact inside.
    unfold padding_action. rewrite (Logic.proj2 (Nat.ltb_ge _ _) inside).
    exact (variable_derivable Σ exact_old_context i U formed actual).
Qed.

Definition outer_padding_readback (_ : unit) :=
  leqb eqty (sub_ctx padding_action padded_outer_context) padded_outer_context.

Local Lemma padding_action_keeps_outer :
  outer_padding_readback tt = true -> sub_ctx padding_action padded_outer_context = padded_outer_context.
Proof. unfold outer_padding_readback. intro matches. now apply (leqb_eq _ eqty_eq) in matches. Qed.

Local Opaque check_kernel.

Theorem outer_context_from_template :
  definitions_ok Σ ->
  derivable Σ (prepared_e_stage tt 1) ->
  derivable Σ (prepared_e_stage tt 2) ->
  outer_context_template_acceptance tt = fine ->
  outer_type_alignment tt = true -> outer_padding_readback tt = true ->
  derivable Σ (j_ctx (sg_ctx (entries P) ++ terminal)).
Proof.
  intros registry first second accepted alignment retained.
  rewrite Def19PlanarTargetTyping.first_stage_type_exact in first.
  rewrite Def19DependentTargetTyping.second_stage_type_exact in second.
  assert (formed : derivable Σ (j_ctx exact_old_context)).
  { rewrite <- boxed_old_context. eapply derive; [apply r_ext|now constructor]. }
  pose proof (Def19PlanarTargetTyping.fixture_check_fine_sound [] _ no_definitions accepted)
    as generic.
  pose proof (derivable_registry_extension [] Σ _ generic) as generic_registered.
  pose proof (context_suffix Σ padded_outer_context padded_base generic_registered) as base_typed.
  pose proof (padding_action_typed base_typed formed) as action.
  pose proof (derivable_substitution_aligned Σ registry _ generic_registered padded_base
    exact_old_context padded_outer_context padding_action eq_refl action) as lifted.
  change (derivable Σ (j_ctx (sub_ctx padding_action padded_outer_context ++ exact_old_context))) in lifted.
  now rewrite (padding_action_keeps_outer retained), <- (padded_outer_context_exact alignment) in lifted.
Qed.

Local Definition outer_first_field := maps [top] (var (fib_size + pad_width)).
Local Definition outer_family_data :=
  value_families (wk_value (S (pad_width + total entry_size d_prefix)) Def19TensorShape.terminal_family).
Local Definition outer_family_rows ctx :=
  families_ok (outer_first_field :: ctx) outer_family_data.

Local Lemma outer_family_template_exact :
  entry_premises terminal (entries padded_fixture) = outer_family_rows padded_base.
Proof. reflexivity. Qed.

Local Lemma outer_family_premises_exact :
  entry_premises terminal (entries P) = outer_family_rows exact_old_context.
Proof. reflexivity. Qed.

Local Definition fixture_family_image ctx J :=
  match J with
  | j_tm _ t U =>
      j_tm ctx (sub (up_sub 1 padding_action) t) (sub_ty (up_sub 1 padding_action) U)
  | _ => J
  end.

Local Lemma outer_family_rows_kept ctx :
  map (fixture_family_image (outer_first_field :: ctx)) (outer_family_rows padded_base) =
  outer_family_rows ctx.
Proof. vm_compute. reflexivity. Qed.

Local Lemma exact_outer_family_rows :
  forall J, In J (outer_family_rows padded_base) ->
  exists t U, J = j_tm (outer_first_field :: padded_base) t U.
Proof.
  intros J member. unfold outer_family_rows, families_ok in member.
  apply in_flat_map in member as (family & _ & row).
  apply in_map_iff in row as (i & <- & _). now eexists _, _.
Qed.

Local Lemma outer_family_checks_sound Js :
  all_fine (check_kernel []) Js = fine -> Forall (derivable []) Js.
Proof.
  induction Js as [|J Js IH]; intro checked; [constructor|].
  cbn [all_fine] in checked.
  destruct (check_kernel [] J) eqn:step; try discriminate.
  constructor.
  - exact (Def19PlanarTargetTyping.fixture_check_fine_sound [] J no_definitions step).
  - now apply IH.
Qed.

Theorem outer_families_from_template :
  definitions_ok Σ ->
  derivable Σ (j_ctx padded_base) ->
  derivable Σ (j_ctx exact_old_context) ->
  outer_family_template_acceptance tt = fine ->
  Forall (derivable Σ) (entry_premises terminal (entries P)).
Proof.
  intros registry generic actual accepted.
  unfold outer_family_template_acceptance in accepted. rewrite outer_family_template_exact in accepted.
  pose proof (outer_family_checks_sound _ accepted) as checked.
  pose proof (padding_action_typed generic actual) as action.
  rewrite outer_family_premises_exact, <- outer_family_rows_kept, Forall_map.
  apply Forall_forall. intros J present.
  destruct (exact_outer_family_rows J present) as (t & U & ->).
  assert (generic_term : derivable Σ (j_tm (outer_first_field :: padded_base) t U)).
  { apply (derivable_registry_extension [] Σ).
    apply Forall_forall with (x := j_tm (outer_first_field :: padded_base) t U) in checked;
      assumption. }
  pose proof (derivable_substitution_aligned Σ registry _ generic_term padded_base
    exact_old_context [outer_first_field] padding_action eq_refl action) as substituted.
  exact substituted.
Qed.
