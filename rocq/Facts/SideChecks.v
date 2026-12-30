(* The side-condition tests for the kernel rule table. *)
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.Facts Require Import CoherenceDecision CoherenceSound ContractionChecks
  Equality PastingComplete PlaceChecks PlacesSound.
Import ListNotations.

Local Lemma directed_b_sound A : directed_b A = true -> directed A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [directed_b directed]; try exact (fun _ => I).
  rewrite andb_true_iff, eqk_eq. intros [kind checked]. split; [exact kind|now apply IH].
Qed.

Lemma first_or_last_b_sound n P : first_or_last_b n P = true -> first_or_last P.
Proof.
  unfold first_or_last_b. rewrite orb_true_iff. intros [ordinary|slice].
  - apply ordinary_signature. exact (check_placed_sound _ (checks_at_sound n) _ _ _ _ _ ordinary).
  - destruct (signature_core_arg (entries P)) as [Z|]; [|discriminate].
    rewrite !andb_true_iff in slice. destruct slice as [[placed core_base] sliced].
    apply (core_slice_signature P Z).
    + exact (check_placed_sound _ (checks_at_sound n) _ _ _ _ _ placed).
    + now apply over_core_b_sound.
    + exact (check_sliced_sound _ (checks_at_sound n) _ _ _ _ sliced).
Qed.

Lemma any_signature_b_sound n P : any_signature_b n P = true -> any_signature P.
Proof.
  unfold any_signature_b. rewrite andb_true_iff, orb_true_iff.
  intros [checked complete]. split.
  - destruct checked as [ordinary | slice].
    + left. exact (check_entries_sound _ (checks_at_sound n) _ _ _ _ _ ordinary).
    + right. destruct (signature_core_arg (entries P)) as [Z|]; [|discriminate].
      apply andb_true_iff in slice as [placed over_Z]. exists Z. split.
      * exact (check_entries_sound _ (checks_at_sound n) _ _ _ _ _ placed).
      * now apply over_core_b_sound.
  - destruct (entries P) as [|e es]; [exact I|].
    exact (forallb_sound full_entry_b full_entry full_entry_b_sound es complete).
Qed.

Local Lemma coherence_input_b_spec Θ A :
  coherence_input_b Θ A = true <-> A <> star /\ Forall operation_free_ty Θ /\ operation_free_ty A.
Proof.
  unfold coherence_input_b. rewrite !andb_true_iff, forallb_forall, Forall_forall, free_ty_reflect.
  assert (nonstar : (match A with star => false | _ => true end) = true <-> A <> star).
  { destruct A; intuition discriminate. }
  rewrite nonstar. split.
  - intros [[not_star context] type]. repeat split; try assumption.
    intros B declared. now apply free_ty_reflect, context.
  - intros (not_star & context & type). repeat split; try assumption.
    intros B declared. now apply free_ty_reflect, context.
Qed.

Local Lemma coherence_contraction_search Θ A :
  existsb (fun st => raw_sc_b (now Θ st) (rest st) (sub_ty (kappa st) A)) (ct_all Θ) = true <->
  exists st, ct Θ st /\ SC (now Θ st) (rest st) (sub_ty (kappa st) A).
Proof.
  rewrite existsb_exists. split.
  - intros (st & listed & accepted).
    pose proof (ct_all_sound Θ st listed) as valid.
    exists st. split; [exact valid|].
    apply raw_sc_b_spec; [|exact (Logic.proj2 valid)|exact accepted].
    exact (contracts_rest_nodup _ _ (Logic.proj1 valid)).
  - intros (st & valid & condition). exists st. split.
    + now apply (ct_all_spec pasting_b_complete).
    + apply raw_sc_b_spec; [|exact (Logic.proj2 valid)|exact condition].
      exact (contracts_rest_nodup _ _ (Logic.proj1 valid)).
Qed.

Theorem complete_coherent_b_spec fuel Θ A :
  complete_coherent_b fuel Θ A = true <-> coherent Θ A.
Proof.
  unfold complete_coherent_b. destruct (coherent_b fuel Θ A) eqn:fast.
  - split; [now intros _; apply coherent_b_sound in fast|reflexivity].
  - change ((coherence_input_b Θ A &&
      existsb (fun st => raw_sc_b (now Θ st) (rest st) (sub_ty (kappa st) A)) (ct_all Θ)) = true
      <-> coherent Θ A).
    rewrite andb_true_iff, coherence_input_b_spec, coherence_contraction_search.
    unfold coherent. tauto.
Qed.

Theorem coherence_side_b_at_spec fuel Θ A :
  side_b_at fuel (s_coherent Θ A) = true <-> coherent Θ A.
Proof. apply complete_coherent_b_spec. Qed.

Theorem side_b_at_sound side_fuel s : side_b_at side_fuel s = true -> side_holds s.
Proof.
  destruct s as [k g A|Θ A|A|A|P|P]; cbn [side_b_at side_holds].
  - rewrite andb_true_iff, orb_true_iff. intros [direction gap]. split.
    + intros ->. destruct direction as [impossible|checked]; [discriminate|].
      now apply directed_b_sound.
    + destruct A as [|Xs Z|k' g' A t u].
      * now rewrite andb_true_iff, eqk_eq, Nat.eqb_eq in gap.
      * now apply Nat.leb_le.
      * now apply Nat.eqb_eq.
  - apply complete_coherent_b_spec.
  - destruct A; discriminate.
  - apply of_maps_b_sound.
  - apply first_or_last_b_sound.
  - apply any_signature_b_sound.
Qed.
