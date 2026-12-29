(* Typing the two discarding multimaps used by the product comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryWhiskFormation CoherenceSound
  ContractionReflexivityTyping JudgmentPresentations NullaryProductFormation
  Presupposition ResidualFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* Reflect only the fixed coherence templates. All actual arguments are typed
   individually by the ordinary substitution premises. *)
Local Ltac reflect_closed_template :=
  match goal with
  | |- derivable ?Σ ?J =>
      change (derivable ([] ++ Σ) J); apply derivable_registry_extension;
      apply (run_sound [] 15 [] _ empty_context); vm_compute; reflexivity
  end.

Local Ltac apply_map_template :=
  match goal with
  | |- derivable ?Σ (j_tm ?Γ (coh ?D ?T ?s) _) =>
      change (derivable Σ (j_tm Γ (coh D T s) (T[^ s])));
      apply reflexivity_apply_coherence;
      [reflect_closed_template | apply (coherent_b_sound 6); vm_compute; reflexivity
      |apply substitution_iff; split; [reflect_closed_template|]]
  end.

Local Lemma object_identity_typed Σ Γ A :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ (id_ob A) (maps [A] A)).
Proof.
  intros object_typed.
  change (derivable Σ (j_tm Γ (coh [star] (maps [var 0] (var 0)) [A]) (maps [A] A))).
  apply_map_template. apply arguments_ext_iff. split; [|exact object_typed].
  apply arguments_empty_iff. exact (term_context Σ Γ A star object_typed).
Qed.

Local Lemma back_typed Σ Γ X Y c :
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ c (Inv1 X Y)) -> derivable Σ (j_tm Γ (back X Y c) (maps [Y] X)).
Proof.
  intros X_typed Y_typed equality.
  change (derivable Σ (j_tm Γ
    (coh [cell Eq 0 star (var 1) (var 0); star; star] (maps [var 1] (var 2)) [c; Y; X])
    (maps [Y] X))).
  apply_map_template. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context Σ Γ X star X_typed).
Qed.

Local Lemma thenm_typed Σ Γ X Y Z p q :
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ p (maps [X] Y)) -> derivable Σ (j_tm Γ q (maps [Y] Z)) ->
  derivable Σ (j_tm Γ (thenm X Y Z p q) (maps [X] Z)).
Proof.
  intros X_typed Y_typed Z_typed p_typed q_typed.
  change (derivable Σ (j_tm Γ
    (coh [maps [var 3] (var 2); maps [var 0] (var 2); star; star; star]
      (maps [var 2] (var 3)) [q; p; X; Z; Y]) (maps [X] Z))).
  apply_map_template. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context Σ Γ X star X_typed).
Qed.

Local Lemma point_lift_typed Σ Γ R r :
  derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ r (maps [] R)) ->
  derivable Σ (j_tm Γ (lft point_sg [r; R] 0) (maps [point] R)).
Proof.
  intros object_typed point_typed.
  pose proof (term_context Σ Γ R star object_typed) as context_formed.
  pose proof (point_signature Σ Γ context_formed) as signature.
  apply signature_over_iff in signature. eapply derive; [apply r_tm; reflexivity|].
  change (Forall (derivable Σ) ((j_side (s_signature point_sg) :: sg_ok Γ point_sg) ++
    [j_args Γ [r; R] [maps [] (var 0); star]])).
  apply Forall_app. split; [exact signature|].
  constructor; [|constructor]. apply arguments_ext_iff. split; [|exact point_typed].
  apply arguments_ext_iff. split; [now apply arguments_empty_iff|exact object_typed].
Qed.

Local Lemma residual_identity_point_typed Σ Γ (left : bool) A :
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ (res left A A [] (id_ob A) 0) (maps [] (resid left A A))).
Proof.
  intros object_typed. assert (formed : derivable Σ (j_ty Γ (maps [A] A))).
  { apply maps_formation_iff. split; [exact (term_context Σ Γ A star object_typed)|].
    split; [exact object_typed|now constructor]. }
  pose proof (object_identity_typed Σ Γ A object_typed) as identity.
  destruct left; eapply derive; [apply r_tm; reflexivity|now constructor; [|constructor] |
    apply r_tm; reflexivity|now constructor; [|constructor]].
Qed.

Local Lemma discard_typed Σ Γ (left : bool) A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (discard left A B) (maps (if left then [A; B] else [B; A]) A)).
Proof.
  intros registry A_typed B_typed.
  pose proof (term_context Σ Γ A star A_typed) as context_formed.
  pose proof (top_typed Σ Γ context_formed) as top_object.
  pose proof (point_typed Σ Γ context_formed) as point_object.
  pose proof (residual_object_typed Σ Γ left A A registry A_typed A_typed) as residual.
  unfold discard, eval_at. apply binary_whisk_typed; try assumption.
  - now constructor.
  - apply thenm_typed; try assumption.
    + apply thenm_typed; try assumption.
      * now apply bang_typed.
      * apply back_typed; [exact point_object|exact top_object|].
        now apply first_component_typed.
    + now apply point_lift_typed, residual_identity_point_typed.
  - now apply residual_generator_typed.
Qed.

Theorem proj1_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (proj1 A B) (maps [A; B] A)).
Proof. intros registry A_typed B_typed. exact (discard_typed Σ Γ true A B registry A_typed B_typed). Qed.

Theorem proj2_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (proj2 A B) (maps [A; B] B)).
Proof. intros registry A_typed B_typed. exact (discard_typed Σ Γ false B A registry B_typed A_typed). Qed.
