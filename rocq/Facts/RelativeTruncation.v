(* Formation and substitution for relative truncation (Def 17, sheet §9). *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping
  PasteSubstitution Presupposition ProductProjectionTyping PullbackFormation ResidualFormation.
Import ListNotations.

Theorem iterated_diagonal_typed Σ Γ m X Y f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  let '(Z, d) := diagonals m X Y f in
  derivable Σ (j_tm Γ Z star) /\ derivable Σ (j_tm Γ d (maps [X] Z)).
Proof.
  intros checked X_typed. revert Y f.
  induction m as [|m IH]; intros Y f Y_typed f_typed.
  - exact (conj Y_typed f_typed).
  - cbn [diagonals]. apply IH.
    + now apply pull_typed.
    + now apply diagonal_typed.
Qed.

Local Lemma unary_composite_identity_formed Σ Γ X Y f s :
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ s (maps [Y] X)) ->
  derivable Σ (j_ty Γ (eqT (maps [X] X) (thenm X Y X f s) (id_ob X))).
Proof.
  intros X_typed Y_typed f_typed s_typed.
  pose proof (object_identity_typed _ _ _ X_typed) as identity.
  change (derivable Σ (j_ty Γ
    (cell Eq 1 (maps [X] X) (thenm X Y X f s) (id_ob X)))).
  apply reflexivity_cell_formation.
  - apply maps_formation_iff. split; [eapply term_context; exact X_typed|].
    split; [exact X_typed|now constructor].
  - now apply thenm_typed.
  - exact identity.
  - split; [discriminate|]. cbn. now apply Nat.le_refl.
Qed.

Theorem relative_truncation_formed Σ Γ m X Y f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  let '(A, equations) := trunc_over m X Y f in
  derivable Σ (j_ty Γ A) /\
  forall s, derivable Σ (j_tm Γ s A) ->
    Forall (fun E => derivable Σ (j_ty Γ E)) (equations s).
Proof.
  intros checked X_typed Y_typed f_typed.
  pose proof (iterated_diagonal_typed Σ Γ m X Y f checked X_typed Y_typed f_typed) as typing.
  unfold trunc_over.
  destruct (diagonals m X Y f) as [Z d] eqn:diagonal_fields.
  destruct typing as [Z_typed d_typed].
  split.
  - apply maps_formation_iff. split; [eapply term_context; exact X_typed|].
    split; [exact X_typed|now constructor].
  - intros s s_typed. destruct m as [|m].
    + inversion diagonal_fields; subst. constructor.
      * now apply unary_composite_identity_formed.
      * constructor; [now apply unary_composite_identity_formed|constructor].
    + constructor; [now apply unary_composite_identity_formed|constructor].
Qed.

Theorem iterated_diagonal_substitution ρ m X Y f :
  let '(Z, d) := diagonals m X Y f in
  diagonals m (sub ρ X) (sub ρ Y) (sub ρ f) = (sub ρ Z, sub ρ d).
Proof.
  revert Y f. induction m as [|m IH]; intros Y f; [reflexivity|].
  cbn [diagonals]. rewrite <- pull_substitution, <- diagonal_substitution.
  apply IH.
Qed.

Theorem relative_truncation_substitution ρ m X Y f :
  let '(A, equations) := trunc_over m X Y f in
  let '(A', equations') := trunc_over m (sub ρ X) (sub ρ Y) (sub ρ f) in
  sub_ty ρ A = A' /\
  forall s, map (sub_ty ρ) (equations s) = equations' (sub ρ s).
Proof.
  pose proof (iterated_diagonal_substitution ρ m X Y f) as diagonal_action.
  unfold trunc_over.
  destruct (diagonals m X Y f) as [Z d]. rewrite diagonal_action.
  split; [reflexivity|]. intros s.
  destruct m; cbn [map]; now rewrite !subst_eqT, !subst_thenm, !subst_identity.
Qed.
