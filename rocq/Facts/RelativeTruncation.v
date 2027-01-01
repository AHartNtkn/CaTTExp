(* Formation and substitution for relative truncation (Def 17, sheet §9). *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping
  EqualityTelescopeFormation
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

Local Lemma unary_type_formed Σ Γ X Y :
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_ty Γ (maps [X] Y)).
Proof.
  intros source target. apply maps_formation_iff.
  split; [eapply term_context; exact source|]. split; [exact target|now constructor].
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
  - now apply unary_type_formed.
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
  - now apply unary_type_formed.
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

Local Lemma diagonal_retraction_typed Σ Γ X Y f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  let P := pull_sg X X Y f f in
  let i := reflT (maps [X] Y) (thenm X X Y (id_ob X) f) in
  derivable Σ (j_tm Γ (cone_beta P [i; id_ob X; id_ob X; X] 1)
    (eqm X X (thenm X (pull X X Y f f) X (diagonal X Y f) (gen P 1)) (id_ob X))).
Proof.
  intros checked X_typed Y_typed f_typed P i.
  pose proof (object_identity_typed _ _ _ X_typed) as one.
  pose proof (thenm_typed _ _ _ _ _ _ _ X_typed X_typed Y_typed one f_typed) as posted.
  pose proof (unary_type_formed _ _ _ _ X_typed Y_typed) as formed.
  assert (compatibility : derivable Σ (j_tm Γ i
    (eqT (maps [X] Y) (thenm X X Y (id_ob X) f) (thenm X X Y (id_ob X) f)))).
  { unfold i, reflT. eapply (refl_at_typed Σ Γ 1).
    exact (equality_type_formation_at_last_gap Σ Γ _ _ _ formed posted posted). }
  unfold P, diagonal. now apply pull_first_beta_typed.
Qed.

Local Lemma unary_inverse_witnesses Σ Γ X Y f l r left right :
  derivable Σ (j_ty Γ (maps [X] Y)) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ l (maps [Y] X)) ->
  derivable Σ (j_tm Γ r (maps [Y] X)) ->
  derivable Σ (j_tm Γ left (eqm Y Y (thenm Y X Y l f) (id_ob Y))) ->
  derivable Σ (j_tm Γ right (eqm X X (thenm X Y X f r) (id_ob X))) ->
  exists c e, derivable Σ (j_tm Γ c (Inv1 X Y)) /\
    derivable Σ (j_tm Γ e (Inv2 X Y f c)).
Proof.
  intros formed typed l_typed r_typed left_typed right_typed.
  assert (gap : derivable Σ (j_side (s_gap Eq 0 star))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|now split]. }
  assert (premises : Forall (derivable Σ)
    [j_ty Γ (maps [X] Y); j_side (s_gap Eq 0 star); j_tm Γ f (maps [X] Y);
     j_tm Γ l (maps [Y] X); j_tm Γ r (maps [Y] X);
     j_tm Γ left (eqm Y Y (thenm Y X Y l f) (id_ob Y));
     j_tm Γ right (eqm X X (thenm X Y X f r) (id_ob X))]) by now repeat constructor.
  exists (inv false 0 star X Y f l r left right), (inv true 0 star X Y f l r left right).
  split; eapply derive; [apply r_tm; reflexivity|exact premises|apply r_tm; reflexivity|exact premises].
Qed.

Theorem relative_truncation_inverse_typed Σ Γ m X Y f s equations :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ s (fst (trunc_over m X Y f))) ->
  Forall2 (fun t A => derivable Σ (j_tm Γ t A)) equations (snd (trunc_over m X Y f) s) ->
  let '(Z, d) := diagonals m X Y f in
  exists c e, derivable Σ (j_tm Γ c (Inv1 X Z)) /\
    derivable Σ (j_tm Γ e (Inv2 X Z d c)).
Proof.
  intros checked X_typed. revert Y f s equations.
  induction m as [|m IH]; intros Y f s equations Y_typed f_typed s_typed witnesses.
  - cbn [diagonals]. cbn [trunc_over diagonals fst snd] in s_typed, witnesses.
    inversion witnesses as [|right A rest types right_typed remaining]; subst.
    inversion remaining as [|left B tail empty left_typed last]; subst.
    eapply unary_inverse_witnesses with (l := s) (r := s); try eassumption.
    now apply unary_type_formed.
  - cbn [diagonals].
    pose proof (pull_typed _ _ _ _ _ _ _ checked X_typed X_typed Y_typed f_typed f_typed) as pull_formed.
    pose proof (diagonal_typed _ _ _ _ _ checked X_typed Y_typed f_typed) as next_typed.
    destruct m as [|m].
    + cbn [diagonals]. cbn [trunc_over diagonals fst snd] in s_typed, witnesses.
      inversion witnesses as [|left A rest types left_typed remaining]; subst.
      eapply unary_inverse_witnesses with (l := s) (r := gen (pull_sg X X Y f f) 1); try eassumption.
      * now apply unary_type_formed.
      * now apply pull_first_projection_typed.
      * now apply diagonal_retraction_typed.
    + eapply IH; eassumption.
Qed.
