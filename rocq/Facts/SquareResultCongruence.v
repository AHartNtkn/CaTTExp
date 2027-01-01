(* Congruence for constant-result terms along an equality in any gap. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping
  EqualityCongruenceTyping EqualityPointElimination EqualityTelescopeFormation Presupposition
  RenamingSound RenamingSyntax SimultaneousWhiskDiskTyping SubstitutionJudgment TermFormation.
Import ListNotations.

(* Congruence for a term whose result type is constant in the input. *)
Definition square_result_congruence g T B F u y c :=
  let Fu := F[! [u]] in
  let C := eqT (wk_ty 2 B) (wk 2 Fu) (wk 1 F) in
  con (ordinary_motive (ePt true g T u)) C (reflT B Fu) [c;y].

Theorem constant_result_congruence_typed Σ Γ g T B F u y c :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ T) -> derivable Σ (j_ty Γ B) ->
  derivable Σ (j_side (s_gap Eq g T)) ->
  (forall r, derivable Σ (j_tm Γ r B) -> derivable Σ (j_tm Γ (reflT B r) (eqT B r r))) ->
  derivable Σ (j_tm (T :: Γ) F (wk_ty 1 B)) ->
  derivable Σ (j_tm Γ u T) -> derivable Σ (j_tm Γ y T) ->
  derivable Σ (j_tm Γ c (cell Eq g T u y)) ->
  derivable Σ (j_tm Γ (square_result_congruence g T B F u y c)
    (eqT B (F[! [u]]) (F[! [y]]))).
Proof.
  intros registry T_formed B_formed src_gap reflexive F_typed u_typed y_typed c_typed.
  set (A := eq_point_type true g T u).
  set (D := [A; T]).
  set (p := refl (inverse_hom g T) u).
  assert (contraction : telescope_contracts Σ Γ (ePt true g T u) D [p;u]).
  { apply (telescope_contraction Σ Γ (ePt true g T u)
      (Contraction [j_ty Γ T; j_tm Γ u T; j_side (s_gap Eq g T)] D [p;u]
        (fun C => j_side (s_cells C)))).
    - unfold D, A, p, eq_point_type. reflexivity.
    - now repeat constructor. }
  destruct (equality_telescope_formation Σ Γ true g T u D [p; u] registry contraction) as [frame _].
  set (Fu := F[! [u]]).
  assert (Fu_typed : derivable Σ (j_tm Γ Fu B)).
  { assert (actual : derivable Σ (j_args Γ [u] [T])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context Σ Γ u T u_typed).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Σ Γ [T] [u] F (wk_ty 1 B) registry actual F_typed) as image.
    change (derivable Σ (j_tm Γ Fu ((wk_ty (length [u]) B)[^ [u]]))) in image.
    now rewrite (EqualityCongruenceTyping.cancel_type_weakening B [u]) in image. }
  set (C := eqT (wk_ty 2 B) (wk 2 Fu) (wk 1 F)).
  assert (motive : derivable Σ (j_ty (D ++ Γ) C)).
  { unfold C. apply equality_type_formation_at_last_gap.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ D B registry frame B_formed).
    - exact (weaken_typed_term_aligned Σ Γ D Fu B registry frame Fu_typed).
    - change (derivable Σ (j_tm ([A] ++ (T :: Γ)) (wk (length [A]) F) (wk_ty (1 + 1) B))).
      rewrite <- wk_ty_plus. now apply weaken_typed_term_aligned. }
  assert (point_typed : derivable Σ (j_tm Γ (reflT B Fu) (C[^ eq_point_data g T u]))).
  { unfold C, Fu, eq_point_data. rewrite EqualityCongruenceTyping.congruence_motive_instance.
    exact (reflexive Fu Fu_typed). }
  assert (guard : derivable Σ (j_side (s_cells C))).
  { eapply derive; [apply r_side|constructor]. unfold C, eqT. discriminate. }
  pose proof (equality_point_elimination_typed Σ Γ true g T u y c C (reflT B Fu)
    T_formed u_typed src_gap motive guard point_typed y_typed c_typed) as image.
  unfold C, Fu in image. rewrite EqualityCongruenceTyping.congruence_motive_instance in image.
  exact image.
Qed.

Theorem square_result_congruence_typed Σ Γ g T W X a b l r F u y c :
  definitions_ok Σ ->
  let B := eqq W X a b l r in
  derivable Σ (j_ty Γ T) -> derivable Σ (j_ty Γ B) ->
  derivable Σ (j_side (s_gap Eq g T)) ->
  derivable Σ (j_tm (T :: Γ) F (wk_ty 1 B)) ->
  derivable Σ (j_tm Γ u T) -> derivable Σ (j_tm Γ y T) ->
  derivable Σ (j_tm Γ c (cell Eq g T u y)) ->
  derivable Σ (j_tm Γ (square_result_congruence g T B F u y c)
    (eqT B (F[! [u]]) (F[! [y]]))).
Proof.
  intros registry B T_formed B_formed src_gap F_typed u_typed y_typed c_typed.
  apply constant_result_congruence_typed; try assumption.
  intros r0 r_type.
  apply (refl_at_typed Σ Γ 1 B r0 r0).
  exact (equality_type_formation_at_last_gap Σ Γ B r0 r0 B_formed r_type r_type).
Qed.
