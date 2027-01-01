(* Transport a pair of family-map components along a based equality. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping DependentEqualityFields DependentPairPathTyping
  EqualityPathTransport EqualityPointElimination EqualityPointPairs EqualityTelescopeFormation
  FullStarChosenArrowVariables Presupposition RenamingSyntax ResultTypeFormation StructurePairInstantiation StructurePairSubstitution
  TypedRenaming.
Import ListNotations.

Local Lemma substitute_two_weakened_pair x y P :
  sub_pair (at_ [x;y]) (wk_pair 2 P) = P.
Proof.
  rewrite <- FullStarChosenArrowVariables.weaken_pair_twice.
  rewrite !StructurePairInstantiation.substitute_weakened_pair_with_head.
  apply FullStarChosenArrowVariables.sub_pair_empty.
Qed.

Local Lemma compare_pair_point C V p s :
  sub_ty (at_ (p :: s)) (eq_snd_over C V) =
  eq_snd (sub_pair (at_ s) C) (sub_pair (at_ s) V) p.
Proof. apply StructurePairInstantiation.instantiate_eq_snd_over. Qed.

Section Transport.
Context (A : ty) (g : nat) (a b h : tm) (P Q Y : pair).
Local Definition E := ePt true g A a.
Local Definition D := eq_point_data g A a.
Local Definition F := [eq_point_type true g A a;A].
Local Definition C := eq_fst (wk_pair 2 P) Y.
Local Definition R := eq_snd_over (wk_pair 2 P) Y.
Local Definition p := reflT (pT P) (fst_ P).
Local Definition β := conb (ordinary_motive (path_from (pT P) (fst_ P))) (under1 (pS P)) (snd_ P).

Local Lemma family_pair_point_shapes :
  sub_pair (at_ D) Y = P ->
  C[^ D] = eq_fst P P /\ sub_ty (up_sub 1 (at_ D)) R = eq_snd_over P P.
Proof.
  intro point. split.
  - unfold C. rewrite eq_fst_substitution, point.
    unfold D, eq_point_data. now rewrite substitute_two_weakened_pair.
  - unfold R. rewrite eq_snd_over_substitution, point.
    unfold D, eq_point_data. now rewrite substitute_two_weakened_pair.
Qed.

Local Lemma family_pair_argument_shapes :
  sub_pair (at_ [h;b]) Y = Q ->
  C[^ [h;b]] = eq_fst P Q /\ forall q, R[^ [q;h;b]] = eq_snd P Q q.
Proof.
  intro actual. split.
  - unfold C. now rewrite eq_fst_substitution, substitute_two_weakened_pair, actual.
  - intro q. unfold R.
    change (sub_ty (at_ (q :: [h;b])) (eq_snd_over (wk_pair 2 P) Y) = eq_snd P Q q).
    now rewrite compare_pair_point, substitute_two_weakened_pair, actual.
Qed.

Definition family_pair_equality_transport :=
  equality_point_pair true g A a C p R β (gap_of (last_gap (view (eq_fst P P)))) b h.

Theorem family_pair_equality_transport_typed Σ Γ W X :
  definitions_ok Σ -> derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm Γ a A) -> derivable Σ (j_tm Γ b A) ->
  derivable Σ (j_tm Γ h (cell Eq g A a b)) -> derivable Σ (j_side (s_gap Eq g A)) ->
  pT P = mapT W X -> pS P <> star ->
  derivable Σ (j_ty (pT P :: Γ) (pS P)) ->
  derivable Σ (j_tm Γ (fst_ P) (pT P)) ->
  derivable Σ (j_tm Γ (snd_ P) (ty_at (pS P) (fst_ P))) ->
  derivable Σ (j_ctx (R :: C :: F ++ Γ)) ->
  sub_pair (at_ D) Y = P -> sub_pair (at_ [h;b]) Y = Q ->
  let '(l,r) := family_pair_equality_transport in
  derivable Σ (j_tm Γ l (eq_fst P Q)) /\ derivable Σ (j_tm Γ r (eq_snd P Q l)).
Proof.
  intros checked A_type a_type b_type h_type gap map_type nonstar family f_type s_type context point actual.
  destruct (family_pair_point_shapes point) as [C0 R0].
  destruct (family_pair_argument_shapes actual) as [C1 R1].
  pose proof (TypedRenaming.context_head _ _ _ context) as R_type.
  pose proof (TypedRenaming.context_head _ _ _ (type_context _ _ _ R_type)) as C_type.
  assert (C_cell : derivable Σ (j_side (s_cells C))).
  { eapply derive; [apply r_side|constructor]. unfold C, eq_fst, eqT; discriminate. }
  assert (R_cell : R <> star).
  { unfold R, eq_snd_over, eq_snd, eqT. discriminate. }
  assert (g0 : gap_of (last_gap (view (eq_fst P P))) = 1).
  { unfold eq_fst. rewrite map_type. reflexivity. }
  assert (p_type : derivable Σ (j_tm Γ p (C[^ D]))).
  { rewrite C0. unfold p, eq_fst. rewrite map_type in f_type |- *.
    apply (refl_at_typed Σ Γ 1 (mapT W X) (fst_ P) (fst_ P)).
    apply reflexivity_cell_formation; try exact f_type.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)).
    - cbn. split; [discriminate|lia]. }
  assert (β_type : derivable Σ (j_tm Γ β (R[^ p :: D]))).
  { unfold R. rewrite compare_pair_point, point.
    unfold D, eq_point_data. rewrite substitute_two_weakened_pair.
    assert (gap' : derivable Σ (j_side (s_gap Eq 1 (pT P)))).
    { eapply derive; [apply r_side|constructor]. rewrite map_type. cbn. split; [discriminate|lia]. }
    assert (condition : derivable Σ (j_side (s_cells (wk_ty 1 (pS P))))).
    { eapply derive; [apply r_side|constructor]. destruct (pS P); cbn in *; congruence. }
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as T_type.
    pose proof (equality_point_transport_beta_typed Σ Γ true 1 (pT P) (fst_ P) (pS P) (snd_ P)
      checked T_type f_type gap' family condition s_type) as base.
    unfold β, eq_snd, moved, equality_point_transport_beta, equality_point_transport in *.
    rewrite DependentPairPathTyping.under1_is_weakening.
    unfold path_from, p. rewrite map_type in *. exact base. }
  assert (gap0 : derivable Σ (j_side (s_gap Eq 1 (C[^ D])))).
  { rewrite C0. eapply derive; [apply r_side|constructor].
    unfold eq_fst. rewrite map_type. cbn. split; [discriminate|reflexivity]. }
  assert (shape : forall l r, eqT (C[^ D]) l r = cell Eq 1 (C[^ D]) l r).
  { intros l r. rewrite C0. unfold eq_fst. rewrite map_type. reflexivity. }
  pose proof (equality_point_pair_typed true g A a C p R β Σ Γ b h 1
    checked A_type a_type gap b_type h_type C_type C_cell R_type R_cell p_type β_type gap0 shape) as typed.
  unfold family_pair_equality_transport. rewrite g0.
  destruct (equality_point_pair true g A a C p R β 1 b h) as [l r].
  rewrite C1, R1 in typed. exact typed.
Qed.
End Transport.
